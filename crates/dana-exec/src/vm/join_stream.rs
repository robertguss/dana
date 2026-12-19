#![forbid(unsafe_code)]

use crate::plan::PlanAnalysis;
use crate::vm::batch::{BatchBuilder, ColumnBatch};
use crate::vm::plan_exec::{collect_downstream, is_stream_unary};
use crate::vm::rel::{JoinProbeScratch, RightJoinIndex};
use crate::vm::stream::{BatchConsumer, PushFlow, VmError};
use dana_core::ir::{Arm, Op, Program};
use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::rc::Rc;

pub(crate) const MAX_CONSUMER_DEPTH: usize = 32;

pub(crate) type JoinIndexSlot = Rc<RefCell<Option<RightJoinIndex>>>;

pub(crate) struct JoinProbeConsumer {
    step: usize,
    index: RightJoinIndex,
    bb: BatchBuilder,
    scratch: JoinProbeScratch,
    next: Box<dyn BatchConsumer>,
    done: bool,
}

impl JoinProbeConsumer {
    pub(crate) fn new(step: usize, index: RightJoinIndex, next: Box<dyn BatchConsumer>) -> Self {
        let bb = index.new_probe_builder();
        let scratch = index.new_probe_scratch();
        Self {
            step,
            index,
            bb,
            scratch,
            next,
            done: false,
        }
    }
}

impl BatchConsumer for JoinProbeConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<PushFlow, VmError> {
        if self.done {
            return Ok(PushFlow::Done);
        }
        let next = &mut self.next;
        let step = self.step;
        let done = &mut self.done;
        self.index
            .probe_batch(&batch, &mut self.bb, &mut self.scratch, &mut |out,
                                                                        out_mem|
             -> Result<
                PushFlow,
                VmError,
            > {
                if *done {
                    return Ok(PushFlow::Done);
                }
                let flow = next.push(out).map_err(|e| e.at_step(step))?;
                drop(out_mem);
                if flow == PushFlow::Done {
                    *done = true;
                }
                Ok(flow)
            })?;
        Ok(if self.done {
            PushFlow::Done
        } else {
            PushFlow::Continue
        })
    }

    fn finish(&mut self) -> Result<(), VmError> {
        if !self.done
            && let Some(rem) = self.bb.flush()
        {
            let rem_mem = self.scratch.take_mem();
            let flow = self.next.push(rem).map_err(|e| e.at_step(self.step))?;
            drop(rem_mem);
            if flow == PushFlow::Done {
                self.done = true;
            }
        }
        self.next.finish()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ExecItem {
    Step(usize),
    BuildJoinIndex(usize),
}

pub(crate) struct JoinPlan {
    pub stream_left_joins: BTreeSet<usize>,
    pub must_mat: Vec<bool>,
    pub schedule: Vec<ExecItem>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct SchedNode {
    step: usize,
    is_build: bool,
}

impl SchedNode {
    fn step_node(step: usize) -> Self {
        Self {
            step,
            is_build: false,
        }
    }

    fn build_node(step: usize) -> Self {
        Self {
            step,
            is_build: true,
        }
    }

    fn into_exec_item(self) -> ExecItem {
        if self.is_build {
            ExecItem::BuildJoinIndex(self.step)
        } else {
            ExecItem::Step(self.step)
        }
    }
}

fn build_schedule_graph(
    p: &Program,
    active: &BTreeSet<usize>,
    sql_plan: Option<&PlanAnalysis>,
    canonical: &[usize],
) -> BTreeMap<SchedNode, BTreeSet<SchedNode>> {
    let mut adj: BTreeMap<SchedNode, BTreeSet<SchedNode>> = BTreeMap::new();
    for &s in active {
        if sql_plan.is_some_and(|a| a.is_absorbed(s)) {
            continue;
        }
        let cs = canonical[s];
        adj.entry(SchedNode::step_node(cs)).or_default();
        if sql_plan.is_some_and(|a| a.group_for_root(s).is_some()) {
            continue;
        }
        for dep in p.plans[s].1.parents() {
            let cd = canonical[dep];
            if cd != cs {
                adj.entry(SchedNode::step_node(cd))
                    .or_default()
                    .insert(SchedNode::step_node(cs));
            }
        }
    }
    adj
}

pub(crate) fn plan_streaming_joins(
    p: &Program,
    active: &BTreeSet<usize>,
    sql_plan: Option<&PlanAnalysis>,
    step_consumers: &[Vec<usize>],
    step_sinks: &[Vec<usize>],
    suppressed_summaries: &BTreeSet<usize>,
) -> JoinPlan {
    let n = p.plans.len();
    let mut must_mat = base_must_mat(p, active, sql_plan, step_consumers);
    let active_non_sql_consumers: Vec<Vec<usize>> = (0..n)
        .map(|i| {
            step_consumers[i]
                .iter()
                .copied()
                .filter(|&c| !sql_plan.is_some_and(|a| a.group_for_root(c).is_some()))
                .collect()
        })
        .collect();

    for &join_pi in active {
        if sql_plan.is_some_and(|a| a.is_absorbed(join_pi) || a.group_for_root(join_pi).is_some()) {
            continue;
        }
        if let Op::Join(_, a, b, _) = p.plans[join_pi].1
            && (a == b
                || !step_sinks[a].is_empty()
                || active_non_sql_consumers[a].as_slice() != [join_pi])
        {
            must_mat[a] = true;
        }
    }

    let canonical = build_canonical_steps(p, active, sql_plan);
    let mut adj = build_schedule_graph(p, active, sql_plan, &canonical);
    let mut stream_left_joins = BTreeSet::new();
    for &join_pi in active {
        if sql_plan.is_some_and(|a| a.is_absorbed(join_pi) || a.group_for_root(join_pi).is_some()) {
            continue;
        }
        let Op::Join(_, a, b, _) = p.plans[join_pi].1 else {
            continue;
        };
        let eligible = a != b
            && !must_mat[a]
            && step_sinks[a].is_empty()
            && active_non_sql_consumers[a].as_slice() == [join_pi];
        let entry_opt = eligible.then(|| {
            JoinPlanCtx {
                p,
                sql_plan,
                must_mat: &must_mat,
                stream_left_joins: &stream_left_joins,
                suppressed_summaries,
                active_consumers: &active_non_sql_consumers,
                step_sinks,
            }
            .find_stream_entry(a)
        });
        if let Some(Some(entry_a)) = entry_opt {
            let entry_node = SchedNode::step_node(canonical[entry_a]);
            let b_node = SchedNode::step_node(canonical[b]);
            if !can_reach(&adj, entry_node, b_node) {
                let build_node = SchedNode::build_node(join_pi);
                adj.entry(b_node).or_default().insert(build_node);
                adj.entry(build_node).or_default().insert(entry_node);
                stream_left_joins.insert(join_pi);
                continue;
            }
        }
        must_mat[a] = true;
    }

    let schedule = topo_sort_schedule(&adj);
    JoinPlan {
        stream_left_joins,
        must_mat,
        schedule,
    }
}

fn base_must_mat(
    p: &Program,
    active: &BTreeSet<usize>,
    sql_plan: Option<&PlanAnalysis>,
    step_consumers: &[Vec<usize>],
) -> Vec<bool> {
    let mut must_mat = vec![false; p.plans.len()];
    for &pi in active {
        let plan = &p.plans[pi];
        if sql_plan.is_some_and(|a| a.is_absorbed(pi) || a.group_for_root(pi).is_some()) {
            continue;
        }
        match &plan.1 {
            Op::Sort(j, _)
            | Op::Window(j, ..)
            | Op::Wider(j, ..)
            | Op::Shuffle(j)
            | Op::Groups(j, ..)
            | Op::Cells(j, ..) => {
                must_mat[*j] = true;
            }
            Op::Union(a, b) => {
                must_mat[*a] = true;
                must_mat[*b] = true;
            }
            Op::Join(_, a, b, _) => {
                must_mat[*b] = true;
                if a == b {
                    must_mat[*a] = true;
                }
            }
            _ => {}
        }
    }
    for si in 0..p.sources.len() {
        let ok_steps: Vec<usize> = p
            .plans
            .iter()
            .enumerate()
            .filter_map(|(pi, pl)| {
                (active.contains(&pi)
                    && !sql_plan.is_some_and(|a| a.is_absorbed(pi))
                    && pl.1 == Op::Read(si, Arm::Ok))
                .then_some(pi)
            })
            .collect();
        let bad_steps: Vec<usize> = p
            .plans
            .iter()
            .enumerate()
            .filter_map(|(pi, pl)| {
                (active.contains(&pi)
                    && !sql_plan.is_some_and(|a| a.is_absorbed(pi))
                    && pl.1 == Op::Read(si, Arm::Bad))
                .then_some(pi)
            })
            .collect();
        if ok_steps.len() > 1 {
            for &pi in &ok_steps {
                must_mat[pi] = true;
            }
        }
        if bad_steps.len() > 1 {
            for &pi in &bad_steps {
                must_mat[pi] = true;
            }
        }
        if let (Some(&ok_i), Some(&bad_i)) = (ok_steps.first(), bad_steps.first()) {
            let mut ok_reach = BTreeSet::new();
            let mut bad_reach = BTreeSet::new();
            collect_downstream(ok_i, step_consumers, &mut ok_reach);
            collect_downstream(bad_i, step_consumers, &mut bad_reach);
            if ok_reach.intersection(&bad_reach).next().is_some() {
                must_mat[bad_i] = true;
            }
        }
    }
    must_mat
}

fn build_canonical_steps(
    p: &Program,
    active: &BTreeSet<usize>,
    sql_plan: Option<&PlanAnalysis>,
) -> Vec<usize> {
    let mut canonical: Vec<usize> = (0..p.plans.len()).collect();
    let mut first_read: BTreeMap<usize, usize> = BTreeMap::new();
    for &s in active {
        if sql_plan.is_some_and(|a| a.is_absorbed(s)) {
            continue;
        }
        if let Op::Read(src_idx, _) = p.plans[s].1 {
            let root = *first_read.entry(src_idx).or_insert(s);
            canonical[s] = root;
        }
    }
    canonical
}

struct JoinPlanCtx<'a> {
    p: &'a Program,
    sql_plan: Option<&'a PlanAnalysis>,
    must_mat: &'a [bool],
    stream_left_joins: &'a BTreeSet<usize>,
    suppressed_summaries: &'a BTreeSet<usize>,
    active_consumers: &'a [Vec<usize>],
    step_sinks: &'a [Vec<usize>],
}

impl JoinPlanCtx<'_> {
    fn is_dispatch_mat_step(&self, step: usize) -> bool {
        let mut cur = step;
        for _ in 0..=self.p.plans.len() {
            if self
                .sql_plan
                .is_some_and(|a| a.group_for_root(cur).is_some())
            {
                return false;
            }
            match &self.p.plans[cur].1 {
                Op::Read(..) => return false,
                op if is_stream_unary(op) => return false,
                Op::Join(..) => return !self.stream_left_joins.contains(&cur),
                Op::Summarize(parent, ..) => {
                    if self.suppressed_summaries.contains(&cur) || self.must_mat[*parent] {
                        return true;
                    }
                    cur = *parent;
                }
                _ => return true,
            }
        }
        true
    }

    fn find_stream_entry(&self, start: usize) -> Option<usize> {
        let mut cur = start;
        let mut depth_hops = 0usize;
        for _ in 0..=self.p.plans.len() {
            if depth_hops >= MAX_CONSUMER_DEPTH {
                return None;
            }
            if self
                .sql_plan
                .is_some_and(|a| a.group_for_root(cur).is_some())
            {
                return Some(cur);
            }
            match &self.p.plans[cur].1 {
                Op::Read(..) => return Some(cur),
                Op::Join(_, la, _, _) if self.stream_left_joins.contains(&cur) => {
                    depth_hops += 1;
                    cur = *la;
                }
                Op::Summarize(parent, ..) => {
                    if self.suppressed_summaries.contains(&cur)
                        || self.must_mat[*parent]
                        || self.is_dispatch_mat_step(*parent)
                    {
                        return None;
                    }
                    depth_hops += 1;
                    cur = *parent;
                }
                op if is_stream_unary(op) => {
                    let parent = op.parents()[0];
                    if self.must_mat[parent] || self.is_dispatch_mat_step(parent) {
                        return Some(cur);
                    }
                    if !self.step_sinks[parent].is_empty()
                        || self.active_consumers[parent].len() > 1
                    {
                        depth_hops += 1;
                    }
                    cur = parent;
                }
                _ => return None,
            }
        }
        None
    }
}

fn can_reach(
    adj: &BTreeMap<SchedNode, BTreeSet<SchedNode>>,
    start: SchedNode,
    target: SchedNode,
) -> bool {
    let mut stack = vec![start];
    let mut seen = BTreeSet::new();
    while let Some(u) = stack.pop() {
        if u == target {
            return true;
        }
        if !seen.insert(u) {
            continue;
        }
        if let Some(nexts) = adj.get(&u) {
            for &v in nexts {
                stack.push(v);
            }
        }
    }
    false
}

fn topo_sort_schedule(adj: &BTreeMap<SchedNode, BTreeSet<SchedNode>>) -> Vec<ExecItem> {
    let mut indeg: BTreeMap<SchedNode, usize> = adj.keys().map(|&k| (k, 0)).collect();
    for nexts in adj.values() {
        for &v in nexts {
            *indeg.entry(v).or_insert(0) += 1;
        }
    }
    let mut ready: BinaryHeap<Reverse<SchedNode>> = indeg
        .iter()
        .filter_map(|(&node, &d)| (d == 0).then_some(Reverse(node)))
        .collect();
    let mut out = Vec::with_capacity(indeg.len());
    while let Some(Reverse(u)) = ready.pop() {
        out.push(u.into_exec_item());
        if let Some(nexts) = adj.get(&u) {
            for &v in nexts {
                if let Some(d) = indeg.get_mut(&v) {
                    *d -= 1;
                    if *d == 0 {
                        ready.push(Reverse(v));
                    }
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::secret::SecretBuf;
    use crate::vm::batch::ColumnBatch;
    use crate::vm::live::execute_live_program;
    use crate::vm::optimize::ParquetScanOpt;
    use crate::vm::plan_exec::{LiveHost, LiveSinkWriter, SourceCallbacks, build_step_links};
    use dana_core::frontend::check_source;
    use dana_core::host::lock::parse_lock;
    use dana_core::host::policy::parse_policy;
    use dana_core::ir::fixtures::sink_steps;
    use dana_core::ir::{
        Environment, Input, Payload, Record, Request, Result as IrResult, Source, Value,
    };
    use dana_core::oracle::eval as oracle_eval;

    struct TracingJoinHost {
        rows: Vec<Vec<Vec<Value>>>,
        read_order: RefCell<Vec<usize>>,
        sink_batches_during_left: RefCell<usize>,
        left_src_idx: usize,
        out_rows: Rc<RefCell<Vec<Vec<Value>>>>,
    }

    struct CountingSink {
        rows: Rc<RefCell<Vec<Vec<Value>>>>,
        batch_count: Rc<RefCell<usize>>,
    }

    impl LiveSinkWriter for CountingSink {
        fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), VmError> {
            *self.batch_count.borrow_mut() += 1;
            self.rows.borrow_mut().extend(batch.to_rows());
            Ok(())
        }

        fn finish(self: Box<Self>) -> Result<(), VmError> {
            Ok(())
        }
    }

    impl LiveHost for TracingJoinHost {
        fn read_source(
            &self,
            source_idx: usize,
            source: &Source,
            _opt: &ParquetScanOpt,
            mut callbacks: SourceCallbacks<'_>,
        ) -> Result<(), VmError> {
            self.read_order.borrow_mut().push(source_idx);
            let mut written_before = self.out_rows.borrow().len();
            if let Some(ref mut on_ok) = callbacks.on_ok {
                for batch in ColumnBatch::from_rows(&source.ty.1.fields, &self.rows[source_idx], 2)
                {
                    let flow = on_ok(batch)?;
                    if source_idx == self.left_src_idx
                        && self.out_rows.borrow().len() > written_before
                    {
                        *self.sink_batches_during_left.borrow_mut() += 1;
                        written_before = self.out_rows.borrow().len();
                    }
                    if flow == PushFlow::Done {
                        break;
                    }
                }
            }
            Ok(())
        }

        fn open_sink(&mut self, _sink_idx: usize) -> Result<Box<dyn LiveSinkWriter>, VmError> {
            Ok(Box::new(CountingSink {
                rows: Rc::clone(&self.out_rows),
                batch_count: Rc::new(RefCell::new(0)),
            }))
        }

        fn secret(&self, _key_name: &str) -> Option<Rc<SecretBuf>> {
            None
        }
    }

    fn run_join_parity(
        src: &str,
        lock_src: &[u8],
        policy_src: &[u8],
        data: Vec<Vec<Vec<Payload>>>,
        expect_stream_joins: usize,
    ) -> Result<(Vec<usize>, usize), Box<dyn std::error::Error>> {
        let lock = parse_lock(lock_src)?;
        let policy = parse_policy(policy_src)?;
        let unit =
            check_source(src.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(src)))?;
        let active = sink_steps(&unit.program);
        let (consumers, sinks) = build_step_links(&unit.program, &active);
        let suppressed: BTreeSet<usize> = unit
            .program
            .plans
            .iter()
            .enumerate()
            .filter_map(|(pi, pl)| match pl.1 {
                Op::Groups(j, ..) | Op::Cells(j, ..) if active.contains(&pi) => Some(j),
                _ => None,
            })
            .collect();
        let plan = plan_streaming_joins(
            &unit.program,
            &active,
            None,
            &consumers,
            &sinks,
            &suppressed,
        );
        assert_eq!(plan.stream_left_joins.len(), expect_stream_joins);

        let typed_rows: Vec<Vec<Vec<Value>>> = data
            .iter()
            .enumerate()
            .map(|(si, rows)| {
                let cols = &unit.program.sources[si].columns;
                rows.iter()
                    .map(|r| {
                        cols.iter()
                            .zip(r)
                            .map(|(c, p)| Value(c.ty, p.clone()))
                            .collect()
                    })
                    .collect()
            })
            .collect();
        let inputs: Vec<Input> = typed_rows
            .iter()
            .enumerate()
            .map(|(si, rows)| Input::RowsInput(si, rows.iter().cloned().map(Record::Row).collect()))
            .collect();
        let expected_rows = match oracle_eval(Request {
            program: unit.program.clone(),
            context: unit.context.clone(),
            live: Environment {
                inputs,
                permutations: vec![],
                macs: vec![],
            },
            tests: vec![],
        }) {
            IrResult::Ok(_, intents, _) => intents[0].1.clone(),
            IrResult::Error(code, _) => return Err(format!("oracle failed: {code:?}").into()),
        };

        let out_rows = Rc::new(RefCell::new(Vec::new()));
        let mut host = TracingJoinHost {
            rows: typed_rows,
            read_order: RefCell::new(Vec::new()),
            sink_batches_during_left: RefCell::new(0),
            left_src_idx: 0,
            out_rows: Rc::clone(&out_rows),
        };
        execute_live_program(&unit.program, &mut host, 2)
            .map_err(|e| format!("vm failed: {e:?}"))?;
        assert_eq!(*out_rows.borrow(), expected_rows);
        let read_order = host.read_order.into_inner();
        let streamed = host.sink_batches_during_left.into_inner();
        Ok((read_order, streamed))
    }

    const STREAM_JOIN_LOCK: &[u8] = br#"file "left.csv" {
  row []
  order []
  id: bigint []
  k: bigint []
  key(.id)
}
file "right.csv" {
  row []
  order []
  k: bigint []
  label: text [trusted]
  key(.k)
}
file "right2.csv" {
  row []
  order []
  k: bigint []
  score: bigint []
  key(.k)
}
"#;

    const STREAM_JOIN_POLICY: &[u8] = br#"allow read file "left.csv" []
allow read file "right.csv" []
allow read file "right2.csv" []
"#;

    #[test]
    fn streaming_left_probe_runs_right_first_streams_incrementally_and_matches_oracle()
    -> Result<(), Box<dyn std::error::Error>> {
        let left_rows: Vec<Vec<Payload>> = (1..=8)
            .map(|i| vec![Payload::Int(i), Payload::Int(i % 3)])
            .collect();
        let right_rows = vec![
            vec![Payload::Int(0), Payload::Text("zero".into())],
            vec![Payload::Int(1), Payload::Text("one".into())],
        ];
        let right2_rows = vec![
            vec![Payload::Int(0), Payload::Int(100)],
            vec![Payload::Int(1), Payload::Int(200)],
        ];

        for join_op in [
            "join_many_to_one(r.ok, on: .k)",
            "left_join_many_to_one(r.ok, on: .k)",
            "semi_join(r.ok, on: .k)",
            "anti_join(r.ok, on: .k)",
        ] {
            let src = format!(
                r#"schema L {{ id: Int k: Int key(.id) }}
schema R {{ k: Int label: Text key(.k) }}
source l = file("left.csv") as L
source r = file("right.csv") as R
pipeline p = l.ok |> {join_op}
sink out = stdout from p
"#
            );
            let (order, streamed) = run_join_parity(
                &src,
                STREAM_JOIN_LOCK,
                STREAM_JOIN_POLICY,
                vec![left_rows.clone(), right_rows.clone()],
                1,
            )?;
            assert_eq!(
                order,
                vec![1, 0],
                "right must be read before left for {join_op}"
            );
            assert!(
                streamed >= 1,
                "expected incremental batches while reading left for {join_op}"
            );
        }

        let chained = r#"schema L { id: Int k: Int key(.id) }
schema R { k: Int label: Text key(.k) }
schema R2 { k: Int score: Int key(.k) }
source l = file("left.csv") as L
source r = file("right.csv") as R
source r2 = file("right2.csv") as R2
pipeline p = l.ok
  |> left_join_many_to_one(r.ok, on: .k)
  |> left_join_many_to_one(r2.ok, on: .k)
sink out = stdout from p
"#;
        let (order_c, streamed_c) = run_join_parity(
            chained,
            STREAM_JOIN_LOCK,
            STREAM_JOIN_POLICY,
            vec![left_rows.clone(), right_rows, right2_rows],
            2,
        )?;
        assert_eq!(order_c, vec![1, 2, 0]);
        assert!(streamed_c >= 1);

        let shared = r#"schema L { id: Int k: Int key(.id) }
source l = file("left.csv") as L
pipeline a = l.ok |> where(.id > 0)
pipeline b = l.ok |> where(.id <= 4) |> select(.id)
pipeline j = a |> join_one(b, on: .id)
sink out = stdout from j
"#;
        let (order_s, _) = run_join_parity(
            shared,
            STREAM_JOIN_LOCK,
            STREAM_JOIN_POLICY,
            vec![left_rows],
            0,
        )?;
        assert_eq!(order_s, vec![0]);
        Ok(())
    }
}
