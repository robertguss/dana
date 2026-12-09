#![forbid(unsafe_code)]

use super::*;

#[test]
fn substitution_charges_the_entire_argument_before_copying() -> Result<(), Diagnostic> {
    let span = Span::new(0, 0);
    let ty = ScalarTy::required(Base::Int);
    let leaf = || Box::new(make_expr(ty, Term::Lit(Value(ty, Payload::Int(1)))));
    let value = make_expr(ty, Term::Bin(Binary::Add, leaf(), leaf()));
    let arg = LoweredArg::new(value, span)?;
    assert_eq!(arg.nodes, 3);
    let vars = BTreeMap::from([("value".to_owned(), arg)]);
    let ir_budget = IrBudget::default();
    let ctx = ExprLowerCtx {
        fields: &[],
        vars: &vars,
        fns: &BTreeMap::new(),
        ir_budget: &ir_budget,
    };
    let var = Expr {
        kind: ExprKind::Var("value".into()),
        span,
    };
    let scope = VarScope::Root(&vars);
    let env = LowerEnv {
        ctx: &ctx,
        scope: &scope,
    };
    let mut budget = LowerBudget {
        depth: 0,
        nodes: MAX_EXPR_NODES - 2,
        bytes: 0,
        modular_fn_check: false,
    };
    assert!(lower_res(&var, Some(Base::Int), env, &mut budget).is_err());
    assert_eq!(budget.nodes, MAX_EXPR_NODES - 1);
    budget.nodes = MAX_EXPR_NODES - 3;
    assert!(lower_res(&var, Some(Base::Int), env, &mut budget).is_ok());
    assert_eq!(budget.nodes, MAX_EXPR_NODES);
    Ok(())
}

#[test]
fn literal_byte_amplification_is_charged_before_cloning() -> Result<(), Diagnostic> {
    let span = Span::new(0, 0);
    let ty = ScalarTy::required(Base::Text);
    let payload = "a".repeat(MAX_EXPR_BYTES / 2 + 1);
    let value = make_expr(ty, Term::Lit(Value(ty, Payload::Text(payload))));
    let arg = LoweredArg::new(value, span)?;
    assert_eq!(arg.bytes, MAX_EXPR_BYTES / 2 + 1);
    let vars = BTreeMap::from([("s".to_owned(), arg)]);
    let ir_budget = IrBudget::default();
    let ctx = ExprLowerCtx {
        fields: &[],
        vars: &vars,
        fns: &BTreeMap::new(),
        ir_budget: &ir_budget,
    };
    let var = Expr {
        kind: ExprKind::Var("s".into()),
        span,
    };
    let scope = VarScope::Root(&vars);
    let env = LowerEnv {
        ctx: &ctx,
        scope: &scope,
    };
    let mut budget = LowerBudget {
        depth: 0,
        nodes: 0,
        bytes: 0,
        modular_fn_check: false,
    };
    assert!(lower_res(&var, Some(Base::Text), env, &mut budget).is_ok());
    assert!(lower_res(&var, Some(Base::Text), env, &mut budget).is_err());
    assert!(ir_budget.charge_bytes(MAX_PROGRAM_IR_BYTES, span).is_err());
    Ok(())
}

#[test]
fn program_budget_is_shared_and_overflow_does_not_change_it() -> Result<(), Diagnostic> {
    let span = Span::new(0, 0);
    let budget = IrBudget::default();
    budget.charge(MAX_PROGRAM_IR_NODES - 1, span)?;
    assert!(budget.charge(usize::MAX, span).is_err());
    budget.charge(1, span)?;
    assert!(budget.charge(1, span).is_err());
    Ok(())
}
