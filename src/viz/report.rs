//! Ordered interactive zero-CDN HTML5 and GitHub-flavored Markdown report renderers.

use std::fmt::Write as _;

use crate::oracle::value::{ReportBlock, ReportVal, Val, unwrap_numeric_float};
use crate::stats::profile::render_profile_terminal;
use crate::viz::svg::render_chart_svg;
use crate::viz::terminal::render_chart_terminal;
use crate::viz::{format_chart_val, xml_escape};

const REPORT_CSS: &str = r#":root { --bg: #f8fafc; --surface: #ffffff; --ink: #0f172a; --muted: #475569; --border: #e2e8f0; --accent: #2563eb; --accent-soft: #eff6ff; --row-alt: #f8fafc; --th-bg: #f1f5f9; }
[data-theme="dark"] { --bg: #0b1120; --surface: #111827; --ink: #f1f5f9; --muted: #94a3b8; --border: #1e293b; --accent: #60a5fa; --accent-soft: #172554; --row-alt: #0f172a; --th-bg: #1e293b; }
* { box-sizing: border-box; }
body { margin: 0; padding: 2rem 1rem; background: var(--bg); color: var(--ink); font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif; line-height: 1.55; }
.container { max-width: 1040px; margin: 0 auto; }
header { display: flex; justify-content: space-between; align-items: flex-start; gap: 1rem; margin-bottom: 1.75rem; padding-bottom: 1rem; border-bottom: 2px solid var(--border); }
h1 { margin: 0; font-size: 1.85rem; letter-spacing: -0.02em; }
h2, h3, h4, h5, h6 { margin: 1.5rem 0 0.75rem; letter-spacing: -0.01em; }
.meta { margin-top: 0.35rem; font-size: 0.85rem; color: var(--muted); }
.btn { background: var(--surface); color: var(--ink); border: 1px solid var(--border); border-radius: 6px; padding: 0.35rem 0.7rem; font-size: 0.82rem; cursor: pointer; }
.btn:hover { border-color: var(--accent); color: var(--accent); }
.summary-card, .callout { background: var(--accent-soft); border-left: 4px solid var(--accent); border-radius: 8px; padding: 0.9rem 1.15rem; margin: 1rem 0; }
.callout-warn { border-left-color: #d97706; }
.callout-success { border-left-color: #16a34a; }
.callout-danger { border-left-color: #dc2626; }
.md-block { margin: 1rem 0; }
.md-block p { margin: 0.4rem 0; }
.kpi-row { display: grid; grid-template-columns: repeat(auto-fit, minmax(170px, 1fr)); gap: 0.9rem; margin: 1.1rem 0; }
.kpi-card { background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 0.9rem 1rem; }
.kpi-label { font-size: 0.78rem; color: var(--muted); text-transform: uppercase; letter-spacing: 0.04em; }
.kpi-value { font-size: 1.5rem; font-weight: 700; margin-top: 0.25rem; font-variant-numeric: tabular-nums; }
.kpi-delta { font-size: 0.8rem; color: var(--accent); margin-top: 0.2rem; }
.chart-card { position: relative; background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 1rem; margin: 1.25rem 0; box-shadow: 0 1px 2px rgba(15,23,42,0.04); }
.chart-card svg { width: 100%; height: auto; display: block; }
.chart-tooltip { position: absolute; display: none; pointer-events: none; background: var(--ink); color: var(--bg); font-size: 0.78rem; padding: 0.35rem 0.55rem; border-radius: 6px; white-space: nowrap; z-index: 10; }
.series-hidden { opacity: 0.08; pointer-events: none; }
.legend-dim { opacity: 0.35; }
.table-card { background: var(--surface); border: 1px solid var(--border); border-radius: 10px; margin: 1.25rem 0; box-shadow: 0 1px 2px rgba(15,23,42,0.04); overflow: hidden; }
.table-toolbar { display: flex; flex-wrap: wrap; gap: 0.5rem; align-items: center; justify-content: space-between; padding: 0.65rem 0.85rem; border-bottom: 1px solid var(--border); }
.table-search { padding: 0.35rem 0.6rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg); color: var(--ink); font-size: 0.85rem; min-width: 190px; }
.table-wrap { overflow-x: auto; }
table { width: 100%; border-collapse: collapse; font-size: 0.9rem; }
thead th { text-align: left; background: var(--th-bg); color: var(--ink); font-weight: 600; padding: 0.65rem 0.85rem; border-bottom: 1px solid var(--border); white-space: nowrap; cursor: pointer; user-select: none; }
thead th[aria-sort="ascending"]::after { content: " ▲"; font-size: 0.7em; }
thead th[aria-sort="descending"]::after { content: " ▼"; font-size: 0.7em; }
tbody td { padding: 0.55rem 0.85rem; border-bottom: 1px solid var(--border); }
tbody tr:nth-child(even) { background: var(--row-alt); }
tbody tr:last-child td { border-bottom: none; }
.num { text-align: right; font-variant-numeric: tabular-nums; }
.table-pager { display: flex; gap: 0.5rem; align-items: center; justify-content: flex-end; padding: 0.55rem 0.85rem; border-top: 1px solid var(--border); font-size: 0.82rem; color: var(--muted); }
.tabs-bar { display: flex; gap: 0.35rem; border-bottom: 1px solid var(--border); margin: 1rem 0 0.75rem; }
.tab-btn { background: transparent; border: none; border-bottom: 2px solid transparent; padding: 0.5rem 0.9rem; cursor: pointer; color: var(--muted); font-weight: 500; }
.tab-btn[aria-selected="true"] { color: var(--accent); border-bottom-color: var(--accent); }
.tab-panel[hidden] { display: none; }
pre.profile-pre { background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 1rem; overflow-x: auto; font-size: 0.82rem; }
@media print {
  body { background: #ffffff; color: #000000; padding: 0; }
  .no-print, .table-toolbar, .table-pager, .tabs-bar { display: none !important; }
  .tab-panel[hidden] { display: block !important; }
  .chart-card, .table-card, .kpi-card { break-inside: avoid; box-shadow: none; }
}"#;

const REPORT_JS: &str = r#"(function(){
  var tb = document.getElementById('dana-theme-toggle');
  if (tb) {
    tb.addEventListener('click', function(){
      var cur = document.documentElement.getAttribute('data-theme');
      document.documentElement.setAttribute('data-theme', cur === 'dark' ? 'light' : 'dark');
    });
  }
  document.querySelectorAll('.dana-tabs').forEach(function(box){
    var btns = box.querySelectorAll(':scope > .tabs-bar .tab-btn');
    var panels = box.querySelectorAll(':scope > .tab-panel');
    btns.forEach(function(btn, idx){
      btn.addEventListener('click', function(){
        btns.forEach(function(b, j){ b.setAttribute('aria-selected', String(j === idx)); });
        panels.forEach(function(p, j){ p.hidden = (j !== idx); });
      });
    });
  });
  document.querySelectorAll('.chart-card').forEach(function(card){
    var svg = card.querySelector('svg');
    var tip = card.querySelector('.chart-tooltip');
    if (!svg) return;
    svg.querySelectorAll('[data-series-toggle]').forEach(function(item){
      item.addEventListener('click', function(){
        var id = item.getAttribute('data-series-toggle');
        var hidden = item.classList.toggle('legend-dim');
        svg.querySelectorAll('.series-group[data-series="' + id + '"]').forEach(function(g){
          g.classList.toggle('series-hidden', hidden);
        });
      });
    });
    if (tip) {
      svg.querySelectorAll('.chart-pt').forEach(function(pt){
        pt.addEventListener('mouseenter', function(ev){
          var s = pt.getAttribute('data-series-name') || '';
          var x = pt.getAttribute('data-x') || '';
          var y = pt.getAttribute('data-y') || '';
          tip.textContent = (s ? s + ': ' : '') + '(' + x + ', ' + y + ')';
          tip.style.display = 'block';
          var rect = card.getBoundingClientRect();
          tip.style.left = Math.max(8, ev.clientX - rect.left + 10) + 'px';
          tip.style.top = Math.max(8, ev.clientY - rect.top - 28) + 'px';
        });
        pt.addEventListener('mouseleave', function(){ tip.style.display = 'none'; });
      });
    }
  });
  document.querySelectorAll('.table-card').forEach(function(card){
    var table = card.querySelector('table');
    var tbody = table && table.tBodies[0];
    if (!tbody) return;
    var allRows = Array.prototype.slice.call(tbody.rows);
    var filtered = allRows.slice();
    var page = 0;
    var pageSize = parseInt(card.getAttribute('data-page-size') || '25', 10) || 25;
    var sortCol = -1, sortAsc = true;
    var search = card.querySelector('.table-search');
    var status = card.querySelector('.pager-status');
    var prevBtn = card.querySelector('.pager-prev');
    var nextBtn = card.querySelector('.pager-next');
    var csvBtn = card.querySelector('.csv-export');
    function render(){
      var start = page * pageSize;
      var end = start + pageSize;
      allRows.forEach(function(r){ r.style.display = 'none'; });
      filtered.forEach(function(r, idx){
        tbody.appendChild(r);
        r.style.display = (idx >= start && idx < end) ? '' : 'none';
      });
      var pages = Math.max(1, Math.ceil(filtered.length / pageSize));
      if (status) status.textContent = filtered.length + ' rows | page ' + (page + 1) + ' / ' + pages;
      if (prevBtn) prevBtn.disabled = page <= 0;
      if (nextBtn) nextBtn.disabled = page + 1 >= pages;
    }
    if (search) {
      search.addEventListener('input', function(){
        var q = search.value.toLowerCase();
        filtered = allRows.filter(function(r){ return r.textContent.toLowerCase().indexOf(q) !== -1; });
        page = 0;
        render();
      });
    }
    table.querySelectorAll('thead th').forEach(function(th, ci){
      th.addEventListener('click', function(){
        if (sortCol === ci) sortAsc = !sortAsc; else { sortCol = ci; sortAsc = true; }
        table.querySelectorAll('thead th').forEach(function(h){ h.removeAttribute('aria-sort'); });
        th.setAttribute('aria-sort', sortAsc ? 'ascending' : 'descending');
        filtered.sort(function(a, b){
          var ca = a.cells[ci], cb = b.cells[ci];
          var na = ca && ca.getAttribute('data-num'), nb = cb && cb.getAttribute('data-num');
          var d = (na !== null && nb !== null && na !== '' && nb !== '')
            ? (parseFloat(na) - parseFloat(nb))
            : (ca ? ca.textContent : '').localeCompare(cb ? cb.textContent : '');
          return sortAsc ? d : -d;
        });
        page = 0;
        render();
      });
    });
    if (prevBtn) prevBtn.addEventListener('click', function(){ if (page > 0) { page--; render(); } });
    if (nextBtn) nextBtn.addEventListener('click', function(){ if ((page + 1) * pageSize < filtered.length) { page++; render(); } });
    if (csvBtn) {
      csvBtn.addEventListener('click', function(){
        var lines = [];
        var hdr = Array.prototype.slice.call(table.querySelectorAll('thead th')).map(function(th){ return '"' + th.textContent.replace(/"/g, '""') + '"'; });
        lines.push(hdr.join(','));
        filtered.forEach(function(r){
          var cells = Array.prototype.slice.call(r.cells).map(function(td){ return '"' + td.textContent.replace(/"/g, '""') + '"'; });
          lines.push(cells.join(','));
        });
        var blob = new Blob([lines.join('\n') + '\n'], { type: 'text/csv;charset=utf-8' });
        var a = document.createElement('a');
        a.href = URL.createObjectURL(blob);
        a.download = 'dana-table.csv';
        a.click();
      });
    }
    render();
  });
})();"#;

fn is_numeric_val(v: &Val) -> bool {
    match v {
        Val::Int(_) | Val::Decimal(_) | Val::Float(_) => true,
        Val::OptSome(inner) => is_numeric_val(inner),
        _ => false,
    }
}

/// Render a [`ReportVal`] into a self-contained, zero-CDN interactive HTML5 application
/// preserving exact builder block order with client-side table search/sort/pagination/CSV,
/// light/dark toggle, `@media print`, and interactive SVG hover/legend toggles.
#[must_use]
pub fn render_html_report(rep: &ReportVal) -> String {
    render_html_report_with_metric_receipts(rep, &[])
}

#[must_use]
pub fn render_html_report_with_metric_receipts(
    rep: &ReportVal,
    receipts: &[crate::attest::SignedReceipt],
) -> String {
    let safe_title = xml_escape(&rep.title);
    let mut out = String::with_capacity(8192);
    let _ = writeln!(
        out,
        "<!doctype html>\n\
         <html lang=\"en\" data-theme=\"light\">\n\
         <head>\n\
         <meta charset=\"utf-8\">\n\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n\
         <title>{safe_title}</title>\n\
         <style>\n{REPORT_CSS}\n</style>\n\
         </head>\n\
         <body>\n\
         <main class=\"container\">\n\
         <header>\n\
         <div><h1>{safe_title}</h1><div class=\"meta\">Generated by Dana Analytics</div></div>\n\
         <button id=\"dana-theme-toggle\" class=\"btn no-print\" type=\"button\">Toggle Theme</button>\n\
         </header>"
    );

    let blocks = rep.ordered_blocks();
    for block in &blocks {
        render_html_block(&mut out, block, receipts);
    }

    let _ = writeln!(
        out,
        "</main>\n<script data-dana-app=\"1\">\n{REPORT_JS}\n</script>\n</body>\n</html>"
    );
    out
}

fn render_html_block(
    out: &mut String,
    block: &ReportBlock,
    receipts: &[crate::attest::SignedReceipt],
) {
    match block {
        ReportBlock::Heading { level, text } => {
            let lv = (*level).clamp(1, 6);
            let _ = writeln!(out, "<h{lv}>{}</h{lv}>", xml_escape(text));
        }
        ReportBlock::Markdown(md) => {
            out.push_str("<section class=\"md-block\">");
            for para in md.split("\n\n") {
                let trimmed = para.trim();
                if !trimmed.is_empty() {
                    let _ = writeln!(out, "<p>{}</p>", xml_escape(trimmed));
                }
            }
            out.push_str("</section>\n");
        }
        ReportBlock::Summary(summary) => {
            let _ = writeln!(
                out,
                "<section class=\"summary-card\"><p>{}</p></section>",
                xml_escape(summary)
            );
        }
        ReportBlock::KpiRow(kpis) => {
            out.push_str("<section class=\"kpi-row\">");
            for (label, value, delta) in kpis {
                let _ = write!(
                    out,
                    "<div class=\"kpi-card\"><div class=\"kpi-label\">{}</div><div class=\"kpi-value\">{}</div>",
                    xml_escape(label),
                    xml_escape(value)
                );
                if let Some(d) = delta {
                    let _ = write!(out, "<div class=\"kpi-delta\">{}</div>", xml_escape(d));
                }
                for receipt in receipts.iter().filter(|receipt| {
                    receipt.payload.metric_name.as_ref() == Some(label)
                        && receipt
                            .payload
                            .metric_value
                            .as_deref()
                            .is_some_and(|encoded| {
                                crate::formats::json::parse_json(encoded)
                                    .is_ok_and(|parsed| parsed.as_str().unwrap_or(encoded) == value)
                            })
                }) {
                    let _ = write!(
                        out,
                        "<details class=\"metric-provenance\"><summary>Metric receipt</summary><pre>{}</pre></details>",
                        xml_escape(&crate::attest::receipt_to_json(receipt)),
                    );
                }
                out.push_str("</div>");
            }
            out.push_str("</section>\n");
        }
        ReportBlock::Callout { kind, text } => {
            let cls = match kind.to_ascii_lowercase().as_str() {
                "warn" | "warning" => "callout callout-warn",
                "success" | "ok" => "callout callout-success",
                "danger" | "error" => "callout callout-danger",
                _ => "callout",
            };
            let _ = writeln!(
                out,
                "<aside class=\"{cls}\"><p>{}</p></aside>",
                xml_escape(text)
            );
        }
        ReportBlock::Chart(chart) => {
            out.push_str("<figure class=\"chart-card\">\n<div class=\"chart-tooltip\"></div>\n");
            out.push_str(&render_chart_svg(chart));
            out.push_str("</figure>\n");
        }
        ReportBlock::Table { headers, rows } => {
            out.push_str("<div class=\"table-card\" data-page-size=\"25\">");
            out.push_str(
                "<div class=\"table-toolbar no-print\">\
                 <input class=\"table-search\" type=\"search\" placeholder=\"Filter rows...\" aria-label=\"Filter rows\">\
                 <button class=\"btn csv-export\" type=\"button\">Export CSV</button>\
                 </div>",
            );
            out.push_str("<div class=\"table-wrap\"><table><thead><tr>");
            for h in headers {
                let _ = write!(out, "<th>{}</th>", xml_escape(h));
            }
            out.push_str("</tr></thead><tbody>");
            for row in rows {
                out.push_str("<tr>");
                for cell in row {
                    let cls = if is_numeric_val(cell) {
                        " class=\"num\""
                    } else {
                        ""
                    };
                    let num_attr = unwrap_numeric_float(cell)
                        .filter(|v| v.is_finite())
                        .map_or_else(String::new, |n| format!(" data-num=\"{n}\""));
                    let _ = write!(
                        out,
                        "<td{cls}{num_attr}>{}</td>",
                        xml_escape(&format_chart_val(cell))
                    );
                }
                out.push_str("</tr>");
            }
            out.push_str("</tbody></table></div>");
            out.push_str(
                "<div class=\"table-pager no-print\">\
                 <span class=\"pager-status\"></span>\
                 <button class=\"btn pager-prev\" type=\"button\">Prev</button>\
                 <button class=\"btn pager-next\" type=\"button\">Next</button>\
                 </div></div>\n",
            );
        }
        ReportBlock::Profile(prof) => {
            let _ = writeln!(
                out,
                "<pre class=\"profile-pre\">{}</pre>",
                xml_escape(&render_profile_terminal(prof))
            );
        }
        ReportBlock::Tabs(tabs) => {
            out.push_str(
                "<div class=\"dana-tabs\"><div class=\"tabs-bar no-print\" role=\"tablist\">",
            );
            for (idx, (label, _)) in tabs.iter().enumerate() {
                let sel = if idx == 0 { "true" } else { "false" };
                let _ = write!(
                    out,
                    "<button class=\"tab-btn\" role=\"tab\" aria-selected=\"{sel}\" type=\"button\">{}</button>",
                    xml_escape(label)
                );
            }
            out.push_str("</div>");
            for (idx, (_, sub_blocks)) in tabs.iter().enumerate() {
                let hid = if idx == 0 { "" } else { " hidden" };
                let _ = write!(out, "<div class=\"tab-panel\" role=\"tabpanel\"{hid}>");
                for sub in sub_blocks {
                    render_html_block(out, sub, receipts);
                }
                out.push_str("</div>");
            }
            out.push_str("</div>\n");
        }
    }
}

fn escape_md_cell(s: &str) -> String {
    s.replace('|', "\\|").replace('\r', "").replace('\n', " ")
}

/// Render a [`ReportVal`] into GitHub-flavored Markdown preserving exact builder block order.
#[must_use]
pub fn render_markdown_report(rep: &ReportVal) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# {}\n", rep.title);
    let mut chart_idx = 0usize;
    for block in &rep.ordered_blocks() {
        render_md_block(&mut out, block, &mut chart_idx);
    }
    out
}

fn render_md_block(out: &mut String, block: &ReportBlock, chart_idx: &mut usize) {
    match block {
        ReportBlock::Heading { level, text } => {
            let hashes = "#".repeat(usize::from((*level).clamp(1, 6)));
            let _ = writeln!(out, "{hashes} {text}\n");
        }
        ReportBlock::Markdown(md) => {
            let _ = writeln!(out, "{}\n", md.trim());
        }
        ReportBlock::Summary(summary) => {
            let _ = writeln!(out, "> {summary}\n");
        }
        ReportBlock::KpiRow(kpis) => {
            for (label, value, delta) in kpis {
                match delta {
                    Some(d) => {
                        let _ = writeln!(out, "- **{label}:** `{value}` ({d})");
                    }
                    None => {
                        let _ = writeln!(out, "- **{label}:** `{value}`");
                    }
                }
            }
            out.push('\n');
        }
        ReportBlock::Callout { kind, text } => {
            let _ = writeln!(out, "> **{}:** {text}\n", kind.to_ascii_uppercase());
        }
        ReportBlock::Chart(chart) => {
            *chart_idx += 1;
            let heading = if chart.title.is_empty() {
                format!("Chart {} ({:?})", *chart_idx, chart.kind)
            } else {
                chart.title.clone()
            };
            let _ = writeln!(out, "## {heading}\n");
            let _ = writeln!(
                out,
                "- Kind: `{:?}`\n- Columns: `{}`\n- Points: {}",
                chart.kind,
                chart.col_names.join("`, `"),
                chart.series.first().map_or(0, Vec::len)
            );
            if let Some((slope, intercept, r2)) = chart.trendline
                && slope.is_finite()
                && intercept.is_finite()
                && r2.is_finite()
            {
                let sign = if intercept >= 0.0 { "+" } else { "-" };
                let _ = writeln!(
                    out,
                    "- OLS Trendline: `y = {:.4}x {sign} {:.3}` (R² = {:.3})",
                    slope,
                    intercept.abs(),
                    r2
                );
            }
            out.push_str("\n```text\n");
            out.push_str(&render_chart_terminal(chart));
            out.push_str("\n```\n\n");
        }
        ReportBlock::Table { headers, rows } => {
            if headers.is_empty() {
                return;
            }
            out.push('|');
            for h in headers {
                let _ = write!(out, " {} |", escape_md_cell(h));
            }
            out.push('\n');
            out.push('|');
            for _ in headers {
                out.push_str(" --- |");
            }
            out.push('\n');
            for row in rows {
                out.push('|');
                for cell in row {
                    let _ = write!(out, " {} |", escape_md_cell(&format_chart_val(cell)));
                }
                out.push('\n');
            }
            out.push('\n');
        }
        ReportBlock::Profile(prof) => {
            out.push_str("```text\n");
            out.push_str(&render_profile_terminal(prof));
            out.push_str("\n```\n\n");
        }
        ReportBlock::Tabs(tabs) => {
            for (label, sub_blocks) in tabs {
                let _ = writeln!(out, "### {label}\n");
                for sub in sub_blocks {
                    render_md_block(out, sub, chart_idx);
                }
            }
        }
    }
}
