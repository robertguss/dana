use dana::core::bigint::BigInt;
use dana::core::syntax::ChartKind;
use dana::oracle::value::{ChartVal, ReportBlock, ReportVal, Val};
use dana::viz::report::{render_html_report, render_markdown_report};
use dana::viz::svg::render_chart_svg;

#[test]
fn html_report_preserves_exact_order_and_is_zero_cdn_xss_safe() {
    let mut rep = ReportVal {
        title: "Q1 <script>alert(1)</script> Review".to_string(),
        ..ReportVal::default()
    };
    rep.push_heading(2, "Overview".to_string());
    rep.push_kpi_row(vec![
        (
            "Revenue".to_string(),
            "$1.2M".to_string(),
            Some("+12%".to_string()),
        ),
        ("Users".to_string(), "4200".to_string(), None),
    ]);
    rep.push_table(
        vec!["region".to_string(), "sales".to_string()],
        vec![
            vec![
                Val::Text("West <b>bold</b>".to_string()),
                Val::Int(BigInt::from(200)),
            ],
            vec![Val::Text("East".to_string()), Val::Int(BigInt::from(100))],
        ],
    );
    rep.push_callout("warn".to_string(), "Watch Q2 churn".to_string());
    rep.push_summary("Final takeaway".to_string());
    rep.push_tabs(vec![
        (
            "Summary Tab".to_string(),
            vec![ReportBlock::Markdown("Tab A content".to_string())],
        ),
        (
            "Detail Tab".to_string(),
            vec![ReportBlock::Markdown("Tab B content".to_string())],
        ),
    ]);

    let html = render_html_report(&rep);
    assert!(html.starts_with("<!doctype html>"));
    assert!(!html.contains("http://") && !html.contains("https://"));
    assert!(!html.contains("<script>alert(1)</script>"));
    assert!(html.contains("&lt;script&gt;alert(1)&lt;/script&gt;"));
    assert!(html.contains("&lt;b&gt;bold&lt;/b&gt;"));
    assert!(html.contains("data-theme=\"light\""));
    assert!(html.contains("dana-theme-toggle"));
    assert!(html.contains("@media print"));
    assert!(html.contains("table-search"));
    assert!(html.contains("csv-export"));
    assert!(html.contains("role=\"tablist\""));

    let body = &html[html.find("<main").expect("missing main")..];
    let pos_overview = body.find("<h2>Overview</h2>").expect("missing heading");
    let pos_kpi = body.find("kpi-row").expect("missing kpi");
    let pos_table = body.find("table-card").expect("missing table");
    let pos_callout = body.find("Watch Q2 churn").expect("missing callout");
    let pos_summary = body.find("Final takeaway").expect("missing summary");
    let pos_tabs = body.find("dana-tabs").expect("missing tabs");
    assert!(pos_overview < pos_kpi);
    assert!(pos_kpi < pos_table);
    assert!(pos_table < pos_callout);
    assert!(pos_callout < pos_summary);
    assert!(pos_summary < pos_tabs);

    let md = render_markdown_report(&rep);
    assert!(md.find("## Overview") < md.find("Watch Q2 churn"));
    assert!(md.find("Watch Q2 churn") < md.find("> Final takeaway"));
}

#[test]
fn svg_line_chart_sorts_points_prevents_label_overlap_and_exposes_legend_toggles() {
    let chart = ChartVal {
        kind: ChartKind::Line,
        title: "Unsorted Trend".to_string(),
        col_names: vec!["x".to_string(), "y".to_string(), "grp".to_string()],
        x_col: Some("x".to_string()),
        y_col: Some("y".to_string()),
        color_col: Some("grp".to_string()),
        series: vec![
            vec![
                Val::Int(BigInt::from(30)),
                Val::Int(BigInt::from(10)),
                Val::Int(BigInt::from(20)),
                Val::Int(BigInt::from(11)),
                Val::Int(BigInt::from(12)),
            ],
            vec![
                Val::Int(BigInt::from(300)),
                Val::Int(BigInt::from(100)),
                Val::Int(BigInt::from(200)),
                Val::Int(BigInt::from(110)),
                Val::Int(BigInt::from(120)),
            ],
            vec![
                Val::Text("A".to_string()),
                Val::Text("A".to_string()),
                Val::Text("A".to_string()),
                Val::Text("B".to_string()),
                Val::Text("B".to_string()),
            ],
        ],
        ..ChartVal::default()
    };

    let svg = render_chart_svg(&chart);
    assert!(svg.contains("data-series=\"0\""));
    assert!(svg.contains("data-series-toggle=\"0\""));
    assert!(svg.contains("class=\"chart-pt\""));

    let poly_start = svg.find("points=\"").expect("missing polyline points") + 8;
    let poly_end = svg[poly_start..].find('"').expect("unterminated points") + poly_start;
    let xs: Vec<f64> = svg[poly_start..poly_end]
        .split_whitespace()
        .map(|pair| pair.split(',').next().unwrap().parse::<f64>().unwrap())
        .collect();
    assert!(
        xs.windows(2).all(|w| w[0] <= w[1]),
        "line polyline x coords must be sorted monotonically: {xs:?}"
    );
}
