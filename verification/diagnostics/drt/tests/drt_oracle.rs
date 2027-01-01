// SPDX-License-Identifier: Apache-2.0
//! Integration tests for the `up-subscription-core` Rust-vs-Lean DRT harness.

use up_subscription_diag_drt::{
    DEFAULT_SEED, DrtCase, LIVE_NEGATIVE_CONTROLS, TOTAL_VECTORS, default_oracle_path,
    generate_corpus, run_full_drt, verify_comparator_negative_control,
};

fn has_col(corpus: &[DrtCase], prefix: &str, col: usize, expected: &str) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict.split_whitespace().nth(col) == Some(expected)
    })
}

fn has_col_prefix(corpus: &[DrtCase], prefix: &str, col: usize, expected_prefix: &str) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict
                .split_whitespace()
                .nth(col)
                .is_some_and(|tok| tok.starts_with(expected_prefix))
    })
}

#[test]
fn drt_corpus_and_comparator_negative_control() -> Result<(), String> {
    let corpus = generate_corpus(DEFAULT_SEED)?;
    if corpus.len() != TOTAL_VECTORS {
        return Err(format!(
            "expected {TOTAL_VECTORS} DRT vectors, got {}",
            corpus.len()
        ));
    }

    // Verify exact column-level corpus non-degeneracy across all 6 categories.
    let col_checks: &[(&str, &str, usize, &str)] = &[
        // expiry: col 2=a1, 4=c12, 7=adm, 8=ttlOk
        ("expiry alive", "expiry ", 2, "1"),
        ("expiry expired", "expiry ", 2, "0"),
        ("expiry covers", "expiry ", 4, "1"),
        ("expiry not covers", "expiry ", 4, "0"),
        ("expiry window admitted", "expiry ", 7, "1"),
        ("expiry window refused", "expiry ", 7, "0"),
        ("expiry ttl valid", "expiry ", 8, "1"),
        ("expiry ttl invalid", "expiry ", 8, "0"),
        // code: col 2=major, 5=dec, 6=try
        ("code v3", "code ", 2, "3"),
        ("code v4", "code ", 2, "4"),
        ("code ok:off", "code ", 6, "ok:off"),
        ("code ok:active", "code ", 6, "ok:active"),
        ("code err:missing", "code ", 6, "err:missing"),
        ("code err:unknown", "code ", 6, "err:unknown"),
        // relay: col 6=topicOk, 7=relVerdict
        ("relay topic valid", "relay ", 6, "1"),
        ("relay topic invalid", "relay ", 6, "0"),
        ("relay refused", "relay ", 7, "none"),
        // sample: col 2=rf, 3=due
        ("sample rf=1", "sample ", 2, "1"),
        ("sample rf=0", "sample ", 2, "0"),
        ("sample due=1", "sample ", 3, "1"),
        ("sample due=0", "sample ", 3, "0"),
        // holders: col 2=upserts, 4=empty, 6=hasPeer, 9=covers
        ("holders full refusal", "holders ", 2, "11110"),
        ("holders full renewal", "holders ", 2, "11111"),
        ("holders empty", "holders ", 4, "1"),
        ("holders nonempty", "holders ", 4, "0"),
        ("holders peer demand", "holders ", 6, "1"),
        ("holders no peer demand", "holders ", 6, "0"),
        ("holders covers", "holders ", 9, "1"),
        ("holders uncovered", "holders ", 9, "0"),
        // state: col 2=liveId, 3=debt, 4=needs, 9=plan, 10=leaveStopDue, 11=expStopDue
        ("state no live start", "state ", 2, "-"),
        ("state has debt", "state ", 3, "1"),
        ("state no debt", "state ", 3, "0"),
        ("state needs start", "state ", 4, "1"),
        ("state covered", "state ", 4, "0"),
        ("state plan overflow", "state ", 9, "none"),
        ("state leave stop due", "state ", 10, "1"),
        ("state leave stop not due", "state ", 10, "0"),
        ("state expiry stop due", "state ", 11, "1"),
        ("state expiry stop not due", "state ", 11, "0"),
    ];
    for &(label, prefix, col, expected) in col_checks {
        if !has_col(&corpus, prefix, col, expected) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} col[{col}] == {expected})"
            ));
        }
    }

    let prefix_checks: &[(&str, &str, usize, &str)] = &[
        ("relay accepted v3", "relay ", 7, "ok:3:"),
        ("relay accepted v4", "relay ", 7, "ok:4:"),
        ("state plan ok", "state ", 9, "ok:"),
        ("state reset ok", "state ", 28, "ok:"),
        ("state reset perm", "state ", 28, "perm:"),
        ("state reset exhausted", "state ", 28, "exhausted:"),
    ];
    for &(label, prefix, col, expected_prefix) in prefix_checks {
        if !has_col_prefix(&corpus, prefix, col, expected_prefix) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} col[{col}] starts with {expected_prefix})"
            ));
        }
    }

    // Verify direct last-holder residual-lease boundary vectors (`state_003` alone vs `state_004` mixed).
    for (id, expected) in [("state_003", "0"), ("state_004", "1")] {
        let found = corpus.iter().find(|c| c.id == id);
        let actual = found.and_then(|c| c.rust_verdict.split_whitespace().nth(10));
        if actual != Some(expected) {
            return Err(format!(
                "DRT direct last-holder vector {id} expected leaveStopDue={expected}, got {actual:?}"
            ));
        }
    }

    verify_comparator_negative_control(&corpus)?;
    Ok(())
}

#[test]
#[ignore = "needs Lean oracle"]
fn drt_live_rust_vs_lean_oracle() -> Result<(), String> {
    let oracle = default_oracle_path();
    if !oracle.is_file() {
        let required = std::env::var("UP_SUBSCRIPTION_DRT_REQUIRE")
            .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
            .unwrap_or(false);
        let prefix = if required {
            "UP_SUBSCRIPTION_DRT_REQUIRE=1: "
        } else {
            ""
        };
        return Err(format!(
            "{prefix}Lean oracle binary is missing at {} (build `lake build up-subscription-drt` in `proofs/` or set `UP_SUBSCRIPTION_DRT_BIN`)",
            oracle.display()
        ));
    }

    let (report, live_neg) = run_full_drt(&oracle, DEFAULT_SEED)?;
    if report.matched != TOTAL_VECTORS
        || !report.divergences.is_empty()
        || live_neg != LIVE_NEGATIVE_CONTROLS
    {
        return Err(format!(
            "unexpected DRT summary: matched={}/{}, divergences={}, live_neg={live_neg}",
            report.matched,
            report.total,
            report.divergences.len()
        ));
    }
    Ok(())
}
