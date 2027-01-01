// SPDX-License-Identifier: Apache-2.0
//! CLI runner for the `up-subscription-core` Rust-vs-Lean Differential Random Testing (DRT) oracle.

use std::path::PathBuf;
use std::process::ExitCode;

use up_subscription_diag_drt::{DEFAULT_SEED, default_oracle_path, run_full_drt};

fn parse_seed(raw: &str) -> Result<u64, String> {
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        if hex.is_empty() || hex.starts_with('+') {
            return Err(format!(
                "invalid --seed value '{raw}': expected hexadecimal digits after prefix"
            ));
        }
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid --seed value '{raw}': {e}"))
    } else {
        raw.parse::<u64>()
            .map_err(|e| format!("invalid --seed value '{raw}': {e}"))
    }
}

fn parse_args_from<I>(mut args: I) -> Result<(PathBuf, u64), String>
where
    I: Iterator<Item = String>,
{
    let mut oracle = default_oracle_path();
    let mut seed = DEFAULT_SEED;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--oracle" => {
                let val = args
                    .next()
                    .ok_or_else(|| "--oracle requires a path argument".to_owned())?;
                oracle = PathBuf::from(val);
            }
            "--seed" => {
                let val = args
                    .next()
                    .ok_or_else(|| "--seed requires a u64 argument".to_owned())?;
                seed = parse_seed(&val)?;
            }
            other => {
                return Err(format!(
                    "unknown argument '{other}' (supported: --oracle <PATH>, --seed <U64|0xHEX>)"
                ));
            }
        }
    }
    Ok((oracle, seed))
}

fn parse_args() -> Result<(PathBuf, u64), String> {
    parse_args_from(std::env::args().skip(1))
}

fn main() -> ExitCode {
    let (oracle, seed) = match parse_args() {
        Ok(v) => v,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    };

    match run_full_drt(&oracle, seed) {
        Ok((report, live_neg)) => {
            println!(
                "DRT PASS: {}/{} vectors matched (0 divergences, seed=0x{seed:016x}); negative controls PASS (comparator=1/1, live_oracle={live_neg}/{live_neg})",
                report.matched, report.total
            );
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("{msg}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{DEFAULT_SEED, parse_args_from, parse_seed};

    #[test]
    fn parse_seed_accepts_decimal_and_hex() {
        assert_eq!(parse_seed("0"), Ok(0));
        assert_eq!(parse_seed("42"), Ok(42));
        assert_eq!(parse_seed("18446744073709551615"), Ok(u64::MAX));
        assert_eq!(parse_seed("0x0"), Ok(0));
        assert_eq!(parse_seed("0X0"), Ok(0));
        assert_eq!(parse_seed("0x5550535542445254"), Ok(DEFAULT_SEED));
        assert_eq!(parse_seed("0X5550535542445254"), Ok(DEFAULT_SEED));
        assert_eq!(parse_seed("0xdeadBEEF"), Ok(0xdead_beef));
        assert_eq!(parse_seed("0XdeadBEEF"), Ok(0xdead_beef));
        assert_eq!(parse_seed("0xffffffffffffffff"), Ok(u64::MAX));
        assert_eq!(parse_seed("0XFFFFFFFFFFFFFFFF"), Ok(u64::MAX));
    }

    #[test]
    fn parse_seed_rejects_malformed_and_overflow() {
        for bad in [
            "",
            "0x",
            "0X",
            "0x+1",
            "0X+1",
            "0x-1",
            "0x1g",
            "0Xzz",
            "0x1_0",
            "deadbeef",
            "-1",
            " 42",
            "42 ",
            "18446744073709551616",
            "99999999999999999999999999",
            "0x10000000000000000",
            "0X10000000000000000",
        ] {
            assert!(
                parse_seed(bad).is_err(),
                "expected parse_seed({bad:?}) to fail"
            );
        }
    }

    #[test]
    fn parse_args_from_accepts_hex_and_decimal_seed() {
        let hex_args = ["--seed", "0x5550535542445254"]
            .into_iter()
            .map(str::to_owned);
        assert_eq!(parse_args_from(hex_args).map(|(_, s)| s), Ok(DEFAULT_SEED));

        let dec_args = ["--seed", "12345"].into_iter().map(str::to_owned);
        assert_eq!(parse_args_from(dec_args).map(|(_, s)| s), Ok(12_345));

        let bad_args = ["--seed", "0x10000000000000000"]
            .into_iter()
            .map(str::to_owned);
        assert!(parse_args_from(bad_args).is_err());
    }
}
