//! Hash lists, as read by `trace-archive cas get` and `trace-archive cas verify`: blank lines and
//! lines starting with `#` (after leading whitespace) are skipped; on any other
//! line only the first whitespace-delimited token is taken. There are no fixed
//! widths, so `trace-archive cas put … 2>&1 | trace-archive cas verify -` round-trips.

use super::cid::Cid;

/// Parses a hash list. Errors name the 1-based line number and the token.
pub fn parse(text: &str) -> Result<Vec<Cid>, String> {
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let trimmed = line.trim_start();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let token = trimmed.split_whitespace().next().unwrap_or_default();
        let cid = Cid::parse(token).map_err(|e| format!("line {}: {token:?}: {e}", i + 1))?;
        out.push(cid);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_and_blank() {
        assert_eq!(parse("").unwrap(), vec![]);
        assert_eq!(parse("\n\n   \n\t\n").unwrap(), vec![]);
    }

    #[test]
    fn comments_skipped() {
        let a = Cid::of(b"a");
        let text = format!("# header\n{a}\n   # indented comment\n\t#tab comment\n#{a}\n");
        assert_eq!(parse(&text).unwrap(), vec![a]);
    }

    #[test]
    fn first_token_only() {
        let a = Cid::of(b"a");
        let b = Cid::of(b"b");
        let text = format!("{a} some trailing text\n  {b}\tfile.txt 12 KB\n{a}   # note\n");
        assert_eq!(parse(&text).unwrap(), vec![a, b, a]);
    }

    #[test]
    fn crlf_and_no_trailing_newline() {
        let a = Cid::of(b"a");
        let b = Cid::of(b"b");
        let text = format!("{a}\r\n{b}");
        assert_eq!(parse(&text).unwrap(), vec![a, b]);
    }

    #[test]
    fn hex_lines() {
        let a = Cid::of(b"a");
        let text = format!("{}\n{}\n", a.hex(), a.hex().to_ascii_uppercase());
        assert_eq!(parse(&text).unwrap(), vec![a, a]);
    }

    #[test]
    fn put_output_round_trips() {
        let a = Cid::of(b"first");
        let b = Cid::with_codec(super::super::cid::Codec::DagCbor, b"second");
        // Interleaved stderr and stdout of `trace-archive cas put … 2>&1`.
        let text = format!(
            "# scrubbed 2 secrets (anthropic-oauth)\n\
             # uploaded {a} (1.2 MB)\n\
             {a}\n\
             # exists {b}\n\
             {b}\n\
             # dry-run {a} (512 B)\n\
             {a}\n"
        );
        assert_eq!(parse(&text).unwrap(), vec![a, b, a]);
    }

    #[test]
    fn error_names_line_and_token() {
        let a = Cid::of(b"a");
        let text = format!("# c\n\n{a}\nnot-a-cid trailing\n");
        let e = parse(&text).unwrap_err();
        assert!(e.starts_with("line 4: \"not-a-cid\""), "{e}");
        assert!(!e.contains("trailing"), "{e}");

        let e = parse("QmYwAPJzv5CZsnA625s3Xf2nemtYgPpHdWEz79ojWnPbdG\n").unwrap_err();
        assert!(e.starts_with("line 1:"), "{e}");
        assert!(e.contains("CIDv0"), "{e}");
    }
}
