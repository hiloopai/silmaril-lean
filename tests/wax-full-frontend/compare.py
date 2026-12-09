"""Compare the reference binary's verdicts with the Lean front end's.

usage: compare.py MODE ORACLE LEAN
MODE `parse`: the accept/reject verdicts must be equal.
MODE `lex`: the Lean lexer runs alone, so it must accept everything the binary accepts, and
reject everything the binary rejects with a lexical diagnostic (`LEXICAL` below). A syntax error
upstream says nothing about the lexer.
"""

import sys

# Messages raised by `lexer.ml` and by sedlex's UTF-8 decoder (`parsing.ml`).
LEXICAL = (
    "Unexpected character",
    "Malformed comment",
    "Malformed string",
    "Malformed Unicode escape",
    "Invalid Unicode character",
    "Input file contains malformed UTF-8",
    "Syntax error.",
)


def load(path):
    verdicts = {}
    with open(path, encoding="utf-8", errors="replace") as fh:
        for line in fh:
            parts = line.rstrip("\n").split(" ", 3)
            if len(parts) >= 2:
                verdicts[parts[1]] = (parts[0], parts[3] if len(parts) > 3 else "")
    return verdicts


def main(mode, oracle_path, lean_path):
    oracle = load(oracle_path)
    lean = load(lean_path)
    counts = {"ACCEPT": 0, "REJECT": 0, "unconstrained": 0}
    mismatches = []
    for path in sorted(oracle):
        verdict, message = oracle[path]
        mine = lean.get(path, ("MISSING", ""))
        if mode == "lex" and verdict == "REJECT" and not message.startswith(LEXICAL):
            counts["unconstrained"] += 1
            continue
        if mine[0] == verdict:
            counts[verdict] += 1
        else:
            mismatches.append((path, verdict, message, mine))
    print(
        f"{mode}: files={len(oracle)} agree_accept={counts['ACCEPT']} "
        f"agree_reject={counts['REJECT']} unconstrained={counts['unconstrained']} "
        f"mismatches={len(mismatches)}"
    )
    for path, verdict, message, mine in mismatches:
        print(f"MISMATCH {path}: wax={verdict} ({message}) lean={mine[0]} ({mine[1]})")
    return 1 if mismatches else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2], sys.argv[3]))
