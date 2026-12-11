"""Reflect finite lookup tables and the ordered operator families from the pinned lexer.mll."""

import hashlib
import json
import re

SHA256 = "7831578006728b1b69098929ad0aa84c0ef47b43424e62cf233e94854f130b36"
LITERAL = r'"(?:[^"\\]|\\.)*"'


def charset(text):
    if not re.fullmatch(r"\[(?:'.')+\]", text):
        raise SystemExit(f"unexpected character class {text!r}")
    return "".join(re.findall(r"'(.)'", text))


def tables(text):
    start = text.index("let kw_table")
    stop = text.index("\nlet ws")
    words = re.findall(r'\("(\w+)"\)?,\s+\(fun x -> (\w+)\(', text[start:stop])
    if len(words) != text[start:stop].count("fun x ->"):
        raise SystemExit("unrepresented keyword rule")
    alphabet = charset(re.search(r"^let oper_char = (.+)$", text, re.M)[1])
    symbols, bits, fixed, families = [], [], [], []
    # Only the single-line, fixed token rules between Dot and the comment
    # opener. The other rules describe infinite languages or lexer states.
    start = text.index('\n  | "."')
    stop = text.index('\n  | "(*"', start)
    for line in text[start:stop].splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(rf'\s*\| ({LITERAL}(?: \| {LITERAL})*)(?: as i)?\s+{{ \((\w+)\(.+ }}', line)
        if not m:
            raise SystemExit(f"unrepresented fixed token rule {line!r}")
        for spelling in re.findall(LITERAL, m[1]):
            s, tag = json.loads(spelling), m[2]
            if re.fullmatch(r"[a-zA-Z_]+", s):
                words.append((s, tag))
            elif s[0] not in ".:" and all(c in alphabet for c in s):
                fixed.append((s, tag))
            elif s in ("#0", "#1"):
                bits.append((s, tag))
            elif len(s) in (1, 2):
                symbols.append((s, tag))
            else:
                raise SystemExit(f"unrepresented punctuation {s!r}")
    if bits != [("#0", "HashZero"), ("#1", "HashOne")]:
        raise SystemExit("unexpected bit token rules")
    for line in text[stop:].splitlines():
        if " oper_char" not in line:
            continue
        m = re.fullmatch(rf'\s*\| (.+) oper_char([*+]) as i\s+{{ \((\w+)\(.+ }}', line)
        if not m:
            raise SystemExit(f"unrepresented operator rule {line!r}")
        if m[1].startswith("["):
            first, more = charset(m[1]), ""
        else:
            prefix = json.loads(m[1])
            first, more = prefix[0], prefix[1:]
        families.append(f'⟨"{first}", "{more}".toList, {str(m[2] == "+").lower()}, "{m[3]}"⟩')
    return words, alphabet, symbols, fixed, families


def pairs(rows):
    return "[" + ", ".join(f"({json.dumps(s)}, {json.dumps(t)})" for s, t in rows) + "]"


def verify(run, work, src):
    data = (src / "src/lexer.mll").read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise SystemExit("lexer.mll differs from the pin")
    text = data.decode("ascii")
    plain = charset(re.search(r"^let char = letter\|digit\|(.+)\|escape_sequence$", text, re.M)[1])
    words, alphabet, symbols, fixed, families = tables(text)
    reserved = [s for s, _ in words if s not in {"true", "false"}]
    singles = "".join(s for s, _ in symbols if len(s) == 1)
    doubles = [s for s, _ in symbols if len(s) == 2]
    proof = work / "Lexicon.lean"
    proof.write_text(f"""module
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Lexicon.Thms
open Silmaril.Logic.Lem.Surface Lexer Parser.Certificate
set_option maxRecDepth 20000

example : symbolWords = {json.dumps(reserved)} := rfl
example : ({pairs(words)} : List (String × String)).all
    (fun p => tag (identifierKind p.1) == some p.2) := by decide +kernel
example : ({pairs(symbols)} : List (String × String)).all
    (fun p => tag (.sym p.1) == some p.2) := by decide +kernel
example : tag (.literal (.bit false)) = some "HashZero" ∧
    tag (.literal (.bit true)) = some "HashOne" := ⟨rfl,rfl⟩
example (c : Char) (n : Nat) : CharCode [c] n ↔
    (c.isAlphanum || {json.dumps(plain)}.contains c) = true ∧ n = c.toNat := by
  constructor
  · intro h; cases h with
    | plain hc => exact ⟨by simpa [or_comm, or_left_comm, or_assoc] using hc, rfl⟩
    | escape he => cases he
  · rintro ⟨hc, rfl⟩; exact .plain (by simpa [or_comm, or_left_comm, or_assoc] using hc)
example (c : Char) : opChar c = {json.dumps(alphabet)}.contains c := rfl
example (c : Char) : punctuation c = {json.dumps(singles)}.contains c := by
  simp [punctuation, or_comm, or_left_comm, or_assoc]
example (c d : Char) : PairSymbol c d ↔ String.ofList [c,d] ∈ {json.dumps(doubles)} := Iff.rfl
example : Lexicon.fixed = {pairs(fixed)} := rfl
example : Lexicon.families = [{", ".join(families)}] := rfl
""", encoding="utf-8")
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", proof)
    print(f"Lexer tables: {len(words)} words, {len(symbols)} punctuation forms, 2 bits, "
          f"{len(fixed)} fixed operators and {len(families)} ordered families")
