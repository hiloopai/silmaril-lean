"""Portable WAT (`wax-full-lean -f wat --desugar --portable`) against upstream's `--desugar`.

The opt-in portable profile (`Wat.Portable`) is upstream's plain WAT with the repairs of
the conformance inventory applied; `-f wat` and `-f wat --desugar` stay upstream's text. This module states exactly how
each repaired output may differ from upstream's, so that a check can tell a repair from a
regression.

`same_up_to_f1(cand, ref)` holds when `cand` is `ref` with F1 applied (`Wat.TypeSection`):
- both are lists of the same module fields, inside the same `(module …` head if any;
- the fields that are not type definitions are identical and in the same order;
- the candidate's type definitions all come first: `ref`'s own `(type …)`/`(rec …)`
  fields, identical and in order, then zero or more added **unnamed** `(type (func …))`
  fields (the implicit types).

Both texts are compared after dropping comment (`;;`) and blank lines, as the other text
checks do. A field is compared as written: an indentation or spelling change elsewhere is
not F1, and fails. Text at the top level (or between a module's fields) that is not a
parenthesized form makes the relation fail; it is never skipped.

**Limits of the relation.** It is a syntactic check on the printed text, not on modules:
- it splits forms by parentheses and string literals only. Whole-line `;;` comments are
  dropped; a `;;` comment after code on the same line, or a block comment `(; … ;)`, is
  not parsed as a comment (a block comment is taken as a form and compared as written);
- an added type must *start* `(type (func`; its body is not checked against anything, so
  the relation does not show that the added types are the binary's implicit types. That
  is checked by reassembly (the conformance harness, `modules.py` item 14) and by
  `Wat.TypeSectionTests`;
- a pinned inline use (`(type x)` added by F1) is outside the relation and fails, which is
  how the sweep shows that no corpus use is pinned;
- the `collapse` variant also collapses whitespace inside string literals.
"""
import re

ADDED = re.compile(r"\(type \(func[\s)]")


def strip_trivia(text):
    return "".join(l + "\n" for l in text.splitlines()
                   if l.strip() and not l.strip().startswith(";;"))


def forms(text):
    """The top-level parenthesized forms of `text`, as written, stripped. A string literal
    may hold parentheses; `;;` lines are expected to be dropped already. Anything else at
    the top level (bare tokens, a string, a stray `)`) is a ValueError, never skipped."""
    out, depth, start, i, in_str = [], 0, None, 0, False
    while i < len(text):
        c = text[i]
        if in_str:
            if c == "\\":
                i += 1
            elif c == '"':
                in_str = False
        elif depth == 0 and c not in "( \t\r\n":
            raise ValueError(f"text outside a form at offset {i}: {text[i:i + 20]!r}")
        elif c == '"':
            in_str = True
        elif c == "(":
            if depth == 0:
                start = i
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                out.append(text[start:i + 1].strip())
            if depth < 0:
                raise ValueError("unbalanced parentheses")
        i += 1
    if depth != 0 or in_str:
        raise ValueError("unbalanced text")
    return out


def fields(text, collapse=False):
    """(head, fields): `head` is the `(module …` part before the first field of a named
    module, else None. With `collapse`, every run of whitespace in the head and in each
    field is collapsed to one space (`str.split`), which also collapses whitespace inside
    string literals."""
    norm = (lambda f: " ".join(f.split())) if collapse else (lambda f: f)
    fs = forms(strip_trivia(text))
    if len(fs) == 1 and fs[0].startswith("(module") and fs[0][len("(module")] in " \n)":
        inner = fs[0][len("(module"):-1]
        cut = inner.find("(")
        cut = len(inner) if cut < 0 else cut
        head = "(module" + inner[:cut].rstrip()
        return norm(head), [norm(f) for f in forms(inner[cut:])]
    return None, [norm(f) for f in fs]


def is_type(f):
    return f.startswith("(type ") or f.startswith("(type\n") or f.startswith("(rec")


def same_up_to_f1(cand, ref, collapse=False):
    """`cand` is `ref` with F1 applied (see the module doc). With `collapse`, fields are
    compared with whitespace collapsed (`fields`): a weaker relation, reported apart."""
    try:
        ch, cf = fields(cand, collapse)
        rh, rf = fields(ref, collapse)
    except (ValueError, AssertionError, IndexError):
        return False
    if ch != rh:
        return False
    ct = [f for f in cf if is_type(f)]
    rt = [f for f in rf if is_type(f)]
    hoisted = cf[:len(ct)] == ct
    rest_same = [f for f in cf if not is_type(f)] == [f for f in rf if not is_type(f)]
    added = ct[len(rt):]
    return (hoisted and rest_same and ct[:len(rt)] == rt
            and all(ADDED.match(f) for f in added))
