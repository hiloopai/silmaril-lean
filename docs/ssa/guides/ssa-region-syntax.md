# Named regions and programs for Neel Krishnaswami’s SSA

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
the SSA representations, translations and dominance theory in *ssa-v2*
(revision `80df7eaef18731316a51ccf036a32b6eb662b033`). This guide covers
new Silmaril notation and examples. The quotations construct his existing
types and use the [same binding rules](ssa-label-syntax.md) as the λ_iter,
λ_lab and EEC† quotations.

## Jumps and local blocks

The first list names the input values. The second names the exits. Each
list names a prefix of its context, starting at index zero.

```lean
import Silmaril.SSA.LabelSyntax.Lexical.Defs

open SSA
open scoped Silmaril.SSA.LabelSyntax

variable {S : Sig} {A B : S.Ty}

example : Rgn S [A, B] [B] :=
  lexSSA% [a, b] [out] {
    where { br start(a) } [
      start(x : A) => br finish(inl(b)),
      finish(y : .sum B A) => case y of | ok => br out(ok) | retry => br start(retry)
    ]
  }

example (f : S.EOp) : Rgn S [S.esrc f] [S.etrg f] :=
  lexSSA% [a] [out] { let x ← eop(f, a); br out(x) }
```

* `br k(v)` sends one pure argument to the named label. `abort(v)` uses
  the derived region `Rgn.abort` for a pure argument of type zero.
* `let x := a; r`, `let (x, y) := a; r` and `case a of | x => r | y => s`
  check the λ_iter expression `a` at `.pure`. Use `←` in place of `:=`,
  or `case!` in place of `case`, to check it at `.imp`.
* `where { entry } [k(x : A) => r, …]` names all local labels in
  declaration order **before** expanding any body. Both the entry and
  every block see the labels prepended to the enclosing exit context.
  Each block sees its own parameter at value index zero and then the
  surrounding values. Bindings inside the entry are local to the entry.
* A nested label can shadow an outer one. Duplicates in the same list
  are errors. Label names and value names are separate. `embed(t)` takes
  a Lean term with exactly the context at the insertion site.

## Ordinary SSA

```lean
import Silmaril.SSA.LabelSyntax.Ordinary.Defs

open SSA
open scoped Silmaril.SSA.LabelSyntax

variable {S : Sig} {A B : S.Ty}

example : Ord.Blk S [.prod A B] [A, B] [.prod B A] :=
  ssaBlock% [p] [out] { let (x, y) := p; br out((y, x)) }

noncomputable example : Ord.WfProg S [.prod A B] [.prod A B] :=
  wfSSA% [p] [out] {
    let (x, y) := p;
    where { br first(x) } [
      first(a : A) => br second((a, y)),
      second(b : .prod A B) => br out(b)
    ]
  }
```

Here `y` is available in `first` because the product is unpacked before
the where-block. The binding telescope of the flat block is `[A, B]`
in declaration order. Inside its body the value context starts with
`[B, A]`.

| Quotation | Result in `SSA.Ord` | Accepted body |
| --- | --- | --- |
| `ssaVal% [xs] { … }` | `Val S Γ A` | Variable, unit, pair, injection, result type annotation or splice |
| `ssaTerm% [xs] [ks] { … }` | `Tmr S Γ J` | Jump, abort or case with terminator arms |
| `ssaBlock% [xs] [ks] { … }` | `Blk S Γ Δ J` | Atomic bindings followed by a terminator |
| `anfSSA% [xs] [ks] { … }` | `ARgn S Γ L` | Atomic bindings, abort bindings, jumps, cases with region arms and where-blocks |
| `strictSSA% [xs] [ks] { … }` | `SRgn S Γ L` | Atomic bindings followed by a terminator, optionally with strict local blocks |
| `wfSSA% [xs] [ks] { … }` | `WfProg S Γ L` | A strict region passed to `SRgn.erase` |

Atomic bindings use `let x := v; …`, `let (x, y) := v; …`,
`let x := pop(p, v); …` or `let x := eop(f, v); …`. Only ANF supports
`let x := abort(v); …`. Ordinary SSA values exclude instructions and loops.
Strict regions require a terminator as the entry of each where-block.
A bare strict terminator has an empty block table.

`wfSSA%` uses the source’s noncomputable choice of a dominance derivation.
For the data alone, take `.iface` and `.prog` on a typed `strictSSA%` term.
The notation does not infer a nesting tree from an arbitrary flat graph,
minimize block interfaces or assert that every declared exit is used.

## API, source and verification

In `Silmaril.SSA.LabelSyntax`,
[`Lexical.expand`](../../../Silmaril/SSA/LabelSyntax/Lexical/Defs.lean)
takes value identifiers, label identifiers and a parsed `Body`.
[`Ordinary.expand`](../../../Silmaril/SSA/LabelSyntax/Ordinary/Defs.lean)
also takes an initial `Ordinary.Form`. Both return Lean constructor syntax.
The corresponding `elaborate` functions take an expected Lean type as their
last argument. The [lexical](../../../Silmaril/SSA/LabelSyntax/Lexical/Thms.lean)
and [ordinary](../../../Silmaril/SSA/LabelSyntax/Ordinary/Thms.lean) headers
include small client elaborators and negative tests.

In Krishnaswami’s *λ_SSA, ordinary SSA, and the label calculus*
(`notes/ssa.md`), the corresponding files under `lean/SSA/` are as follows.

| Sections | Source | Checked correspondence |
| --- | --- | --- |
| §§1–2 | `Lex/Syntax.lean`, `Lex/Lets.lean`, `Lex/Back.lean`, `Lab/Record.lean` | `Lexical.tr_second` and `Lexical.tr_forward` compute `Rgn.tr` as named λ_lab syntax. |
| §§3.1–3.2, 4.1 | `Ord/Syntax.lean`, `Ord/Reg.lean` | `Ordinary.rgn_swap` and `Ordinary.rgn_instruction` compute `Blk.rgn` as lexical syntax. |
| §§1.4, 3.3, 4.2 | `Ord/Strict.lean`, `Ord/Dominance.lean`, `Ord/Erase.lean` | `Ordinary.recover_pair` proves `Rgn.Eqv` after converting the example program back using its dominance derivation. The [proof](../../../Silmaril/Proofs/SSA/LabelSyntax/Ordinary.lean) uses `SRgn.reg_erase` and removes empty where-blocks. |

The notes credit Ghalayini and Krishnaswami’s
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2)
and Leißa and Griebler’s
[*SSA without Dominance for Higher-Order Programs*](https://arxiv.org/abs/2604.09961).
The program example concerns Krishnaswami’s strict-region erasure.

```sh
lake --wfail build +Silmaril.SSA.LabelSyntax.Lexical.Thms +Silmaril.SSA.LabelSyntax.Ordinary.Thms
```

To audit the public example theorems, import both modules and run the following commands.

```lean
#print axioms Silmaril.SSA.LabelSyntax.Lexical.tr_second
#print axioms Silmaril.SSA.LabelSyntax.Lexical.tr_forward
#print axioms Silmaril.SSA.LabelSyntax.Ordinary.rgn_swap
#print axioms Silmaril.SSA.LabelSyntax.Ordinary.rgn_instruction
#print axioms Silmaril.SSA.LabelSyntax.Ordinary.recover_pair
```
