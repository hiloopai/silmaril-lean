# Generated soundness on canonical SC LetParIter machines

`GeneratedSoundness.sound` inducts on the actual `LetParIter.Equiv (⊥ : Bool)`
derivation. It compares the two machines produced by canonical `lower` at
any common free environment `γ : CtxDen Γ` and bound environment
`ρ : BoundDen β`. The result is conditional on `Rules R Γ` for a
result-type-indexed relation `R` on `Lowered` packages. Each comparison
keeps the result type fixed and allows the control types to differ.
[Theorem][theorem] · [Dispatcher][dispatch] · [Canonical lowering][lowering]

## Rule obligations

One equivalence field supplies the three structural cases. The other 26
constructors each have one field with the exact typed endpoints and
purity guards from `LetParIter.Equiv`. [Rule types][rules] · [Constructor inventory][inventory]

| Constructors | Evidence used in the induction |
| --- | --- |
| `refl`, `symm`, `trans` | Reflexivity, symmetry and transitivity of `R` at each result type. |
| `native` | The original native `TypedEquiv.Related` witness on the two native typings. The conclusion compares their embedded canonical lowerings. |
| `rename`, `bsubst` | The IH at every source bound environment for the same `γ`. The rule takes the typed renaming or substitution, and `bsubst` takes the purity proof for each image. |
| `op`, `inl`, `inr`, `abort` | The operand IH at `γ, ρ`. |
| `pair`, `par` | Both operand IHs at `γ, ρ`. |
| `let₁`, `let₂` | The operand IH at `γ, ρ` and the body IH at each one- or two-value extension of `ρ`. |
| `case` | The scrutinee IH at `γ, ρ` and each branch IH at every extension by that branch's payload. |
| `iter` | The seed IH at `γ, ρ` and the body IH at every extension by a loop state. |
| `iterUniformity` | The pure state-map guard and the square IH at `(ρ, x)` for every original state `x`. The square relates the lowerings of `Typing.uniformityLeft` and `Typing.uniformityRight`. |
| `swap`, `assoc`, `purePair`, `unitLeft`, `unitRight`, `map`, `parCaseLeft`, `parCaseRight`, `letBeta`, `letEta`, `iterFixpoint`, `iterBind` | The typed operands and the constructor's purity guards wherever applicable. These generators have no recursive premises. |

## Finite projection and future specialization

`completed_sound` proves the same typed machine comparison for
`CompletedEq`, equality of completed open words and typed results. It
rewrites both endpoints with `completed_lower` and uses the existing
`BrookesLetParIter.sound`. This independent finite projection uses the
same `Related` interface and holds without a rule record.
[Finite SC soundness][finite]

A future specialization can instantiate `LoweredRelation` with
ranked weak simulations in both directions, each initialized at the
two machines' entries. It can use simulation reflexivity and composition
for `Rules.equivalence`, and supply the context and generator fields at
the canonical endpoints. The two observation-inclusion theorems then
give equality of completed observations, productive prefix families, and
silent divergence. This development leaves the rule record for that
specialization open. [Ranked weak simulation][simulation]

[theorem]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/GeneratedSoundness/Thms.lean
[dispatch]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/GeneratedSoundness/Dispatch.lean
[rules]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/GeneratedSoundness/Defs.lean
[lowering]: https://github.com/hiloopai/silmaril-lean/pull/5727
[inventory]: brookes-letpariter-generators.md
[finite]: https://github.com/hiloopai/silmaril-lean/pull/3730
[simulation]: https://github.com/hiloopai/silmaril-lean/pull/5865
