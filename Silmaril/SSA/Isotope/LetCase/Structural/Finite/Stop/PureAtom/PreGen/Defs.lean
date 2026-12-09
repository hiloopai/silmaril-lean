module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Defs

/-! # Pure generators with atom results beside a preorder on effectful primitives

`GSig G gsrc gty K P src trg` has two kinds of generators:
- **pure generators** `gen g : gsrc g → gty g`. The argument type `gsrc g` is
  arbitrary: unit, atoms, sums, products and the empty type. The result is
  always the atom sort `gty g`. These are the only primitives passing the
  purity test `false`;
- **effectful primitives** `prim k p : src k → trg k`, one fibre `P k` for each
  key `k`. Each fibre carries a `Preorder`, as in `Ordered.Preorder.PSig`.

`genTheory` has the axioms `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`.
No axiom mentions a pure generator.

The separator `ocodeModel` extends the code model of `PureAtom`:
- a pure generator is a function. On an argument value `x` it answers at once,
  deterministically, with the application code `Code.app (gen g) (encode x)`
  built on the exact typed code of `x`. Codes of nested applications are
  nested trees, and different generators or different arguments give
  different codes;
- an effectful primitive answers with the own-labelled pending tags and
  exchanges of every primitive below it at the same operand, as in
  `Ordered.Preorder.preModel`.

Typed constants (`PreConst`) are the pure generators with unit arguments.

This is the specialization of `PreProd` to atom results (`PTy.atom`):
`GSig`, its constructors, `genTheory`, `ocodeModel` and `ocrun` are the `PreProd`
definitions at `gtrg g := .atom (gty g)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open PreProd (PrSig PTy)

/-- Pure generators `gen g : gsrc g → gty g` and effectful primitives
`prim k p : src k → trg k`. -/
abbrev GSig (G : Type) {α : Type} (gsrc : G → Ty α) (gty : G → α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) : Type :=
  PrSig G gsrc (fun g => PTy.atom (gty g)) K P src trg

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gty : G → α} {K : Type} {P : K → Type}
  {src trg : K → Ty α}

/-- The pure generator `g : gsrc g → gty g`. -/
@[match_pattern] abbrev GSig.gen (g : G) : GSig G gsrc gty K P src trg := PrSig.gen g

/-- The effectful primitive `p : src k → trg k`. -/
@[match_pattern] abbrev GSig.prim (k : K) (p : P k) : GSig G gsrc gty K P src trg :=
  PrSig.prim k p

variable [∀ k, Preorder (P k)]

/-- The primitive axioms `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`. -/
abbrev genTheory : TypedRelation Empty (GSig G gsrc gty K P src trg) (Ty α) :=
  PreProd.prodTheory

/-- A pure generator builds its application code on the argument's code; a
primitive answers with the own-labelled pending traces of every primitive below
it. -/
abbrev ocodeModel : Isotope.Semantics.InstructionModel (CVal α (GSig G gsrc gty K P src trg))
    (GSig G gsrc gty K P src trg) (CObs α (GSig G gsrc gty K P src trg)) :=
  PreProd.ocodeModel

/-- Run an exact derivation in the ordered code model. -/
abbrev ocrun {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty (GSig G gsrc gty K P src trg) n}
    {A : Ty α} (d : Derivation (GSig G gsrc gty K P src trg) Γ₀ β t A)
    (ρ : Isotope.Semantics.BoundEnv (CVal α (GSig G gsrc gty K P src trg)) β) :
    CObs α (GSig G gsrc gty K P src trg) (CVal α (GSig G gsrc gty K P src trg) A) :=
  PreProd.ocrun d ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen
