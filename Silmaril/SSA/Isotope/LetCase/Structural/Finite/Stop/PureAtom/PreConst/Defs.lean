module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Defs

/-! # Typed pure constants beside a preorder on effectful primitives

The constant-only specialization of `PreGen`. `CSig C cty K P src trg` has:
- **typed pure constants** `const c : unit → cty c`, one atom sort `cty c` for
  each `c : C`. They are the only primitives passing the purity test `false`;
- **effectful primitives** `prim k p : src k → trg k`, one fibre `P k` for each
  key `k`. Each fibre carries a `Preorder`, as in `Ordered.Preorder.PSig`.

It is `PreGen.GSig` with every pure generator taking a unit argument, and
`constTheory`, `ocodeModel` and `ocrun` are the corresponding `PreGen`
definitions:
- `constTheory` has the axioms `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`.
  No equation mentions a constant;
- in `ocodeModel` a constant answers at once, deterministically, with its own
  code `Code.app (const c) Code.unit`. Two different constants have different
  codes, and no constant code is an input code;
- an effectful primitive answers with the own-labelled pending tags and
  exchanges of every primitive below it at the same operand, as in
  `Ordered.Preorder.preModel`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open PreGen (GSig)

/-- Typed pure constants `const c : unit → cty c` and effectful primitives
`prim k p : src k → trg k`. -/
abbrev CSig (C : Type) {α : Type} (cty : C → α) (K : Type) (P : K → Type) (src trg : K → Ty α) :
    Type :=
  GSig C (fun _ => (Ty.unit : Ty α)) cty K P src trg

variable {C : Type} {α : Type} {cty : C → α} {K : Type} {P : K → Type} {src trg : K → Ty α}

/-- The constant `c : unit → cty c`. -/
@[match_pattern] abbrev CSig.const (c : C) : CSig C cty K P src trg := GSig.gen c

/-- The effectful primitive `p : src k → trg k`. -/
@[match_pattern] abbrev CSig.prim (k : K) (p : P k) : CSig C cty K P src trg := GSig.prim k p

variable [∀ k, Preorder (P k)]

/-- The primitive axioms `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`. -/
abbrev constTheory : TypedRelation Empty (CSig C cty K P src trg) (Ty α) :=
  PreGen.genTheory

/-- Constants answer with their own code; a primitive answers with the
own-labelled pending traces of every primitive below it. -/
abbrev ocodeModel : Isotope.Semantics.InstructionModel (CVal α (CSig C cty K P src trg))
    (CSig C cty K P src trg) (CObs α (CSig C cty K P src trg)) :=
  PreGen.ocodeModel

/-- Run an exact derivation in the ordered code model. -/
abbrev ocrun {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty (CSig C cty K P src trg) n}
    {A : Ty α} (d : Derivation (CSig C cty K P src trg) Γ₀ β t A)
    (ρ : Isotope.Semantics.BoundEnv (CVal α (CSig C cty K P src trg)) β) :
    CObs α (CSig C cty K P src trg) (CVal α (CSig C cty K P src trg) A) :=
  PreGen.ocrun d ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst
