module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Reflect

/-! # Proofs: a pure pair result and a pure unit result

At `x ↦ input 0`, `split(x)` is the pair of leaf codes
`(Code.app split (inl (input 0)), Code.app split (inr (input 0)))`. The path
tags `inl`/`inr` keep the two projections apart, so `l(a, b)` and `l(b, a)` have
different operand codes.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy ocodeModel ocrun prodTheory)
open PreProdProofs (mem_oeval oeval_error request_tag)
open MixedProofs (mem_pending mem_pure)
open PreGenExample (Lv N Δx)

set_option backward.isDefEq.respectTransparency false

local notation "M" => ocodeModel (G := PG) (gsrc := PG.src) (gtrg := PG.trg) (K := Unit)
  (P := fun _ => Lv) (src := fun _ => Ty.product N N) (trg := fun _ => Ty.unit)
local notation "Q" => Ordered.caseTheory (prodTheory (G := PG) (gsrc := PG.src) (gtrg := PG.trg)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => Ty.product N N) (trg := fun _ => Ty.unit))

/-- The input code `x ↦ input 0`. -/
abbrev ρ₁ : BoundEnv (CVal Unit Sig) Δx :=
  Isotope.Semantics.BoundEnv.snoc
    (fun i => i.elim0 : BoundEnv (CVal Unit Sig) (BoundCtx.nil : BoundCtx (Ty Unit) 0))
    (show CVal Unit Sig N from (Code.input 0 : Code Sig))

/-- The leaf codes of `split(x)`. -/
abbrev fstCode : Code Sig := Code.app (PrSig.gen .split : Sig) (.inl (.input 0))
abbrev sndCode : Code Sig := Code.app (PrSig.gen .split : Sig) (.inr (.input 0))

/-- The operand value. -/
def argVal : Ord → CVal Unit Sig (.product N N)
  | .keep => (fstCode, sndCode)
  | .swap => (sndCode, fstCode)

theorem split_run :
    ocrun (.op (f := (PrSig.gen .split : Sig)) vX.derivation) ρ₁ = pure (fstCode, sndCode) := by
  change (ocrun vX.derivation ρ₁ >>= Isotope.Semantics.InstructionModel.eval M
    (PrSig.gen .split : Sig)) = _
  rw [PreProd.ocrun_free, pure_bind]
  rfl

theorem prog_run (l : Lv) (o : Ord) :
    ocrun (dProg l o) ρ₁ = Isotope.Semantics.InstructionModel.eval M (.prim () l : Sig) (argVal o) := by
  change (ocrun (.op (f := (PrSig.gen .split : Sig)) vX.derivation) ρ₁ >>= fun ab =>
    ocrun (.op (f := (PrSig.prim () l : Sig)) (vArg o).derivation) ((ρ₁.snoc ab.1).snoc ab.2)) = _
  rw [split_run, pure_bind]
  change (ocrun (vArg o).derivation _ >>= Isotope.Semantics.InstructionModel.eval M
    (PrSig.prim () l : Sig)) = _
  rw [PreProd.ocrun_free, pure_bind]
  cases o <;> rfl

theorem argVal_inj {o o' : Ord} (h : argVal o = argVal o') : o = o' := by
  cases o <;> cases o' <;> try rfl
  all_goals
    exfalso
    unfold argVal at h
    obtain ⟨-, e⟩ := Code.app.inj (Prod.mk.inj h).1
    cases e

theorem prog_tag (l : Lv) (o : Ord) :
    (Except.error ⟨(.prim () l : Sig), argVal o⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (ocrun (dProg l o) ρ₁) := by
  rw [prog_run]
  exact mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩

/-- A request of `prog l o` left pending in `prog l' o'` forces `l ≤ l'` and
`o = o'`. -/
theorem prog_tag_le {l l' : Lv} {o o' : Ord}
    (h : Tagged.outcomes (ocrun (dProg l o) ρ₁) ⊆ Tagged.outcomes (ocrun (dProg l' o') ρ₁)) :
    Lv.leb l l' = true ∧ o = o' := by
  have hm := h (prog_tag l o)
  rw [prog_run] at hm
  obtain ⟨_, p, hp, hcall⟩ := oeval_error hm
  obtain ⟨hf, hx⟩ := CCall.mk.inj hcall
  obtain ⟨-, hlp⟩ := PrSig.prim.inj hf
  obtain rfl := eq_of_heq hlp
  exact ⟨hp, argVal_inj (eq_of_heq hx)⟩

theorem prog_tag_of_refinement {l l' : Lv} {o o' : Ord}
    (h : Refinement false Γ₀ Q Δx (prog l o) (prog l' o') Ty.unit) :
    Lv.leb l l' = true ∧ o = o' :=
  prog_tag_le (PreProd.ocrun_le_of_refinement (dProg l o) (dProg l' o') h ρ₁)

/-- `note(prog l o)` keeps the pending request of `prog l o`. -/
theorem noted_tag (l : Lv) (o : Ord) :
    (Except.error ⟨(.prim () l : Sig), argVal o⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (ocrun (dNoted l o) ρ₁) := by
  change _ ∈ Tagged.outcomes (ocrun (dProg l o) ρ₁ >>= Isotope.Semantics.InstructionModel.eval M
    (PrSig.gen .note : Sig))
  rw [Tagged.mem_bind]
  exact .inl ⟨_, rfl, prog_tag l o⟩

theorem noted_tag_of_refinement {l l' : Lv} {o o' : Ord}
    (h : Refinement false Γ₀ Q Δx (noted l o) (noted l' o') Ty.unit) :
    Lv.leb l l' = true ∧ o = o' := by
  have hm := PreProd.ocrun_le_of_refinement (dNoted l o) (dNoted l' o') h ρ₁ (noted_tag l o)
  change _ ∈ Tagged.outcomes (ocrun (dProg l' o') ρ₁ >>= Isotope.Semantics.InstructionModel.eval M
    (PrSig.gen .note : Sig))
    at hm
  rw [Tagged.mem_bind] at hm
  rcases hm with ⟨c, hc, hm⟩ | ⟨y, u, v, hy, hv, huv⟩
  · obtain rfl := (Except.error.inj hc).symm
    rw [prog_run] at hm
    obtain ⟨_, p, hp, hcall⟩ := oeval_error hm
    obtain ⟨hf, hx⟩ := CCall.mk.inj hcall
    obtain ⟨-, hlp⟩ := PrSig.prim.inj hf
    obtain rfl := eq_of_heq hlp
    exact ⟨hp, argVal_inj (eq_of_heq hx)⟩
  · -- `note` answers purely, so an error outcome cannot come from its call.
    cases (mem_pure.mp hv).1

/-- The effect of the argument of `note` is not discarded: `note(prog l o)` is
not below `()`. -/
theorem noted_not_unit (l : Lv) (o : Ord) :
    ¬ Refinement false Γ₀ Q Δx (noted l o) .unit Ty.unit := by
  intro h
  have hm := PreProd.ocrun_le_of_refinement (dNoted l o) (.unit) h ρ₁ (noted_tag l o)
  cases (mem_pure.mp hm).1

/-- Nor is `()` below `note(prog l o)`: every run of the left completes at the
empty log, while the right first leaves its request pending. -/
theorem unit_not_noted (l : Lv) (o : Ord) :
    ¬ Refinement false Γ₀ Q Δx .unit (noted l o) Ty.unit := by
  intro h
  have hm := PreProd.ocrun_le_of_refinement (.unit) (dNoted l o) h ρ₁
    (mem_pure.mpr ⟨rfl, rfl⟩)
  change _ ∈ Tagged.outcomes (ocrun (dProg l o) ρ₁ >>= Isotope.Semantics.InstructionModel.eval M
    (PrSig.gen .note : Sig))
    at hm
  rw [Tagged.mem_bind, prog_run] at hm
  rcases hm with ⟨c, hc, _⟩ | ⟨y, u, v, hy, _, huv⟩
  · cases hc
  · obtain ⟨p, _, hp⟩ := mem_oeval.mp hy
    rcases mem_pending.mp hp with ⟨hc, _⟩ | ⟨_, _, rfl⟩
    · cases hc
    · have := congrArg FreeMonoid.toList huv
      simp at this

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdExample
