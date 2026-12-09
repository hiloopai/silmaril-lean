module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Reflect

/-! # Proofs: two typed constants feeding a two-level primitive -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConstExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreConst (CSig ocodeModel ocrun constTheory)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => Ordered.caseTheory (constTheory (C := Lit) (cty := fun _ => ())
  (K := Unit) (P := fun _ => Lv) (src := fun _ => Ty.base ()) (trg := fun _ => Ty.unit))

/-- The empty environment. -/
abbrev ρ₀ : BoundEnv (CVal Unit Sig) (.nil : BoundCtx (Ty Unit) 0) := fun i => i.elim0

/-- The code of the constant `c`. -/
abbrev code (c : Lit) : Code Sig := Code.app (.const c) Code.unit

theorem lit_run_proof (c : Lit) : ocrun (dLit c) ρ₀ = pure (code c) :=
  PreConst.ocrun_free (Free.app (pe := false) (Δ := .nil) (.const c : Sig) rfl (prodTy_base ()) ()
    (.here ()) .unit) ρ₀

theorem call_run (l : Lv) (c : Lit) :
    ocrun (dCall l c) ρ₀ = Isotope.Semantics.InstructionModel.eval ocodeModel (.prim () l : Sig)
      (code c) := by
  change (ocrun (dLit c) ρ₀ >>= Isotope.Semantics.InstructionModel.eval
    (ocodeModel (C := Lit) (cty := fun _ => ()) (K := Unit) (P := fun _ => Lv)
      (src := fun _ => Ty.base ()) (trg := fun _ => Ty.unit)) (.prim () l : Sig)) = _
  rw [lit_run_proof, pure_bind]

theorem tag_mem (l : Lv) (c : Lit) :
    (Except.error ⟨(.prim () l : Sig), code c⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (ocrun (dCall l c) ρ₀) := by
  rw [call_run]
  exact mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩

/-- A request in `call l c` left pending in `call l' c'` forces `l ≤ l'` and `c = c'`. -/
theorem call_tag {l l' : Lv} {c c' : Lit}
    (h : Refinement false Γ₀ Q .nil (call l c) (call l' c') Ty.unit) :
    Lv.leb l l' = true ∧ c = c' := by
  have sub := PreConst.ocrun_le_of_refinement (dCall l c) (dCall l' c') h ρ₀
  have hm := sub (tag_mem l c)
  rw [call_run] at hm
  obtain ⟨_, p, hp, hcall⟩ := oeval_error hm
  obtain ⟨hf, hx⟩ := CCall.mk.inj hcall
  obtain ⟨-, hlp⟩ := PreProd.PrSig.prim.inj hf
  obtain rfl := eq_of_heq hlp
  obtain ⟨hc, -⟩ := Code.app.inj (eq_of_heq hx)
  exact ⟨hp, PreProd.PrSig.gen.inj hc⟩

theorem lit_distinct_proof : ¬ Refinement false Γ₀ Q .nil (lit .zero) (lit .one) (Ty.base ()) := by
  intro h
  have sub := PreConst.ocrun_le_of_refinement (dLit .zero) (dLit .one) h ρ₀
  rw [lit_run_proof, lit_run_proof] at sub
  have hm := sub (mem_pure.mpr ⟨rfl, rfl⟩)
  obtain ⟨hc, -⟩ := Code.app.inj (Except.ok.inj (mem_pure.mp hm).1)
  cases PreProd.PrSig.gen.inj hc

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConstExample
