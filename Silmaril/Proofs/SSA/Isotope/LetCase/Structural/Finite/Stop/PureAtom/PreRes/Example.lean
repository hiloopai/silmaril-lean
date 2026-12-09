module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Valid

/-! # Proofs: a pure generator returning a sum with an atom payload

In the value-table model `tt`, `use l p` runs `l` on the payload of `tt h p` if it
is tagged `inl`, and returns `()` if it is tagged `inr`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreResExample

open LocallyNameless (Refinement HasType)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig)
open PreEnum (ETy)
open PreEnum.ETy
open PreRes (RSig ResTables resTheory resModel rrun REff)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending mem_pure)
open PreResProofs (tag_eval_disc rrun_lit toIdx_val)
open PreEnumExample (Three c₀ c₁ c₂ T3)
open PreGenExample (Lv N)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => Ordered.caseTheory (resTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => Ty.unit) (J := One) (din := fun _ => Three) (dout := fun _ => R))
local notation "Ref" => Refinement REff.pure Γ₀ Q (BoundCtx.nil : BoundCtx (Ty Unit) 0)
local notation "M" => PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit ⊕ One.Idx) (P := PreRes.RP One (fun _ => Lv))
  (src := PreRes.rsrc (fun _ => Three) (fun _ => N)) (trg := PreRes.rtrg (fun _ => R) (fun _ => Ty.unit))

/-- The empty environment. -/
abbrev ρ₀ : BoundEnv (CVal Unit Sig) (BoundCtx.nil : BoundCtx (Ty Unit) 0) := fun i => i.elim0

/-- The run of `use l p`, by the tag of the table entry. -/
theorem rrun_use (tt : ResTables Unit Sig One (fun _ => Three) (fun _ => R)) (l : Lv)
    (p : Three.Idx) :
    rrun tt (dUse l p) ρ₀ = Sum.elim
      (fun a => Isotope.Semantics.InstructionModel.eval M (RSig.eprim () l : Sig) a)
      (fun _ => pure PUnit.unit) (tt jh p) := by
  have hl : rrun tt (litDerivation (Φ := Sig) (Δ := (BoundCtx.nil : BoundCtx (Ty Unit) 0)) p) ρ₀ =
      pure (val p) := rrun_lit tt ρ₀ p
  unfold rrun at hl ⊢
  simp only [LocallyNameless.Derivation.denote]
  rw [hl, pure_bind, tag_eval_disc, toIdx_val, pure_bind]
  rcases tt jh p with a | b
  · change (pure a >>= Isotope.Semantics.InstructionModel.eval (resModel tt)
      (RSig.eprim () l : Sig)) = _
    rw [pure_bind]
    rfl
  · rfl

/-- Decode a number back to a value of `Three`. -/
def unidx : Nat → Three.Idx
  | 0 => c₀
  | 1 => c₁
  | _ => c₂

theorem unidx_idx : ∀ p : Three.Idx, unidx (idx p) = p
  | .inl .here => rfl
  | .inr (.inl .here) => rfl
  | .inr (.inr .here) => rfl

theorem idx_inj {p q : Three.Idx} (h : idx p = idx q) : p = q := by
  rw [← unidx_idx p, h, unidx_idx q]

/-- In the payload table, the request of `l` carries the payload code of `p`. -/
theorem pay_tag (l : Lv) (p : Three.Idx) :
    (Except.error ⟨(RSig.eprim () l : Sig), (Code.input (idx p) : Code Sig)⟩,
      (1 : FreeMonoid (CEvent Unit Sig))) ∈ Tagged.outcomes (rrun ttPay (dUse l p) ρ₀) := by
  rw [rrun_use]
  exact mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩

/-- **Payload readback**: `use l p ⊑ use l' p'` forces `l ≤ l'` and `p = p'`. -/
theorem use_le_proof {l l' : Lv} {p p' : Three.Idx} (h : Ref (use l p) (use l' p') Ty.unit) :
    Lv.leb l l' = true ∧ p = p' := by
  have hm := PreRes.rrun_le_of_refinement ttPay (dUse l p) (dUse l' p') h ρ₀ (pay_tag l p)
  rw [rrun_use] at hm
  obtain ⟨_, q, hq, hcall⟩ := oeval_error hm
  obtain ⟨hf, hx⟩ := CCall.mk.inj hcall
  obtain ⟨-, hlq⟩ := PrSig.prim.inj hf
  obtain rfl := eq_of_heq hlq
  exact ⟨hq, idx_inj (Code.input.inj (eq_of_heq hx))⟩

/-- **A payload change is observable**: with both inputs tagged `inl`, the
payloads of `c₀` and `c₁` differ, so `use lo c₀ ⋢ use hi c₁` although `lo ≤ hi`. -/
theorem payload_change_proof : ¬ Ref (use .lo c₀) (use .hi c₁) Ty.unit := by
  intro h
  have := (use_le_proof h).2
  cases this

/-- **A tag change is observable**: in the tag table, `h(c₁)` is tagged `inr`, so
`use hi c₁` returns `()` at once, which `use lo c₀` never does. -/
theorem tag_change_proof : ¬ Ref (use .hi c₁) (use .lo c₀) Ty.unit := by
  intro h
  have hm := PreRes.rrun_le_of_refinement ttTag (dUse .hi c₁) (dUse .lo c₀) h ρ₀
    (by rw [rrun_use]; exact mem_pure.mpr ⟨rfl, rfl⟩)
  rw [rrun_use] at hm
  obtain ⟨p, _, hp⟩ := mem_oeval.mp hm
  rcases mem_pending.mp hp with ⟨hc, _⟩ | ⟨_, _, h1⟩
  · cases hc
  · have := congrArg FreeMonoid.toList h1
    simp at this

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreResExample
