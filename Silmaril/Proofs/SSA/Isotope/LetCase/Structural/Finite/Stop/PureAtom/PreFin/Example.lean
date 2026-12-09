module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Valid

/-! # Proofs: pure generators with a product input

In the value-table model `tt`, `use l p` runs `l` on the payload of `tt h p` if it
is tagged `inl`, and returns `()` if it is tagged `inr`. The call `g((l(x), b))`
runs `l(x)` once and then answers `tt g ((), b)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFinExample

open LocallyNameless (Refinement HasType)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig)
open PreEnum (ETy)
open PreFin (FTy FinSig FinTables finTheory finModel finrun FinEff)
open PreFin.FTy (lit litDerivation val)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending mem_pure)
open PreFinProofs (tag_eval_disc finrun_lit toIdx_val)
open PreGenExample (Lv N)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => Ordered.caseTheory (finTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => Ty.unit) (J := Two) (din := din) (dout := fun _ => R))
local notation "Ref" => Refinement FinEff.pure Γ₀ Q (BoundCtx.nil : BoundCtx (Ty Unit) 0)
local notation "M" => PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit ⊕ Two.Idx) (P := PreFin.FinP Two (fun _ => Lv))
  (src := PreFin.finsrc din (fun _ => N)) (trg := PreFin.fintrg (fun _ => R) (fun _ => Ty.unit))

/-- The empty environment. -/
abbrev ρ₀ : BoundEnv (CVal Unit Sig) (BoundCtx.nil : BoundCtx (Ty Unit) 0) := fun i => i.elim0

/-- The run of `use l p`, by the tag of the table entry. -/
theorem finrun_use (tt : FinTables Unit Sig Two din (fun _ => R)) (l : Lv) (p : Pair2.Idx) :
    finrun tt (dUse l p) ρ₀ = Sum.elim
      (fun a => Isotope.Semantics.InstructionModel.eval M (FinSig.eprim () l : Sig) a)
      (fun _ => pure PUnit.unit) (tt jh p) := by
  have hl : finrun tt (litDerivation (Φ := Sig) (Δ := (BoundCtx.nil : BoundCtx (Ty Unit) 0)) p)
      ρ₀ = pure (val p) := finrun_lit tt ρ₀ p
  unfold finrun at hl ⊢
  simp only [LocallyNameless.Derivation.denote]
  rw [hl, pure_bind, tag_eval_disc, toIdx_val, pure_bind]
  rcases tt jh p with a | b
  · change (pure a >>= Isotope.Semantics.InstructionModel.eval (finModel tt)
      (FinSig.eprim () l : Sig)) = _
    rw [pure_bind]
    rfl
  · rfl

/-- **The effectful argument runs once**: the run of `g((l(x), b))` is the one
call `l(x)`, followed by the table entry at `((), b)`. -/
theorem finrun_callG_proof (tt : FinTables Unit Sig Two din (fun _ => R)) (l : Lv) (b : Bit.Idx)
    (ρ : BoundEnv (CVal Unit Sig) Δx) :
    finrun tt (dCallG l b) ρ =
      (Isotope.Semantics.InstructionModel.eval M (FinSig.eprim () l : Sig) (ρ 0) >>= fun _ =>
        pure (tt jg (.pair .here b))) := by
  have hl : finrun tt (litDerivation (Φ := Sig) (Δ := Δx) b) ρ = pure (val b) :=
    finrun_lit tt ρ b
  unfold finrun at hl ⊢
  simp only [LocallyNameless.Derivation.denote]
  rw [hl, pure_bind, bind_assoc]
  change (Isotope.Semantics.InstructionModel.eval M (FinSig.eprim () l : Sig) (ρ 0) >>= _) = _
  congr 1
  funext u
  rw [pure_bind, pure_bind, tag_eval_disc]
  cases u
  exact congrArg (fun q => pure (tt jg q)) (toIdx_val (D := fun _ => Code Sig)
    (.pair .here b : UBit.Idx))

/-- Lookup of `g((l(x), b))` binds the argument once. -/
theorem finSeq_callG (l : Lv) (b : Bit.Idx) :
    PreFin.finSeq (callG l b) = .let₁ (arg l b) (FTy.look UBit (PreEnum.proj jg PreFin.famTable)) :=
  match b with
  | .inl .here => rfl
  | .inr .here => rfl

/-- Decode a number back to a pair of bits. -/
def unidx : Nat → Pair2.Idx
  | 0 => pr b₀ b₀
  | 1 => pr b₀ b₁
  | 2 => pr b₁ b₀
  | _ => pr b₁ b₁

theorem unidx_idx : ∀ p : Pair2.Idx, unidx (idx p) = p
  | .pair (.inl .here) (.inl .here) => rfl
  | .pair (.inl .here) (.inr .here) => rfl
  | .pair (.inr .here) (.inl .here) => rfl
  | .pair (.inr .here) (.inr .here) => rfl

theorem idx_inj {p q : Pair2.Idx} (h : idx p = idx q) : p = q := by
  rw [← unidx_idx p, h, unidx_idx q]

/-- In the payload table, the request of `l` carries the payload code of `p`. -/
theorem pay_tag (l : Lv) (p : Pair2.Idx) :
    (Except.error ⟨(FinSig.eprim () l : Sig), (Code.input (idx p) : Code Sig)⟩,
      (1 : FreeMonoid (CEvent Unit Sig))) ∈ Tagged.outcomes (finrun ttPay (dUse l p) ρ₀) := by
  rw [finrun_use]
  exact mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩

/-- **Payload readback**: `use l p ⊑ use l' p'` forces `l ≤ l'` and `p = p'`. -/
theorem use_le_proof {l l' : Lv} {p p' : Pair2.Idx} (h : Ref (use l p) (use l' p') Ty.unit) :
    Lv.leb l l' = true ∧ p = p' := by
  have hm := PreFin.finrun_le_of_refinement ttPay (dUse l p) (dUse l' p') h ρ₀ (pay_tag l p)
  rw [finrun_use] at hm
  obtain ⟨_, q, hq, hcall⟩ := oeval_error hm
  obtain ⟨hf, hx⟩ := CCall.mk.inj hcall
  obtain ⟨-, hlq⟩ := PrSig.prim.inj hf
  obtain rfl := eq_of_heq hlq
  exact ⟨hq, idx_inj (Code.input.inj (eq_of_heq hx))⟩

/-- `use l p ⊑ use l' p` when `l ≤ l'`. -/
theorem use_mono_proof {l l' : Lv} (p : Pair2.Idx) (hl : l ≤ l') :
    Ref (use l p) (use l' p) Ty.unit :=
  .case (Refinement.refl (.op (f := hOp) (litDerivation p).toHasType))
    (.primitive (Or.inl ⟨(), l, l', .bv 0, hl, rfl, rfl⟩) (.op .bv) (.op .bv))
    (Refinement.refl .unit)

/-- **A tag change is observable**: in the tag table, `h(b₀, b₁)` is tagged `inr`,
so `use hi (b₀, b₁)` returns `()` at once, which `use lo (b₀, b₀)` never does. -/
theorem tag_change_proof : ¬ Ref (use .hi (pr b₀ b₁)) (use .lo (pr b₀ b₀)) Ty.unit := by
  intro h
  have hm := PreFin.finrun_le_of_refinement ttTag (dUse .hi (pr b₀ b₁)) (dUse .lo (pr b₀ b₀)) h ρ₀
    (by rw [finrun_use]; exact mem_pure.mpr ⟨rfl, rfl⟩)
  rw [finrun_use] at hm
  obtain ⟨p, _, hp⟩ := mem_oeval.mp hm
  rcases mem_pending.mp hp with ⟨hc, _⟩ | ⟨_, _, h1⟩
  · cases hc
  · have := congrArg FreeMonoid.toList h1
    simp at this

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFinExample
