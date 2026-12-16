module

public import Silmaril.SSA.TermModelImage.Defs
import Silmaril.SSA.LexEquations.Finite.Thms
import Silmaril.SSA.NativeEquations.Words.Thms
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Counting pure maps and distinguishing effects in the term model

New Silmaril proofs for Neel Krishnaswami’s *ssa-v2*, `notes/proofs.md` §9.5.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.TermModelImage.Proofs

open CategoryTheory MonoidalCategory LexEquations NativeEquations
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

variable {S : Sig}

private abbrev NF (S : Sig) (T : S.Ty) := {v : Tm S .pure [] T // Normal v}

private theorem nf_finite (T : S.Ty) : Finite (NF S T) := by
  induction T with
  | base b =>
    let _ : IsEmpty (NF S (.base b : S.Ty)) := ⟨fun ⟨_, h⟩ => by cases h⟩
    infer_instance
  | zero =>
    let _ : IsEmpty (NF S .zero) := ⟨fun ⟨_, h⟩ => by cases h⟩
    infer_instance
  | unit =>
    apply Finite.of_surjective (fun (_ : Unit) => (⟨.unit, .unit⟩ : NF S .unit))
    rintro ⟨v, h⟩
    cases h
    exact ⟨(), rfl⟩
  | prod a b ih ih' =>
    let _ := ih
    let _ := ih'
    apply Finite.of_surjective (fun (p : NF S a × NF S b) =>
      (⟨.pair p.1.val p.2.val, .pair p.1.property p.2.property⟩ : NF S (.prod a b)))
    rintro ⟨_, h⟩
    cases h with
    | pair u v => exact ⟨(⟨_, u⟩, ⟨_, v⟩), rfl⟩
  | sum a b ih ih' =>
    let _ := ih
    let _ := ih'
    apply Finite.of_surjective (Sum.elim
      (fun (x : NF S a) => (⟨.inl x.val, .inl x.property⟩ : NF S (.sum a b)))
      (fun (x : NF S b) => (⟨.inr x.val, .inr x.property⟩ : NF S (.sum a b))))
    rintro ⟨_, h⟩
    cases h with
    | inl u => exact ⟨.inl ⟨_, u⟩, rfl⟩
    | inr v => exact ⟨.inr ⟨_, v⟩, rfl⟩

/-- A map from unit is determined by a closed constructor value. -/
theorem finite_unit_hom [IsEmpty S.POp] (A : Syn S) : Finite (𝟙_ (Syn S) ⟶ A) := by
  let _ := nf_finite A
  apply Finite.of_surjective (fun n : NF S A => (Syn.mk n.val.wk : 𝟙_ (Syn S) ⟶ A))
  intro p
  induction p using Quotient.inductionOn with
  | h p =>
    obtain ⟨n, hn, eq⟩ := normal_closed (p.subst₁ .unit)
    refine ⟨⟨n, hn⟩, (Syn.mk_eq_mk.mpr ?_).symm⟩
    change Eqv p.up n.wk.up
    rw [Tm.up_wk]
    have expand := (ExprEq.expand_unit (Fragment.value.fits_up p)).sound
    rw [← Tm.up_subst₁] at expand
    exact expand.trans eq.sound.wk

theorem ticks_injective : Function.Injective ticks := by
  intro i j e
  have h := (Syn.kmk_eq_kmk.mp e).subst₁ .unit
  simp only [Tm.subst₁_wk] at h
  let x : SSA.Var ([.unit] : Ctx tickSig) .unit := .z
  have eq := ((Words.inherited_iff x).mp ((send_iff x).mpr h)).1
  simpa [Words.visible, List.filter_replicate, Sum.isRight] using congrArg List.length eq

theorem tick_no_encoding (A : Syn tickSig)
    (encode : (Syn.K tickSig).Hom (𝟙_ (Syn tickSig)) (𝟙_ (Syn tickSig)) → (𝟙_ (Syn tickSig) ⟶ A)) :
    ¬ Function.Injective encode := by
  intro h
  let _ := finite_unit_hom A
  let _ := Finite.of_injective (fun n => encode (ticks n)) (h.comp ticks_injective)
  exact not_finite Nat

theorem tick_unrepresented :
    ¬ (computations (Syn.K tickSig).toIndexedFreyd (𝟙_ (Syn tickSig))).IsRepresentable := by
  intro h
  let F := computations (Syn.K tickSig).toIndexedFreyd (𝟙_ (Syn tickSig))
  let _ : F.IsRepresentable := h
  let encode := (F.representableBy.homEquiv (X := 𝟙_ (Syn tickSig))).symm
  exact tick_no_encoding F.reprX encode encode.injective

end SSA.TermModelImage.Proofs
