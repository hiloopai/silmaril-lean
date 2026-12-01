module

public import Silmaril.SSA.Isotope.LambdaSSA.Typing.Common.Defs

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.CommonTyping

open Silmaril Silmaril.Isotope.LambdaSSA

universe u v
variable {κ : Type u} {Φ : Type v} [HasTy Φ (Ty κ)]

theorem commonType_self (A : Ty κ) : commonType A A = A := by
  induction A <;> simp_all [commonType]

theorem commonContext_self (Γ : List (Ty κ)) : commonContext Γ Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp [commonContext, commonType_self]

theorem common_lookup {Γ Δ : List (Ty κ)} {i : Nat} {A B : Ty κ}
    (h : At Γ i A) (k : At Δ i B) : At (commonContext Γ Δ) i (commonType A B) := by
  change (List.zipWith commonType Γ Δ)[i]? = some (commonType A B)
  rw [List.getElem?_zipWith, h, k]

theorem commonContext_labels {n : Nat} (R S : Fin n → Ty κ) (L K : LCtx (Ty κ)) :
    commonContext (List.ofFn R ++ L) (List.ofFn S ++ K) =
      List.ofFn (fun i => commonType (R i) (S i)) ++ commonContext L K := by
  unfold commonContext
  rw [List.zipWith_append (by simp)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_zipWith]

theorem term {Γ Δ : VCtx (Ty κ)} {a : Tm Φ} {A B : Ty κ}
    (left : Tm.HasType Γ a A) (right : Tm.HasType Δ a B) :
    Tm.HasType (commonContext Γ Δ) a (commonType A B) := by
  induction left generalizing Δ B with
  | var h =>
      cases right with
      | var k => exact .var (common_lookup h k)
  | op h ih =>
      cases right with
      | op k =>
          rw [commonType_self]
          exact .op (by simpa only [commonType_self] using ih k)
  | let₁ _ _ ia ib =>
      cases right with
      | let₁ ha hb => exact .let₁ (ia ha) (ib hb)
  | pair _ _ ia ib =>
      cases right with
      | pair ha hb => exact .pair (ia ha) (ib hb)
  | unit =>
      cases right
      exact .unit
  | let₂ _ _ ia ib =>
      cases right with
      | let₂ ha hb => exact .let₂ (ia ha) (ib hb)
  | inl _ ih =>
      cases right with
      | inl ha => exact .inl (ih ha)
  | inr _ ih =>
      cases right with
      | inr ha => exact .inr (ih ha)
  | case _ _ _ ie il ir =>
      cases right with
      | case he hl hr => exact .case (ie he) (il hl) (ir hr)
  | abort _ ih =>
      cases right with
      | abort ha => exact .abort (ih ha)

theorem region {Γ Δ : VCtx (Ty κ)} {L K : LCtx (Ty κ)} {r : Region Φ}
    (left : Region.HasType Γ r L) (right : Region.HasType Δ r K) :
    Region.HasType (commonContext Γ Δ) r (commonContext L K) := by
  induction left generalizing Δ K with
  | br h ha =>
      cases right with
      | br k hb => exact .br (common_lookup h k) (term ha hb)
  | case ha _ _ il ir =>
      cases right with
      | case hb hl hr => exact .case (term ha hb) (il hl) (ir hr)
  | let₁ ha _ ih =>
      cases right with
      | let₁ hb hr => exact .let₁ (term ha hb) (ih hr)
  | let₂ ha _ ih =>
      cases right with
      | let₂ hb hr => exact .let₂ (term ha hb) (ih hr)
  | cfg R _ _ ie ib =>
      cases right with
      | cfg S he hb =>
          exact .cfg (fun i => commonType (R i) (S i))
            (by simpa only [commonContext_labels] using ie he)
            (fun i => by simpa only [commonContext_labels, commonContext, List.zipWith_cons_cons] using ib i (hb i))

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.CommonTyping
