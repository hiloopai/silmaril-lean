module

public import Silmaril.SSA.RestrictiveExits.Allocating
public import Silmaril.Proofs.SSA.RestrictiveExits.Transform

/-! Full λ_lab equality on the threaded precondition calculation. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Uniform.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg
open ConcurrentSyntax (BasicEq)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {E : CEffAlg T} {Ax : CAx T} {b : Bool}

open RestrictiveExits.Proofs (mono unroll greatest_intro sum_le wp_ssubst)

theorem basic {u v : LTm S Γ l p} (a : LAx u v) : BasicEq u v := by
  cases a <;> rule_by_tag SSA.ConcurrentSyntax.LabOn <;> decide

theorem pure_entry {u : LTm S Γ l p} (h : u.Pure) (γ : I.env Γ) (x : I.lab (shape p)) :
    ∃ e, ∀ Q, wp Sg B (u.emb T) γ Q x = Q e := by
  induction h with
  | stoup => exact ⟨x, fun _ => rfl⟩
  | fst _ ih => exact ih γ (.inl x)
  | snd _ ih => exact ih γ (.inr x)
  | top => exact x.elim
  | pair _ _ ih ik =>
    cases x with
    | inl a => exact ih γ a
    | inr a => exact ik γ a
  | lam _ ih => exact ih (γ, x) ()
  | app v _ ih => exact ih γ (I.val v γ)
  | let_ v _ ih => exact ih (γ, I.val v γ) x
  | letpair v _ ih => exact ih ((γ, (I.val v γ).1), (I.val v γ).2) x
  | case v _ _ ih ik =>
    simp only [LTm.emb, wp]
    cases I.val v γ with
    | inl a => exact ih (γ, a) x
    | inr a => exact ik (γ, a) x
  | abort v => exact (I.val v γ).elim
  | slet _ _ ih ik =>
    obtain ⟨y, hy⟩ := ik γ x
    obtain ⟨e, he⟩ := ih γ y
    exact ⟨e, fun Q => (hy _).trans (he Q)⟩

-- A direct image pushes a postfixed point across the pure simulation.
private theorem fusion {X Y Z : Type} (f : (X → Set Z) → (X → Set Z))
    (g : (Y → Set Z) → (Y → Set Z)) (H : (Y → Set Z) → (X → Set Z))
    (hf : Monotone f) (hg : Monotone g)
    (pure : ∀ x, ∃ y, ∀ Q, H Q x = Q y)
    (comm : ∀ Q, f (H Q) = H (g Q)) : greatest f = H (greatest g) := by
  choose h e using pure
  let M : (Y → Set Z) := fun y => {z | ∃ x, h x = y ∧ z ∈ greatest f x}
  have into : greatest f ≤ H M := fun x z hz => by rw [e]; exact ⟨x, rfl, hz⟩
  have back : M ≤ g M := by
    rintro y z ⟨x, rfl, hz⟩
    rw [← e x (g M), ← comm]
    exact hf into x ((unroll hf).le x hz)
  apply le_antisymm
  · intro x z hz
    rw [e]
    exact greatest_intro back _ ⟨x, rfl, hz⟩
  · apply greatest_intro
    rw [comm, ← unroll hg]

theorem wp_equal {u v : LTm S Γ l p} (eq : LEqv u v) (γ : I.env Γ)
    (Q : Family T (I.lab l)) : wp Sg B (u.emb T) γ Q = wp Sg B (v.emb T) γ Q := by
  induction eq with
  | @fix_unif Γ l k m n s h t t' hp _ ih =>
    simp only [LTm.emb_ssubst, wp_ssubst, LTm.emb, wp]
    refine fusion _ _ _ (fun _ _ a => mono (t.emb T) γ (sum_le le_rfl a))
      (fun _ _ a => mono (t'.emb T) γ (sum_le le_rfl a)) (pure_entry hp γ) ?_
    intro R
    have a := ih γ (Sum.elim (wp Sg B (s.emb T) γ Q) R)
    simpa only [LTm.emb_ssubst, wp_ssubst, LTm.emb, wp, Sum.elim_inl, Sum.elim_inr] using a
  | refl => rfl
  | symm _ ih => exact (ih γ Q).symm
  | trans _ _ ih ik => exact (ih γ Q).trans (ik γ Q)
  | fst_congr _ ih | snd_congr _ ih | lam_congr _ ih =>
    simp only [LTm.emb, wp, ih]
  | pair_congr _ _ ih ik | fix_congr _ _ ih ik | slet_congr _ _ ih ik =>
    simp only [LTm.emb, wp, ih, ik]
  | app_congr _ hv ih | let_congr hv _ ih | letpair_congr hv _ ih | op_congr _ hv _ ih =>
    simp only [LTm.emb, wp, ih, hv.val_eq I γ]
  | case_congr hv _ _ ih ik => simp only [LTm.emb, wp, ih, ik, hv.val_eq I γ]
  | @abort_congr _ _ v => exact (I.val v γ).elim
  | _ => refine RestrictiveExits.wp_equal (basic ?_) γ Q; rule_by_tag SSA.LAx

theorem transfer {L : LTyR T.parts Γ l} {M : Refinement T Γ p} {u v : LTm S Γ l p}
    (a : LEqv u v) (h : Admits Sg B L (u.emb T) M) : Admits Sg B L (v.emb T) M :=
  fun γ => by rw [← wp_equal a]; exact h γ

end Silmaril.SSA.RestrictiveExits.Uniform.Arguments
