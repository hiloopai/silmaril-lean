module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Transform

/-! A program with no fresh symbols needs no extra freshness exclusions. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open ConcurrentSyntax (Within)
open RestrictiveExits.Proofs (sum_le greatest_mono)
variable {Sg : Specs I} {B : S.Ty}

theorem small (t : LTm S Γ l p) (h : Within (fun f => ¬ Sg.fresh f) t)
    (γ : I.env Γ) (Q : Family W (I.lab l)) :
    wp Sg B (embed I t) γ Q ≤ wp Sg .unit (embed I t) γ Q := by
  induction t with
  | stoup | top => exact le_rfl
  | fst _ ih => exact fun x => ih h γ Q (.inl x)
  | snd _ ih => exact fun x => ih h γ Q (.inr x)
  | pair _ _ ih ik => exact sum_le (ih h.1 γ Q) (ik h.2 γ Q)
  | lam _ ih => exact fun x => ih h (γ, x) Q ()
  | app _ v ih => exact fun _ => ih h γ Q (I.val v γ)
  | let_ _ _ ih | letpair _ _ ih => exact ih h _ Q
  | case v _ _ ih ik =>
    simp only [embed, wp]
    cases I.val v γ
    · exact ih h.1 _ Q
    · exact ik h.2 _ Q
  | abort v => exact (I.val v γ).elim
  | op f v r ih =>
    rintro _ _ ⟨a, _, q, d, pre, post, j⟩
    refine ⟨a, (), q, d, pre, ?_, j⟩
    intro x _ u hu w hw
    exact ih h.2 (γ, x) Q () (post x (fun bad => (h.1 bad).elim) u hu w hw)
  | slet t r ih ik =>
    exact (ik h.2 γ _).trans (mono (embed I r) γ (ih h.1 γ Q))
  | fix s t ih ik =>
    exact greatest_mono fun _ => (ik h.2 γ _).trans (mono (embed I t) γ (sum_le (ih h.1 γ Q) le_rfl))

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
