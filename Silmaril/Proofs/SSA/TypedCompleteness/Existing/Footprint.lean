module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Actions

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
variable {p : sig.CTy}

private def Bound (N : Type) [DecidableEq N] [Infinite N] :
    {p : sig.CTy} → LTm sig Γ l p → Prop
  | .reg, r => ∀ γ, Covered (visits r) ((realize (model N) r).den γ)
  | .lab _, t => ∀ γ x, Covered (visits t) ((realize (model N) t).den γ x)

private theorem bound (t : LTm sig Γ l p) (h : existing t) : Bound N t := by
  induction t with
  | stoup => exact fun _ x => covered_ret x
  | fst _ ih => exact fun γ x => ih h γ (.inl x)
  | snd _ ih => exact fun γ x => ih h γ (.inr x)
  | pair _ _ ih jh =>
    intro γ x
    cases x with
    | inl x => exact covered_mono (ih h.1 γ x) (Nat.le_max_left _ _)
    | inr x => exact covered_mono (jh h.2 γ x) (Nat.le_max_right _ _)
  | top => exact fun _ x => x.elim
  | lam _ ih => exact fun γ x => ih h (γ, x)
  | fix => exact h.1.elim
  | app _ v ih => exact fun γ => ih h γ ((model N).val v γ)
  | let_ v _ ih => exact fun γ => ih h (γ, (model N).val v γ)
  | letpair v _ ih => exact fun γ => ih h ((γ, ((model N).val v γ).1), ((model N).val v γ).2)
  | abort v => exact fun γ => ((model N).val v γ).elim
  | case v _ _ ih jh =>
    intro γ
    simp only [realize, RTm.den]
    cases (model N).val v γ with
    | inl x => exact covered_mono (ih h.1 (γ, x)) (Nat.le_max_left _ _)
    | inr x => exact covered_mono (jh h.2 (γ, x)) (Nat.le_max_right _ _)
  | op f v r ih =>
    exact fun γ => covered_bind (covered_act h.1)
      (funSupports_cont (realize (model N) r) γ id (fun _ _ => rfl)) (fun a => ih h.2 (γ, a))
  | @slet Γ l k p t u ih jh =>
    cases p with
    | reg => exact fun γ => covered_bind (jh h.2 γ) ((realize (model N) t).funSupports_den γ) (ih h.1 γ)
    | lab => exact fun γ x => covered_bind (jh h.2 γ x) ((realize (model N) t).funSupports_den γ) (ih h.1 γ)

theorem footprint {r : Reg sig Γ l} (hr : existing r) (γ : (model N).env Γ)
    (w : Heap N) (hs : ¬ (model N).M.Faults ((realize (model N) r).den γ) w) :
    ∃ D a u, D.card ≤ visits r ∧ Replays ((realize (model N) r).den γ) w D a u :=
  bound r hr γ w hs

end SSA.TypedCompleteness.Existing.Proofs
