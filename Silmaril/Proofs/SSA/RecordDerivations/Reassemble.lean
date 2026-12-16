module

public import Silmaril.Proofs.SSA.RecordDerivations.Logical
public import Silmaril.Proofs.SSA.RecordDerivations.Exchange
public import Silmaril.Proofs.SSA.RecordDerivations.Renaming

/-! Reconstruct the original record from the pointwise relation, leaf by leaf. -/

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BaseStructure BasePreservation.Escape RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}
    {A Y : sig.Ty} {X : LTyR (model N) (Y :: Γ) l} {B : LTyR (model N) (Y :: Γ) k}

private theorem from_norm (h : norm t = norm u) (a : Typed L t M) : Holds L t u M :=
  ((same_of_norm h).1 a).2.effEqLab rfl (LTyR.set_set ..)

section
variable {r s : RTm (model N) Γ l (.lab (.arr A))} {D : LTyR (model N) Γ (.arr A)}

private theorem enter (h : Typed L r D) (g : Typed L (.lam (run r)) D) :
    Holds L r (.lam (run r)) (D.set .none) := by
  cases r <;> first | exact h.reflLab | exact (Der.arrEta g h).symmLab

private theorem reassemble (a : Typed L r D) (b : Typed L s D)
    (h : Holds K (.lam (run (norm r))) (.lam (run (norm s))) D) : Holds L r s D := by
  have d := h.narrowEqLab (permit K)
  obtain ⟨f, g⟩ := presuppose d
  obtain ⟨a', e⟩ := (same_norm r).1 (a.narrowLab (permit L))
  obtain ⟨b', i⟩ := (same_norm s).1 (b.narrowLab (permit L))
  have c := (e.transLab (enter a' f)).transLab (d.effEqLab rfl (LTyR.set_set ..).symm)
  exact change_exits a b ((c.transLab (i.transLab (enter b' g)).symmLab).effEqLab rfl (LTyR.set_set ..))

end

theorem Rel.realize (h : Rel M t u) (a : Typed L t M) (b : Typed L u M) : Holds L t u M := by
  induction M with
  | top => exact (Der.topEta a .top).transLab (Der.topEta b .top).symmLab
  | prod _ _ i j =>
    exact BaseRecordEquality.record_ext a b (i h.1 a.fst b.fst) (j h.2 a.snd b.snd)
  | arr =>
    rcases h with h | h
    · exact from_norm h a
    · rw [← permits_wk] at h
      exact reassemble a b (.congLam h)

theorem Rel.meet (d : Rel M t u) (e : Rel V t u) : Rel (M.meet V) t u := by
  induction M with
  | top => cases V; trivial
  | prod _ _ i j => cases V; exact ⟨i d.1 e.1, j d.2 e.2⟩
  | arr =>
    cases V
    rcases d with h | h
    · exact .inl h
    rcases e with g | g
    · exact .inl g
    · exact .inr (h.orEq g)

theorem meet_record (d : Outer RecordRule (.eqLab L t u M)) (e : Outer RecordRule (.eqLab L t u V)) :
    Holds L t u (M.meet V) :=
  let a := presuppose (derive d)
  let b := presuppose (derive e)
  ((related d).meet (related e)).realize (meet_typed a.1 b.1) (meet_typed a.2 b.2)

theorem Rel.hide (y : (model N).ty Y) (h : Rel B t.wk u.wk)
    (a : Typed L t B.ex) (b : Typed L u B.ex) : Holds L t u B.ex := by
  induction B with
  | top => exact (Der.topEta a .top).transLab (Der.topEta b .top).symmLab
  | prod _ _ i j =>
    exact BaseRecordEquality.record_ext a b (i (t := .fst t) (u := .fst u) h.1 a.fst b.fst)
      (j (t := .snd t) (u := .snd u) h.2 a.snd b.snd)
  | arr =>
    rcases h with h | h
    · rw [norm_wk, norm_wk] at h
      exact from_norm (wk_inj y h) a
    · rw [norm_wk, norm_wk, run_wk, run_wk, ← permits_wk] at h
      exact reassemble a b (hide_lam h)

theorem hide_record (y : (model N).ty Y) (d : Outer RecordRule (.eqLab X t.wk u.wk B)) :
    Holds X.ex t u B.ex :=
  let a := hidden_types (derive d)
  (related d).hide y a.1 a.2

end SSA.RecordDerivations.Proofs
