module

public import Silmaril.Proofs.SSA.RecordEntailment.Split
public import Silmaril.SSA.BasePreservation.Endpoints.Thms
public import Silmaril.SSA.EntryExchange.Thms

/-! Reflect at the smaller interface separately for each premise.
Only the section law at the bare stoup is used semantically. -/

public section

namespace SSA.RecordEntailment.Proofs
open Ref SSA.Std BasePreservation.Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy} {Y : sig.Ty}
  {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k} {K J : LTyR (model N) Γ j}
  {t u : RTm (model N) Γ l (.lab j)} {f : RTm (model N) Γ j (.lab k)}
  {R : LTyR (model N) (Y :: Γ) k} {V : LTyR (model N) (Y :: Γ) j}

private theorem sound {i : Site.J N} (d : Proven i) : i.Valid :=
  Der.sound equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid (fun _ _ _ _ h => h.elim) d

private theorem restrict (h : ∀ γ x, K.at γ x ⊆ J.at γ x) : SubD (J.set .none) (K.set .none) := by
  induction K with
  | top => cases J; exact .top
  | arr => cases J; exact .arr (fun δ => h δ.1 δ.2) (Fx.le_refl _)
  | prod _ _ a b => cases J; exact .prod (a (fun γ x => h γ (.inl x))) (b (fun γ x => h γ (.inr x)))

-- The round trip reaches every handler input, so every split of the
-- original typing must already include that input.
theorem handler {m : Mode} (s : HasSection f M K) (d : Proven (.lab m L (.slet t f) M)) :
    Proven (.lab .part L t (K.set .none)) := by
  obtain ⟨J, a, b⟩ := split d
  obtain ⟨_, g, c, e⟩ := s
  have h := validLab_none_iff.mp (sound (Der.sletLab b c))
  have agree := (sound (Der.effEqLab (M' := K) e rfl (LTyR.set_set ..))).2.2
  apply a.subLab (restrict ?_)
  intro γ x w hw
  have p := (h γ x).of_agree (agree γ x)
  obtain ⟨v, jn, hv⟩ := p.exits ((J.set .none).supports_post γ) hw (join_emp w)
    (.ret x w) (Finset.disjoint_empty_left _)
  obtain rfl := join_func jn (join_emp v)
  change w ∈ (J.set .none).at γ x at hv
  rwa [LTyR.at_set] at hv

private theorem identity {i : sig.CTy} (r : RTm (model N) Γ j i) : r.ssubst .stoup = r := by
  induction r <;> simp_all [RTm.ssubst, RTm.wk, RTm.ren]

theorem reflect (s : HasSection f M K) (d : Proven (.eqLab L (.slet t f) (.slet u f) M)) :
    Proven (.eqLab L t u K) := by
  obtain ⟨dt, du⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  have e : HasSection f (M.set .none) K := by simpa only [HasSection, LTyR.set_set] using s
  have a := handler e dt
  have b := handler e du
  obtain ⟨h, g, p, q⟩ := s
  have un := Der.stoupBetaLab (.sletLab .stoup h) ((identity f).symm ▸ h)
  rw [identity] at un
  have hi := (Der.congSletLab un p.reflLab).transLab q
  have r := BaseRecordEquality.cancel_encoding a b (.sletLab .stoup h) p hi dt du
    (d.effEqLab rfl (LTyR.set_set ..).symm)
  exact r.effEqLab rfl (LTyR.set_set ..)

private theorem install (h : Proven (.lab .part (K.set .none) f (M.set .none)))
    (d : Proven (.eqLab L t u K)) : Proven (.eqLab L (.slet t f) (.slet u f) M) :=
  (Der.congSletLab (d.effEqLab rfl (LTyR.set_set ..).symm) h.reflLab).effEqLab rfl (LTyR.set_set ..)

theorem meet (a : HasSection f M K) (b : HasSection f U J) (ok : EntryExchange.MeetEntries K J)
    (d : Proven (.eqLab L (.slet t f) (.slet u f) M)) (e : Proven (.eqLab L (.slet t f) (.slet u f) U)) :
    Proven (.eqLab L (.slet t f) (.slet u f) (M.meet U)) :=
  install (combine a.1 b.1) (EntryExchange.meet ok (reflect a d) (reflect b e))

theorem ex (a : HasSection f.wk R V) (ok : EntryExchange.ExEntries V)
    (d : Proven (.eqLab L.wk (RTm.slet t f).wk (RTm.slet u f).wk R)) :
    Proven (.eqLab L (.slet t f) (.slet u f) R.ex) :=
  install (hide a.1) (EntryExchange.ex ok (reflect a d))

end SSA.RecordEntailment.Proofs
