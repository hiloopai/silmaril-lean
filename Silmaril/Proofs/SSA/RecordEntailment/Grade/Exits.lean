module

public import Silmaril.SSA.RecordEntailment.Grade.Defs
public import Silmaril.SSA.RecordSaturation.Defs

/-! Lift the one-round simulation of `RecordSaturation.change_exits` to
models whose additional endpoint typings or equations need not derive. -/

public section

namespace SSA.RecordEntailment.Grade.Proofs

open SSA.Std BaseStructure BasePreservation.Escape RecordSaturation Ref

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {X : Site.J N → Prop} {L K J : LTyR (model N) Γ l} {M U V : LTyR (model N) Γ k}
  {t u : RTm (model N) Γ l (.lab k)} {m : Mode}

theorem proven_closed : Closed (Proven (N := N)) :=
  fun h => toDer (stepOn (R := fun _ => True) trivial (step_mono (fun _ d => toOn d) h))

theorem sound (h : Closed X) {j : Site.J N} (d : Proven j) : X j :=
  induction_step (motive := X) (fun _ _ _ f => h (step_mono (fun _ p => p.2) f)) (toOn d)

-- Generalize RecordSaturation.change_exits from syntactic derivability to X.
private theorem accepts (L : LTyR (model N) Γ l) : SubD (exits (model N) Γ l) L := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ _ => trivial) (Fx.one_le _)
  | prod _ _ a b => exact .prod a b

private theorem identity {p : sig.CTy} (r : RTm (model N) Γ l p) : r.ssubst .stoup = r := by
  induction r <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private abbrev body (v : RTm (model N) Γ l (.lab k)) : RTm (model N) Γ (.prod l k) (.lab k) :=
  .slet (.fst .stoup) v

private abbrev once (v : RTm (model N) Γ l (.lab k)) := RTm.fix .stoup (body v)

private theorem unwind (h : Closed X) (d : X (.lab .part L t M)) :
    X (.lab .part L (once t) M) ∧ X (.eqLab L (once t) t M) := by
  have dt : X (.lab .part L (once t) M) :=
    h (.fix (h .stoup) (h (.sletLab (h (.fst (h .stoup))) d)))
  have dp : X (.lab .part L (.fst (.pair .stoup (once t))) L) := h (.fst (h (.pair (h .stoup) dt)))
  have e : X (.eqLab L (once t) (.slet (.fst (.pair .stoup (once t))) t) M) :=
    h (.fixBeta dt (h (.sletLab dp d)))
  have f := h (.congSletLab (h (.andBeta1 dp (h .stoup))) (h (.reflLab d)))
  have g : X (.eqLab L (.slet .stoup t) (t.ssubst .stoup) M) :=
    h (.stoupBetaLab (h (.sletLab (h .stoup) d)) (by rwa [identity]))
  rw [identity] at g
  exact ⟨dt, h (.transLab e (h (.transLab f g)))⟩

theorem change_exits (h : Closed X) (dt : X (.lab .part L t (M.set .none)))
    (du : X (.lab .part L u (M.set .none))) (d : X (.eqLab K t u M)) : X (.eqLab L t u M) := by
  let A := M.set .none
  let B := exits (model N) Γ l
  have eq : X (.eqLab B t u A) :=
    h (.effEqLab (h (.narrowEqLab d (accepts K))) rfl (LTyR.set_set ..).symm)
  have step {v : RTm (model N) Γ l (.lab k)} (dv : X (.lab .part L v A)) :
      X (.lab .part ((B.prod A).set .one) (body v) (A.set .none)) := by
    simp only [B, exits, A, LTyR.set, LTyR.set_set]
    exact h (.sletLab (h (.fst (h .stoup))) (h (.narrowLab dv (accepts L))))
  have proj : X (.eqLab (.prod B A)
      (.fst (.pair (.fst .stoup) (.snd .stoup))) (.fst .stoup) B) :=
    sound h (.andBeta1 (.fst (.pair (.fst .stoup) (.snd .stoup))) (.fst .stoup))
  obtain ⟨pt, et⟩ := unwind h dt
  obtain ⟨pu, eu⟩ := unwind h du
  have sim : X (.eqLab L (once t) (once u) A) :=
    h (.fixSim (h := .stoup) (φh := .one) (.inl trivial) (step dt) (step du)
      (h .stoup) pt pu (h (.congSletLab proj eq)))
  exact h (.effEqLab (h (.transLab (h (.symmLab et)) (h (.transLab sim eu)))) rfl (LTyR.set_set ..))

end SSA.RecordEntailment.Grade.Proofs
