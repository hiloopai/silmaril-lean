module

public import Silmaril.Proofs.SSA.WitnessCuts.Domains

@[expose] public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u v : RTm (model N) Γ l (.lab k)} {p q : Spine}

theorem build {b : Rule}
    (s : Step (specs N) (HeapTypicality.effects N) Scoped b (.eqLab L t u M))
    (ok : NoCut b := by unfold NoCut; decide) : Scoped (.eqLab L t u M) :=
  .eqLab ok s (fun _ h => h)

theorem limit (d : Scoped (.eqLab L t u V)) (h : Inc M V) : Scoped (.eqLab L t u M) :=
  build (.subEq (build (.effEqLab d rfl (LTyR.set_set ..).symm)) h.sub)

private abbrev body (t : RTm (model N) Γ l (.lab k)) : RTm (model N) Γ (.prod l k) (.lab k) :=
  .slet (.fst .stoup) t

private abbrev once (t : RTm (model N) Γ l (.lab k)) := RTm.fix .stoup (body t)

private theorem typed (d : Proven (.lab .part L t M)) : Proven (.lab .part L (once t) M) :=
  .fix .stoup (.sletLab (.fst .stoup) d)

private theorem identity {i : sig.CTy} (t : RTm (model N) Γ l i) : t.ssubst .stoup = t := by
  induction t <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private theorem spare (a : Omits t) : Omits (once t) := by
  cases Γ
  · trivial
  · obtain ⟨s, rfl⟩ := a
    exact ⟨once s, rfl⟩

private theorem unwind (d : Proven (.lab .part L t M)) (a : Omits t) : Scoped (.eqLab L (once t) t M) := by
  have dp : Proven (.lab .part L (.fst (.pair .stoup (once t))) L) := .fst (.pair .stoup (typed d))
  have e : Scoped (.eqLab L (once t) (.slet (.fst (.pair .stoup (once t))) t) M) :=
    build (.fixBeta (.lab (typed d)) (.lab (.sletLab dp d)))
  have f := build (.congSletLab (build (.andBeta1 (.lab dp) (.lab .stoup))) (build (.reflLab (.lab d))))
  have g : Scoped (.eqLab L (.slet .stoup t) (t.ssubst .stoup) M) :=
    build (.stoupBetaLab (.lab (.sletLab .stoup d)) (.lab (by rwa [identity])))
  rw [identity] at g
  refine .cut ?_ e (.cut ?_ f g)
  all_goals
    cases Γ
    · trivial
    · obtain ⟨s, rfl⟩ := a
      first | exact ⟨.slet (.fst (.pair .stoup (once s))) s, rfl⟩ | exact ⟨.slet .stoup s, rfl⟩

/-- The identity simulation of RecordSaturation.change_exits creates
only cuts built from the two endpoints, so preserves their scope. -/
theorem restore (dt : Types L t M) (du : Types L u M) (a : Omits t) (b : Omits u)
    (d : Scoped (.eqLab K t u M)) : Scoped (.eqLab L t u M) := by
  let J := M.set .none
  let X := anyExit N Γ l
  have eq : Scoped (.eqLab X t u J) :=
    build (.effEqLab (build (.narrowEqLab d (permit K))) rfl (LTyR.set_set ..).symm)
  have step {v : RTm (model N) Γ l (.lab k)} (dv : Types L v M) :
      Proven (.lab .part ((X.prod J).set .one) (body v) (J.set .none)) := by
    simp only [X, anyExit, exits, J, LTyR.set, LTyR.set_set]
    exact .sletLab (.fst .stoup) (dv.narrowLab (permit L))
  have proj : Scoped (.eqLab (.prod X J)
      (.fst (.pair (.fst .stoup) (.snd .stoup))) (.fst .stoup) X) :=
    build (.andBeta1 (.lab (.fst (.pair (.fst .stoup) (.snd .stoup)))) (.lab (.fst .stoup)))
  have sim : Scoped (.eqLab L (once t) (once u) J) :=
    build (.fixSim (h := .stoup) (φh := .one) (.inl trivial) (.lab (step dt)) (.lab (step du))
      (.lab .stoup) (.lab (typed dt)) (.lab (typed du)) (build (.congSletLab proj eq)))
  have h := Scoped.cut (spare a) (build (.symmLab (unwind dt a))) (.cut (spare b) sim (unwind du b))
  exact build (.effEqLab h rfl (LTyR.set_set ..))

end SSA.WitnessCuts.Proofs
