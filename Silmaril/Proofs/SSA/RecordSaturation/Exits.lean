module

public import Silmaril.SSA.RecordSaturation.Defs

public section

namespace SSA.RecordSaturation.Proofs

open Ref

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l k : S.LTy} {Sg : Specs I} {E : EffAlg I}
    {L K : LTyR I Γ l} {M : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}

theorem exits_sub (L : LTyR I Γ l) : SubD (exits I Γ l) L := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ _ => trivial) (Fx.one_le _)
  | prod _ _ a b => exact .prod a b

private theorem ssubst_id {p : S.CTy} (r : RTm I Γ l p) : r.ssubst .stoup = r := by
  induction r <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private abbrev body (t : RTm I Γ l (.lab k)) : RTm I Γ (.prod l k) (.lab k) :=
  .slet (.fst .stoup) t

private abbrev once (t : RTm I Γ l (.lab k)) := RTm.fix .stoup (body t)

private theorem typed (d : Der Sg E (.lab .part L t M)) : Der Sg E (.lab .part L (once t) M) :=
  .fix .stoup (.sletLab (.fst .stoup) d)

/-- Substitute into a projection, keeping the client inside a stoup let.
The only substitution into the client is the identity. -/
private theorem unwind (d : Der Sg E (.lab .part L t M)) : Der Sg E (.eqLab L (once t) t M) := by
  have dp : Der Sg E (.lab .part L (.fst (.pair .stoup (once t))) L) := .fst (.pair .stoup (typed d))
  have e : Der Sg E (.eqLab L (once t) (.slet (.fst (.pair .stoup (once t))) t) M) :=
    .fixBeta (typed d) (.sletLab dp d)
  have f := (Der.andBeta1 dp .stoup).congSletLab (.reflLab d)
  have g : Der Sg E (.eqLab L (.slet .stoup t) (t.ssubst .stoup) M) :=
    .stoupBetaLab (.sletLab .stoup d) (by rwa [ssubst_id])
  rw [ssubst_id] at g
  exact e.transLab (f.transLab g)

/-- In fixSim the stoup of the square need not be the final stoup.
Use an identity mediator and a body with no recursive calls. -/
theorem change_exits (dt : Der Sg E (.lab .part L t (M.set .none)))
    (du : Der Sg E (.lab .part L u (M.set .none))) (d : Der Sg E (.eqLab K t u M)) :
    Der Sg E (.eqLab L t u M) := by
  let J := M.set .none
  let X := exits I Γ l
  have eq : Der Sg E (.eqLab X t u J) :=
    (d.narrowEqLab (exits_sub K)).effEqLab rfl (LTyR.set_set ..).symm
  have step {v : RTm I Γ l (.lab k)} (dv : Der Sg E (.lab .part L v J)) :
      Der Sg E (.lab .part ((X.prod J).set .one) (body v) (J.set .none)) := by
    simp only [X, exits, J, LTyR.set, LTyR.set_set]
    exact .sletLab (.fst .stoup) (dv.narrowLab (exits_sub L))
  have proj : Der Sg E (.eqLab (.prod X J)
      (.fst (.pair (.fst .stoup) (.snd .stoup))) (.fst .stoup) X) :=
    .andBeta1 (.fst (.pair (.fst .stoup) (.snd .stoup))) (.fst .stoup)
  have sim : Der Sg E (.eqLab L (once t) (once u) J) :=
    .fixSim (h := .stoup) (φh := .one) (.inl trivial) (step dt) (step du)
      .stoup (typed dt) (typed du) (proj.congSletLab eq)
  exact ((unwind dt).symmLab.transLab (sim.transLab (unwind du))).effEqLab rfl (LTyR.set_set ..)

end SSA.RecordSaturation.Proofs
