module

public import Silmaril.SSA.BasePreservation.VisibleModel.Thms
public import Silmaril.SSA.RuleCorrespondence.Labels

/-! # Opening a hidden address in a label equation

Independent results for Neel Krishnaswami's *ssa-v2*, base theory §1.9.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/current.md`.
-/

public section

namespace SSA.RecordObstruction.Inline

open Ref SSA.Std BasePreservation BasePreservation.InlineModel Escape

variable {N : Type} [DecidableEq N] [Infinite N]
  {Γ : Ctx sig} {A : sig.Ty} {l k : sig.LTy} {L : LTyR (model N) Γ l}
  {K M : LTyR (model N) Γ k} {B : LTyR (model N) (A :: Γ) k}
  {t u : RTm (model N) Γ l (.lab k)}

/-- At a meet, the extra interpretation checks both families of entries. -/
theorem meet_iff :
    Interpreted (.eqLab L t u (K.meet M)) ↔
      Interpreted (.eqLab L t u K) ∧ Interpreted (.eqLab L t u M) := by
  simp only [Interpreted, LTyR.meet_star, RuleCorrespondence.label_meet_iff, forall_and]

/-- For any witness sort, the exact test after hiding uses translations and
frames chosen before the witness enters scope. -/
theorem hide_iff :
    Interpreted (.eqLab L t u B.ex) ↔ ∀ a : Keys Γ,
      EqLab (L.star (a.cells none)).wk (instrument a t).wk
        (instrument a u).wk (B.star (a.cells none).wk) := by
  simp only [Interpreted, LTyR.ex_star, RuleCorrespondence.label_ex_iff]

open JointExits ObservedBlock.Example

/-- The converse of existential hiding for *derivations* fails. Even when
the entry ignores the extra address, the equation at the hidden entry can
be proved while the equation in the witness context cannot. -/
theorem opening_fails (N : Type) [DecidableEq N] [Infinite N] (n : ℕ) (φ : Fx) :
    let L : LTyR (model N) Params (.arr .unit) := .arr .unit .top .one
    let t := RTm.lam (A := Addr) (inlined N n).c.wk
    let u := RTm.lam (A := Addr) (RTm.specTm (input N) (output N n)).wk
    let B := (LTyR.arr Addr (input N).wk φ).wk (A := Addr)
    Proven (.eqLab L t u B.ex) ∧ ¬ Proven (.eqLab L.wk t.wk u.wk B) := by
  obtain ⟨h, _, no⟩ := label_counterexample N n φ
  exact ⟨h.subEq (.arr (fun _ _ ⟨_, ok⟩ => ok) (Fx.le_refl _)), no⟩

end SSA.RecordObstruction.Inline
