module

public import Silmaril.SSA.Refinement.UniformSwap.RankDerivation.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankDerivation

/-!
# Unrestricted outer uniformity and soundness on standard SC heaps

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RunOrder.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.SC _root_.SSA.Designated.SC.Std
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open _root_.SSA.Designated.Ref.UniformSwap
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

open _root_.SSA.Designated.Ref.RunUniformity

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → CRuleD16 → Prop}

/-- The finer model compares all five run observations and well-founded
mark tests. It validates feedback for any square in that model. -/
theorem ranked_unif : (rankedEq A).Unif :=
  EqSem.ranked_unif _ _ _ _ _ finiteBranching

/-- All the fixed axioms, read-only rules and fourteen thread laws of
the revised calculus preserve the finer equality. -/
theorem ranked_laws : (rankedEq A).SatRun (effSem A) (eff A) (ax A) true :=
  Proofs.ranked_laws

/-- Determinacy in the finer model, with the author's original effects
and totality premises. -/
theorem ranked_det : (rankedEq A).DetSound (effSem A) :=
  Proofs.ranked_det

/-- Every derivable outer equation also preserves well-founded mark
tests. Inner equations use the original equality at a type. -/
theorem ranked_std {j : CJudg (thr A) (eff A)} (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    j.Sem ((teqEq A).pick (rankedEq A)) (effSem A) :=
  Proofs.ranked_std d

/-- Soundness for every subset of the revised rules, including all
rules at both flags. Equality on runs tests stuckness in both directions. -/
theorem sound_runs : Sound A R :=
  Proofs.sound_runs

/-- The unrestricted judgement, with no rule selector or further semantic
premise. Applies to both equations and typings. -/
theorem sound_derivation {j : CJudg (thr A) (eff A)} (d : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) j) :
    j.Sem (fun _ => poolEq A) (effSem A) :=
  sound_runs _ d.toOn

/-- T2 for regions and labels at either flag, with no restrictions
on the rule selector. -/
theorem CEq.holds_runs {b : Bool} {j : CEqJ (thr A)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (j.judg b)) :
    j.Holds (poolEq A) := by
  cases j <;> exact sound_runs _ d

/-- T3 in typed SC pool contexts, including both stuckness tests. -/
theorem CEq.ctxEqR_runs {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {r t : CTm (thr A) Γ ξ l .reg} {P : CAssn (thr A) Γ} {b : Bool}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqReg b L r t P)) :
    Pool.Fill.CtxEqR (model A).Mt (thr A).sem (regTy L P) ∅ (regFill r) (regFill t) := by
  obtain ⟨vr, vt, eq⟩ := ceqReg_poolEq_iff.mp (sound_runs _ d)
  exact PoolEqAtR.ctxEqR equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 vr vt eq

/-- Every enabled derivable square transfers a budget for a fixed
observer schedule. The target may use different delay bounds. -/
theorem transfer_ranked (x : OuterSquare A R) :
    Transfers x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) :=
  sound_iff_budgets.mp sound_runs x

/-- In particular the ordinal obstruction is impossible already at
the two terms of any derivable outer label equation. -/
theorem noRankDrop_of_derivation {Γ : Ctx sigD16} {ξ : Comp Γ} {l m : sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {M : LTyR (thr A).parts Γ m} {u v : CTm (thr A) Γ ξ l (.lab m)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqLab true L u v M)) :
    NoRankDrop M u v :=
  Proofs.noRankDrop_of_derivation d

variable {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- The original typed rule with a derivable square. All five
premises may themselves use unrestricted outer uniformity. -/
theorem fixUnif_runs (pure : h.Pure)
    (ds : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part L s K))
    (dt : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part (.prod K M) t M))
    (dt' : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (dh : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part M' h M))
    (sq : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  sound_derivation (.fixUnif pure ds dt dt' dh sq)

end SSA.RunOrder.SC.Std
