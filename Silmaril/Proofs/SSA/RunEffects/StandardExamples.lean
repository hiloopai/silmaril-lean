module

public import Silmaril.SSA.RunEffects.StandardExamples.Defs
public import Silmaril.SSA.RunEffects.DetLoop.Thms

/-! Silmaril's standard heap clients of Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.RunEffects.StandardExamples.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

variable {j : CJudg (thr A) (eff A)}

theorem sc (d : Der j) : j.SemOrder (fun _ => poolEqRuns A) :=
  SSA.SC.Std.CDerOn.soundOrder_std DetSeq.standard DetLoop.standard
    (by simp [rules]) (by simp [rules]) (by simp [rules]) (by simp [rules]) d

theorem ra (ty : j.IsTy) (d : Der j) : j.RSafe (RAV.overT A) :=
  SSA.Ref.CDerOn.rsafe_ty_order (RAV.overT A) (fun _ => poolEqRuns A)
    specs_valid (eff_actValid A) not_blocked DetSeq.standard DetLoop.standard
    (by simp [rules]) (fun _ => SSA.SC.EqSemRuns.pool_inOrder
      SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16)
    (by simp [rules]) (by simp [rules]) (fun _ _ => SSA.SC.EqSemRuns.pool_unifN
      (thr A) SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16)
    (by simp [rules]) ty d

variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {M : LTyR (thr A).parts Γ k}
  {t : CTm (thr A) Γ ξ l (.lab k)} {r : CTm (thr A) Γ ξ k .reg}
  {P : CAssn (thr A) Γ} {ε ε₀ : (eff A).E Γ}

theorem loopTyped (ht : Der (.lab .part L t M)) : Der (.lab .part L (exitLoop t) M) :=
  .fix (by simp [rules]) ht (.fst (by simp [rules]) .part (.stoup (by simp [rules]) .part))

theorem unfoldExit (ht : Der (.lab .part L t M)) (b : Bool) :
    Der (.eqLab b L (exitLoop t) t M) := by
  have hf := loopTyped ht
  have hu : Der (.lab .part L (.fst (.pair t (exitLoop t))) M) :=
    .fst (by simp [rules]) .part (.pair (by simp [rules]) .part ht hf)
  exact .transLab (by simp [rules]) (.fixBeta (by simp [rules]) hf hu)
    (.andBeta1 (by simp [rules]) hu ht)

theorem underSlet (ht : Der (.lab .part L t M)) (hr : Der (.reg .part M r P ε)) (b : Bool) :
    Der (.eqReg b L (.slet (exitLoop t) r) (.slet t r) P) :=
  .congSletReg (by simp [rules]) (unfoldExit ht b) (.reflReg (by simp [rules]) hr)

theorem transfer (ht : Der (.lab .part L t M)) (hr : Der (.reg .part M r P ε₀))
    (donor : Der (.reg .part L (.slet t r) P ε)) :
    Der (.reg .part L (.slet (exitLoop t) r) P ε) :=
  .eqEffectReg (by simp [rules]) .part (.sletReg (by simp [rules]) .part (loopTyped ht) hr)
    (underSlet ht hr false) donor

end SSA.RunEffects.StandardExamples.Proofs
