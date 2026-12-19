module

public import Silmaril.Proofs.SSA.WriteExcursion.Criterion
public import Silmaril.SSA.ContextsComparison.Motion.Thms
public import Silmaril.SSA.OuterSoundness.Sound

/-! # Partial typing and open-pool agreement of the exact test

Independent proofs in Neel Krishnaswami’s [concurrent SSA](../../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section
noncomputable section

namespace SSA.WriteExcursion.Proofs

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
local notation "I" => model A
local notation "T" => thr A
local notation "D" => CDer (specs A) (eff A) (ax A)
local notation "sp" => Specs.sp (specs A)
variable {Γ : Ctx sig} {k : sig.LTy}
variable {x y : Key Γ} {u v w : Word Γ} {Q : Assn (model A) Γ}
  {F P : CAssn (thr A) Γ} {L : LTyR (thr A).parts Γ k} {b : Bool}
  {s t : CTm (thr A) Γ k .reg} {ε : Fx}

/-- Both sides of Test admit the stated partial typing for every input. -/
theorem typed (x y : Key Γ) (a u v : Word Γ) :
    D (.reg .part (retTy (owned x y)) (visit x y u v done) (start x y a u) Fx.none) ∧
      D (.reg .part (retTy (owned x y)) (reset x done) (start x y a u) Fx.none) := by
  have t := (done_type (owned (A := A) x y)).conseq .part (drop_value (u := u))
  exact ⟨(visit_type v t).conseq .part weaken_start, (reset_type t).conseq .part weaken_start⟩

/-- Open standard pools agree even when the incoming value of x is
unknown. This conclusion is semantic and does not assert Test. -/
theorem pools (x y : Key Γ) (u v : Word Γ) :
    PoolEqAt (visit (A := A) x y u v done) (reset x done) (known x y u) := by
  let s := put (A := A) y u done
  have t := done_type (known (A := A) x y u)
  have left : D (.reg .part (retTy (known x y u)) (reset x (put y v s)) (known x y u) Fx.none) :=
    reset_type (put_type u (put_type v t))
  have right : D (.reg .part (retTy (known x y u)) (put y v (reset x s)) (known x y u) Fx.none) :=
    visit_type v t
  have vl := (OuterSoundness.region (CDer.reflReg (b := true) left)).1
  have vr := (OuterSoundness.region (CDer.reflReg (b := true) right)).1
  have pre : (known (A := A) x y u).Entails
      ((liftA T ((ptAny x).star ((sp SEOp.write).preAt (.pair y v) .unit))).star .top) := by
    rw [write_preAt, liftA_star]
    exact fun γ z h => ⟨z, SepAlg.emp, drop_value γ h, trivial, SepAlg.join_emp _⟩
  dsimp only [put, reset] at vr
  rw [wk_havoc] at vr
  have agree := (ContextsComparison.Motion.standard_commute (f := .write) (v := .pair y v)
    (by intro e; cases e) .unit (determinate x) pre s.wk vl vr).2
  rw [← wk_havoc] at agree
  have cancel := (OuterSoundness.region (reset_eq ((overwrite (b := true) u v t).transReg (same t)))).2.2
  intro γ st hs B hg hp
  have a := agree γ st hs B hg hp
  have c := cancel γ st hs B hg hp
  exact ⟨a.2.trans c.1, c.2.trans a.1⟩

end SSA.WriteExcursion.Proofs
