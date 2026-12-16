module

public import Silmaril.Proofs.SSA.BaseInsertion.CompareCell
public import Silmaril.Proofs.SSA.BaseInsertion.Trip
import Silmaril.Proofs.SSA.BaseInsertion.Pointer

/-!
# Moving the second allocation ahead of fresh-name generation

New total example for Neel Krishnaswami's base substitution claim.
The weak contract forgets which value was stored. Commuting the actions
lets us bind that value before invoking freshness.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Total.Proofs

open Nom Ref SepAlg SSA.Std BaseStructure Weakening
open BaseInsertion.Proofs (anyExit accepts any_frame stop stop_type relax)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

private abbrev body : RTm (model N) Γ finish (.lab (.arr value)) := .lam (allocate N (.var .z))

private theorem body_type :
    Der (Weakening.specs N) (HeapTypicality.effects N) (.lab .tot (anyExit (Γ := Γ)) body accepts) :=
  .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
    (.subEffectReg (any_frame (allocate_type (.var .z))) (Fx.le_none _))

private theorem body_wk {A : sig.Ty} : (body (N := N) (Γ := Γ)).wk (A := A) = body := by
  rw [wk_eq_subst]
  simp only [body, RTm.subst, allocate_subst, Tm.subst, Subst.lift, Tm.up_pure]

private theorem body_subst (v : V Γ) : (allocate N (.var .z)).subst₁ v = allocate N v := by
  simp only [RTm.subst₁, allocate_subst, Tm.subst, Subst.cons, Tm.up_pure]

abbrev wrap (c : RTm (model N) [] finish .reg) : RTm (model N) [] finish .reg :=
  .slet (.lam stop) c

theorem relay : Der (Weakening.specs N) (HeapTypicality.effects N)
    (.lab .tot (anyExit (Γ := [])) (.lam stop) anyExit) :=
  .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (stop_type _)

theorem trip_total : Der (Weakening.specs N) (HeapTypicality.effects N)
    (.reg .tot anyExit (Total.trip N) .emp Fx.none) :=
  .sletReg relay (.sletReg body_type (relax BaseInsertion.Proofs.forward_total))

private theorem swap_code :
    (compareCell N (Γ := [loc, loc]) (.var .z) (ptr (.s .z))).ren Ren.swap =
      compareCell N (.var (.s .z)) (ptr .z) := by
  simp only [compare_ren, ptr, Tm.ren, Ren.swap]

private theorem move :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg anyExit (.new (allocate N (ptr .z))) (reordered N) .emp) := by
  have h1 : Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part (anyExit (Γ := [])) (.new (allocate N (ptr .z))) .emp (Fx.detNb.both allocFx)) :=
    .new (𝓔 := HeapTypicality.effects N) (ε := allocFx)
      (.conseq (.forgetReg (allocate_type _)) (fun _ _ h => h.1))
  have h2 : Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part anyExit (reordered N) .emp (Fx.detNb.both allocFx)) :=
    .narrowReg (.forgetReg reordered_type) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  have eq := Der.newCommOp (𝓔 := HeapTypicality.effects N) (f := .alloc) (v := number [])
    (r := compareCell N (.var .z) (ptr (.s .z))) (ε' := Fx.detNb.both allocFx) h1 (by rwa [swap_code])
  rwa [swap_code] at eq

private theorem via_direct :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg anyExit (.slet body (direct N)) (reordered N) .emp) := by
  have start := Der.sletReg (.forgetLab body_type) (relax (BaseInsertion.Proofs.direct_type (N := N)))
  have call : Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part (anyExit (Γ := [loc])) (.app body (ptr .z)) (.and .emp .fresh) Fx.none) :=
    .conseq (.app (.forgetLab body_type) (ptr .z) (Fx.le_refl _)) (fun _ _ _ => trivial)
  have β := Der.arrBeta (𝓔 := HeapTypicality.effects N) (ε' := allocFx) call
    (by rw [body_subst]; exact .conseq (.forgetReg (allocate_type _)) (fun _ _ h => h.1))
  rw [body_subst] at β
  have step : (direct N).ssubst body = .new (.app body (ptr .z)) := by
    simp only [direct, RTm.ssubst, body_wk]
  have cut := Der.stoupBetaReg (𝓔 := HeapTypicality.effects N) (ε' := Fx.detNb.both Fx.none) start
    (by rw [step]; exact .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none) call)
  rw [step] at cut
  exact .transReg cut (.transReg (.congNew β) move)

theorem trip_reorder :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg anyExit (Total.trip N) (wrap (reordered N)) .emp) :=
  .congSletReg (.reflLab (.forgetLab relay))
    (.transReg (.congSletReg (.reflLab (.forgetLab body_type)) (.effEq BaseInsertion.Proofs.pointer_eq rfl))
      via_direct)

end SSA.BaseInsertion.Total.Proofs
