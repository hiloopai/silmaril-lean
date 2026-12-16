module

public import Silmaril.SSA.ActionTransport.Thms
public import Silmaril.SSA.ActionTransport.Read.Defs
import Silmaril.Proofs.SSA.ActionTransport.Read

/-!
# Failure of exact-grade transport without effect weakening

Neel Krishnaswami, *ssa-v2*, concurrent model §5.14 and theorems §6.6 (X1).
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.ActionTransport.Read

open Designated Designated.Ref Designated.SC Designated.SC.Std
open _root_.SSA.Std (sigD16 SEOpD16 SBase actFxD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Standard action grades are bounded by the source grades. -/
theorem bound (f : SEOpD16) : (actFxD16 f).le (score f) := by
  cases f <;> first | exact Fx.le_refl _ | exact ⟨id, False.elim, id⟩

theorem bounded : (actions A).Bounded := fun _ f _ => bound f

/-- Both effect algebras make valid action promises. -/
theorem valid : (actions A).source.ActValid :=
  ⟨fun f v h => (eff_actValid A).ro_act f v ((bound f).1 h),
    fun f v h => (eff_actValid A).det_act f v ((bound f).2.1 h)⟩

variable {Ax : CAx (thr A)}

/-- Two permitted inferences give the total source typing. -/
theorem source : Lockset.Ref.CDerOn (specs A).lift (actions A).source Ax rules (judgement A) :=
  Proofs.source

/-- No target derivation has this exact grade with the same two rules. -/
theorem no_target :
    ¬ Lockset.Ref.CDerOn (specs A).lift (eff A) Ax rules ((actions A).map (judgement A)) :=
  Proofs.no_target

/-- Effect weakening recovers this typing, even without the operation rule. -/
theorem repair {R : Bool → SSA.Ref.CRuleD16 → Prop} (hb : R false .bot) (hs : R false .subEffectReg) :
    Lockset.Ref.CDerOn (specs A).lift (eff A) Ax R ((actions A).map (judgement A)) :=
  Lockset.Ref.CDerOn.subEffectReg hs .tot (Lockset.Ref.CDerOn.bot hb .tot) (Fx.one_le grade)

end SSA.ActionTransport.Read
