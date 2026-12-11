module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Client
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Client

public section

/-! # A generated comparison of functions using native equality on tuples -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Client

open Lem Source
variable {O : TypeOps} {L : Library O} (B : (D : Core.TypeModel) → Elaboration.Basis D)
  {D : Core.TypeModel} (q : @Sugar.Full D _ (B D).reference) (v : Bool)

attribute [local irreducible] program

/-- Exact syntax in the intrinsic HOL4 language, with equality eta-expanded. -/
theorem emitted : closed (checked B q L v) = native L v :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Client.emitted B q v

/-- The expanded standard product model discharges all three kinds of
leaf obligations for the two original claims. -/
theorem run_value : (label B q v).claim.run = v :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Client.run_value B q v

variable (K : KernelModel O)
  (eq : (kernelRoom O).Sat (.mk K) ((functionDecl L).equation bools).lower)
  (pairs : (kernelRoom O).Sat (.mk K) (Product.equations L .bool .bool).lower)

include eq pairs in
/-- In any other model the two sentences use only the wrapper equation
and the pair laws at bool × bool. No coordinate assumption is needed. -/
theorem agrees : (closed (checked B q L v)).closed (K.restrict _) = (label B q v).claim.run := by
  rw [emitted, run_value]
  exact Proofs.Logic.HOL4.FromLem.Basic.Lowering.Client.native_value _ ((sat_lower K _).1 eq)
    ((Product.equations_iff _ _ _).1 ((sat_lower K _).1 pairs)) v

include eq pairs in
theorem kernel (ν : @HOL.FreeEnv _ K.families.toHOL) :
    letI := K.families.toHOL
    letI := K.terms
    HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (closed (checked B q L v)).lower.tm .boolTy
      (label B q v).claim.run :=
  ((closed (checked B q L v)).eval_lower_iff K ν _ _).2 (agrees B q v K eq pairs)

include eq pairs in
theorem room_iff (V : Family.Supply) :
    (kernelRoom O).Sat (.mk K) (closed (checked B q L v)).lower ↔
      Family.family.holds ⟨_, (world B q).runtime⟩ (Family.claim V (label B q v).claim) :=
  (sat_lower K _).trans ((iff_of_eq (congrArg (· = true) (agrees B q v K eq pairs))).trans
    (Family.claim_run_iff V _).symm)

example : (label Source.basis (Source.full .unit) true).Holds := run_value _ _ true
example : ¬(label Source.basis (Source.full .unit) false).Holds :=
  Bool.eq_false_iff.mp (run_value _ _ false)

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Client

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering

open Lem
open Elaboration (World)
open Lem.Library.Basic (Op)
open scoped Lem.Shallow

variable {O : TypeOps} (L : Library O) (B : (D : Core.TypeModel) → Elaboration.Basis D)
  {D : Core.TypeModel} (q : @Sugar.Full D _ (B D).reference)

/-- Even an available named comparator cannot take over the inline use. -/
private def conflict : Mapping.Plan :=
  ⟨[⟨Op.structural.key, ⟨"dispatch", "agrees"⟩, .imported⟩], by decide⟩

attribute [local irreducible] Source.Checked.linked

example (S : Signature O) :
    let d := (Source.Checked.linked B q).development
    (lookup conflict d.world L S (d.files.extension.trackKeys fun _ _ => none)
      Op.structural.scheme (Source.Checked.eqRef B q).symbol).isNone := by lem_rfl

/-- The tuple constructor needs a declaration with that exact scheme. -/
example : lookup Client.plan World.initial L (Signature.empty O) (fun _ _ => none)
    pairScheme (World.initial.data _ .pair) = none := rfl

example : lookup Client.plan World.initial L (Product.comma.declare (Product.projScheme L 0))
    (fun _ _ => none) pairScheme (World.initial.data _ .pair) = none := rfl

/-- A fresh symbol of the tuple scheme is not the intrinsic pair. -/
private def other := World.initial.extend ["Client", "other"] pairScheme
  ((Core.Data.pair (.param (0 : Fin 2)) (.param (1 : Fin 2))).map World.initial.data)

example : lookup Client.plan other L (Product.sig L) (fun _ _ => none)
    pairScheme (.inr .fresh) = none := rfl

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering
