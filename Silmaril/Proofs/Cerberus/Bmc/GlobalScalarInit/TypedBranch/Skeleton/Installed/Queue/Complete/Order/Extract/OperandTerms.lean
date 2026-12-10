module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Lookup
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Reduction

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}
variable {v : OperandBodies}

def operandAt (s : Bodies) (d : SiteBodies) (v : OperandBodies) (k : Nat) :=
  operandRows[k]?.bind fun r => resolve (operandTable s d v) r.2

/-- Transport complete resolution, including failures of alternative typings. -/
theorem resolvedTruth {gs : Table} (ext : Extends gs fs)
    (scope : (rs.flatMap fun r => atoms r.2).eraseDups.all
      (fun n => (gs.lookup n).isSome || (fs.lookup n).isNone) = true)
    (sat : Satisfied fs c rs) {k : Nat} {x : T}
    (ok : (rs[k]?.bind fun r => resolve gs r.2) = some x) : eval c x = true := by
  obtain ⟨r,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  have mem := List.mem_of_getElem? hit
  obtain ⟨t,typed,holds⟩ := sat r mem
  have agree : Agree fs gs r.2 := by
    intro n hn
    cases h : gs.lookup n with
    | some f => exact ext.lookup n f h
    | none =>
      have fresh := List.all_eq_true.mp scope n
        (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨r,mem,hn⟩))
      simpa [h] using fresh
  rw [resolve_eq _ agree,ok] at typed
  cases typed
  exact holds

theorem operandTruth (a : OperandAdmits s d v fs) (sat : Satisfied fs c operandRows)
    {k : Nat} {x : T} (ok : operandAt s d v k = some x) : eval c x = true := by
  have ext : Extends (operandTable s d v) fs := by
    apply extendsBindings a.profile.order.inventory
    simp only [operandTable,List.map_append,a.bindings,a.profile.sites,a.profile.order.bindings]
  exact resolvedTruth (k := k) ext a.scope sat ok

def got (arg : Term .lint) (k : Conversion) : T :=
  .conj (.unary .specifiedInt (.call₀ arg)) (.eq (.call₀ k.n) (.unary .intValue (.call₀ arg)))

def fetched (off : T) (arg : Term .lint) (k : Conversion) : T :=
  .disj (.disj off (got arg k)) (.neg (.unary .specifiedInt (.call₀ arg)))

def payloadAt (s : Bodies) (i : Rank) (x : Term .lint) : T :=
  .eq (.call₁ (if reader i then s.rval else s.wval) (e i)) (.unary .base (.unary .baseInt x))

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem fetchTerms (s : Bodies) (d : SiteBodies) (v : OperandBodies) :
    operandAt s d v 0 = some (fetched (.call₀ d.branch) d.arg5 v.no) ∧
    operandAt s d v 1 = some (fetched (.neg (.call₀ d.branch)) d.arg4 v.yes) ∧
    operandAt s d v 2 = some (.disj (.neg (.unary .specifiedInt (.call₀ v.init)))
      (got v.init v.start)) ∧
    operandAt s d v 3 = some (.eq (.call₀ v.init) (.unary .specified (.lit 17))) := by
  repeat' first | apply And.intro | resolve_refl

theorem payloadTerms (s : Bodies) (d : SiteBodies) (v : OperandBodies) :
    operandAt s d v 4 = some (payloadAt s 3 (.call₀ v.first)) ∧
    operandAt s d v 5 = some (payloadAt s 6 (.call₀ v.last)) ∧
    operandAt s d v 6 = some (payloadAt s 0 unspecifiedInt) ∧
    operandAt s d v 7 = some (payloadAt s 1 (v.start.term s v.unsigned v.init)) ∧
    operandAt s d v 8 = some (payloadAt s 2 (.unary .specified (.lit 18))) ∧
    operandAt s d v 9 = some (payloadAt s 4 (v.yes.term s v.unsigned d.arg4)) ∧
    operandAt s d v 10 = some (payloadAt s 5 (v.no.term s v.unsigned d.arg5)) := by
  repeat' first | apply And.intro | resolve_refl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
