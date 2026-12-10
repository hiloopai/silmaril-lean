module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.DecisionCertificate

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension}
variable {v : OperandBodies} {w : DecisionBodies} {b : ReturnBodies}

private theorem extension (a : ReturnAdmits s d v w b fs) :
    Extends (returnTable s d v w b) fs := by
  have h := a.decision.operands
  apply extendsBindings h.profile.order.inventory
  simp only [returnTable,decisionTable,operandTable,List.map_append,a.bindings,
    a.decision.bindings,h.bindings,h.profile.sites,h.profile.order.bindings]

private def atReturn (s : Bodies) (d : SiteBodies) (v : OperandBodies) (w : DecisionBodies)
    (b : ReturnBodies) (k : Nat) :=
  returnRows[k]?.bind fun r => resolve (returnTable s d v w b) r.2

private def getNumber (b : ReturnBodies) : T :=
  .disj (.neg (isSpec b.arg)) (got b.arg b.conv)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Resolve the complete occurrences, including the overloaded destructor
and both layers of let bindings. The final equality is on Loaded_Int. -/
private theorem terms (s : Bodies) (d : SiteBodies) (v : OperandBodies)
    (w : DecisionBodies) (b : ReturnBodies) :
    atReturn s d v w b 0 = some (getNumber b) ∧
    atReturn s d v w b 1 = some (.eq (.call₀ b.arg) (.call₀ v.last)) ∧
    atReturn s d v w b 2 = some (.eq (.call₀ b.result) (b.conv.term s v.unsigned b.arg)) ∧
    reify (returnTable s d v w b) [] 24 (.atom resultName) = some ⟨.lint,.call₀ b.result⟩ := by
  repeat' first | apply And.intro | resolve_refl

/-- The three rows alone transport any specified in-range reload.
No restriction on the four adjustment values or unsigned bit is used. -/
theorem returnOfLoad (a : ReturnAdmits s d v w b fs) (sat : Satisfied fs c returnRows)
    {z : Int} (load : eval c v.last = .specified z)
    (lo : eval c s.lower ≤ z) (hi : z ≤ eval c s.upper) :
    eval c b.arg = eval c v.last ∧ eval c b.conv.n = z ∧
    eval c b.result = eval c v.last ∧ value fs c .lint (.atom resultName) = some (.specified z) := by
  obtain ⟨fetch,copy,bind,atom⟩ := terms s d v w b
  have ext := extension a
  have eq : eval c b.arg = eval c v.last :=
    (Complete.equality .lint _ _).mp (resolvedTruth (k := 1) ext a.scope sat copy)
  have spec := eq.trans load
  have num : eval c b.conv.n = z := by
    have h := resolvedTruth (k := 0) ext a.scope sat fetch
    unfold eval Term.eval at *
    simpa [getNumber,isSpec,got,Term.run,spec,Unary.act,Loaded.spec,Loaded.payload,Ty.equal] using h
  have out : eval c b.result = eval c (b.conv.term s v.unsigned b.arg) :=
    (Complete.equality .lint _ _).mp (resolvedTruth (k := 2) ext a.scope sat bind)
  have result := out.trans (inRange v.unsigned spec num lo hi)
  exact ⟨eq,num,result.trans load.symm,(lookupIn ext c atom).trans (congrArg some result)⟩

theorem sampleResult (h : Returned v b fs c) {x : Sample} (observed : sample fs c = some x) :
    x.result = .specified 31 := by
  unfold sample at observed
  simp only [bind,Option.bind_eq_some_iff,h.lookup,pure,Option.some.injEq] at observed
  obtain ⟨_,_,_,_,_,_,_,rfl,rfl⟩ := observed
  rfl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
