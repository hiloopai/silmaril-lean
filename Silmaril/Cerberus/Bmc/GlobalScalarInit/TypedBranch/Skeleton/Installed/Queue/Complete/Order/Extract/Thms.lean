module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.ReturnCertificate

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract
open WitnessSmt InstalledOrder

/-- Exact installed indices, counting candidate complements and both
complete RF occurrences. -/
theorem coverage :
    families.flatten.map Prod.fst = slots ∧ slots.length = 300 ∧ slots.Pairwise (· < ·) :=
  Proofs.coverage

theorem attached : attachedOrder allRows = true := Proofs.attached

theorem admitted : ∃ s, Admits s model := Proofs.admitted

variable {s : Bodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}

theorem restrict (sat : Satisfied fs c rs) : Satisfied fs c (select rs) :=
  Proofs.restrict sat

/-- Extract all order equations from 300 positionally attached roots.
Both the table of function bodies and the completion can vary. There
is no assumption on the truth of other roots or on source activity. -/
theorem equations (a : Admits s fs) (link : attachedOrder rs = true)
    (sat : Satisfied fs c (select rs)) (p : project fs c = some u) :
    Equations u.fixed u.choices u.layers :=
  Proofs.extract a link sat p

/-- Add the one-slot order profile only at the latest-writer step. -/
theorem latest (a : Admits s fs) (link : attachedOrder rs = true)
    (sat : Satisfied fs c (select rs)) (p : project fs c = some u)
    (profile : Profile u.fixed 0) {i : Rank} (active : u.fixed.active i = true)
    (read : (u.fixed.kind i).isRead = true) :
    Cat.RC11.LatestWrite (u.fixed.env u.choices) i (u.choices.rf i) :=
  InstalledOrder.latest profile (equations a link sat p) active read

/-- Closed signature, attachment and truth from the existing full
certificate. The projection only reads fields of that interpretation. -/
theorem recorded (p : project model chosen = some u) :
    Equations u.fixed u.choices u.layers := Proofs.recorded p

theorem valuesAttached : attachedValues allRows = true :=
  Proofs.valuesAttached

theorem valueCoverage (link : attachedValues rs = true) :
    (selectValues rs).map Prod.fst = 2 :: 18 :: slots ∧
    (selectValues rs).length = 302 ∧ (2 :: 18 :: slots).Pairwise (· < ·) :=
  Proofs.valueCoverage link

theorem restrictValues (sat : Satisfied fs c rs) : Satisfied fs c (selectValues rs) :=
  Proofs.restrictValues sat

/-- The original 300 trees give exact equality for a specified
writer and the interpreted range for an unspecified writer. -/
theorem interpreted (a : Admits s fs) (link : attachedOrder rs = true)
    (sat : Satisfied fs c (select rs)) (p : project fs c = some u)
    (i : Rank) (active : u.fixed.active i = true) (rd : (u.fixed.kind i).isRead = true) :
    ScalarAgreement (s.lower.eval c .e0 .e0) (s.upper.eval c .e0 .e0)
      (u.row i).payload (u.row (u.choices.rf i)).payload :=
  Proofs.interpreted a link sat p i active rd

/-- The two signed int limit roots specialize the payload condition
to the selected value obligation of the projected witness. -/
theorem allows (a : Admits s fs) (link : attachedValues rs = true)
    (sat : Satisfied fs c (selectValues rs)) (p : project fs c = some u)
    (i : Rank) (active : u.fixed.active i = true) (rd : (u.fixed.kind i).isRead = true) :
    u.fixed.value.Allows i (u.choices.rf i) :=
  Proofs.allows a link sat p i active rd

/-- Add the one-slot profile to obtain finite script satisfaction
for the same interpretation’s selectors and clocks. -/
theorem holds (a : Admits s fs) (link : attachedValues rs = true)
    (sat : Satisfied fs c (selectValues rs)) (p : project fs c = some u)
    (profile : Profile u.fixed 0) : (script u.fixed).Holds (encode u.choices) :=
  Proofs.holds a link sat p profile

variable {d : SiteBodies}

theorem profileAttached : attachedProfile allRows = true :=
  Proofs.profileAttached

theorem profileAdmitted : ∃ s d, ProfileAdmits s d model :=
  Proofs.profileAdmitted

/-- Strictly ordered combined support and the standalone structural count. -/
theorem profileCoverage (link : attachedProfile rs = true) :
    (selectProfile rs).map Prod.fst = profileSlots ∧ profileSlots.Pairwise (· < ·) ∧
    (selectProfile rs).length = 476 ∧ (selectSites rs).length = 188 :=
  Proofs.profileCoverage link

theorem restrictProfile (sat : Satisfied fs c rs) : Satisfied fs c (selectProfile rs) :=
  Proofs.restrictProfile sat

theorem supports (sat : Satisfied fs c (selectProfile rs)) :
    Satisfied fs c (selectSites rs) ∧ Satisfied fs c (selectValues rs) :=
  Proofs.supports sat

/-- The 188 structural occurrences alone force the active one-slot
profile and its common inclusive span. No RF or order laws are assumed. -/
theorem structureOf (a : ProfileAdmits s d fs) (link : attachedSites rs = true)
    (sat : Satisfied fs c (selectSites rs)) (p : project fs c = some u) :
    Profile u.fixed 0 ∧ Geometry s d c u :=
  Proofs.structureOf a link sat p

/-- From the 476 ordered occurrences for a single interpretation,
derive the profile, order equations, latest sources and finite script. -/
theorem transport (a : ProfileAdmits s d fs) (link : attachedProfile rs = true)
    (sat : Satisfied fs c (selectProfile rs)) (p : project fs c = some u) :
    Profile u.fixed 0 ∧ Equations u.fixed u.choices u.layers ∧
    (∀ i, u.fixed.active i = true → (u.fixed.kind i).isRead = true →
      Cat.RC11.LatestWrite (u.fixed.env u.choices) i (u.choices.rf i)) ∧
    (script u.fixed).Holds (encode u.choices) :=
  Proofs.transport a link sat p

theorem operandsAttached : attachedOperands allRows = true :=
  Proofs.operandsAttached

theorem operandsAdmitted : ∃ s d v, OperandAdmits s d v model :=
  Proofs.operandsAdmitted

theorem operandCoverage (link : attachedOperands rs = true) :
    (selectOperands rs).map Prod.fst = operandSlots ∧ operandSlots.Pairwise (· < ·) ∧
    (selectOperands rs).length = 487 :=
  Proofs.operandCoverage link

theorem restrictOperands (sat : Satisfied fs c rs) : Satisfied fs c (selectOperands rs) :=
  Proofs.restrictOperands sat

theorem operandSupports (link : attachedOperands rs = true)
    (sat : Satisfied fs c (selectOperands rs)) :
    Satisfied fs c (selectProfile rs) ∧ Satisfied fs c operandRows :=
  Proofs.operandSupports link sat

/-- Once a specified argument has been fetched in range, the conversion
is independent of the signedness bit and both adjustment candidates. -/
theorem Conversion.inRange {k : Conversion} {arg : Term .lint} {z : Int} (bit : Term .bool)
    (spec : arg.eval c .e0 .e0 = .specified z) (num : k.n.eval c .e0 .e0 = z)
    (lo : s.lower.eval c .e0 .e0 ≤ z) (hi : z ≤ s.upper.eval c .e0 .e0) :
    (k.term s bit arg).eval c .e0 .e0 = .specified z :=
  Proofs.inRange bit spec num lo hi

/-- Seven unconditional payload equations and the specified active
values and sources for either interpreted flag. No comparison premise. -/
theorem operands {v : OperandBodies} (a : OperandAdmits s d v fs) (link : attachedOperands rs = true)
    (sat : Satisfied fs c (selectOperands rs)) (p : project fs c = some u) :
    PayloadEquations s d v c u ∧ ReaderValues u (d.branch.eval c .e0 .e0) :=
  Proofs.operands a link sat p

/-- The two primitive load bindings themselves, before any comparison
or return conversion. -/
theorem primitiveLoads {v : OperandBodies} (eq : PayloadEquations s d v c u)
    (reads : ReaderValues u (d.branch.eval c .e0 .e0)) :
    v.first.eval c .e0 .e0 = .specified 18 ∧
    v.last.eval c .e0 .e0 = .specified (if d.branch.eval c .e0 .e0 then 23 else 31) :=
  ⟨eq.first.symm.trans reads.guardRead,eq.last.symm.trans reads.reload⟩

theorem decisionAttached : attachedDecision allRows = true :=
  Proofs.decisionAttached

theorem decisionAdmitted : ∃ s d v w, DecisionAdmits s d v w model :=
  Proofs.decisionAdmitted

theorem decisionCoverage (link : attachedDecision rs = true) :
    (selectDecision rs).map Prod.fst = decisionSlots ∧ decisionSlots.Pairwise (· < ·) ∧
    (selectDecision rs).length = 494 :=
  Proofs.decisionCoverage link

theorem restrictDecision (sat : Satisfied fs c rs) : Satisfied fs c (selectDecision rs) :=
  Proofs.restrictDecision sat

theorem decisionSupports (link : attachedDecision rs = true)
    (sat : Satisfied fs c (selectDecision rs)) :
    Satisfied fs c (selectOperands rs) ∧ Satisfied fs c decisionRows :=
  Proofs.decisionSupports link sat

/-- Original 487 plus seven comparison rows. The guard read, both
comparisons, the flag and the reload are conclusions on the same view. -/
theorem decision {v : OperandBodies} {w : DecisionBodies} (a : DecisionAdmits s d v w fs)
    (link : attachedDecision rs = true) (sat : Satisfied fs c (selectDecision rs))
    (p : project fs c = some u) : PayloadEquations s d v c u ∧ Decided d v w c u :=
  Proofs.decision a link sat p

theorem Decided.selected {v : OperandBodies} {w : DecisionBodies} (h : Decided d v w c u) :
    u.fixed.active 4 = false ∧ u.fixed.active 5 = true ∧ u.choices.rf 6 = 5 ∧
    (u.row 6).payload = .specified 31 :=
  ⟨h.reads.active 4,h.reads.active 5,h.reads.reloadSource,h.reads.reload⟩

theorem returnAttached : attachedReturn allRows = true :=
  Proofs.returnAttached

theorem returnAdmitted : ∃ s d v w b, ReturnAdmits s d v w b model :=
  Proofs.returnAdmitted

theorem returnCoverage (link : attachedReturn rs = true) :
    (selectReturn rs).map Prod.fst = returnSlots ∧ returnSlots.Pairwise (· < ·) ∧
    (selectReturn rs).length = 497 :=
  Proofs.returnCoverage link

theorem restrictReturn (sat : Satisfied fs c rs) : Satisfied fs c (selectReturn rs) :=
  Proofs.restrictReturn sat

theorem returnSupports (link : attachedReturn rs = true)
    (sat : Satisfied fs c (selectReturn rs)) :
    Satisfied fs c (selectDecision rs) ∧ Satisfied fs c returnRows :=
  Proofs.returnSupports link sat

variable {v : OperandBodies} {w : DecisionBodies} {b : ReturnBodies}

/-- The three return rows transport any specified in-range last load. -/
theorem returnOfLoad (a : ReturnAdmits s d v w b fs) (sat : Satisfied fs c returnRows)
    {z : Int} (load : v.last.eval c .e0 .e0 = .specified z)
    (lo : s.lower.eval c .e0 .e0 ≤ z) (hi : z ≤ s.upper.eval c .e0 .e0) :
    b.arg.eval c .e0 .e0 = v.last.eval c .e0 .e0 ∧ b.conv.n.eval c .e0 .e0 = z ∧
    b.result.eval c .e0 .e0 = v.last.eval c .e0 .e0 ∧
    Packet.value fs c .lint (.atom resultName) = some (.specified z) :=
  Proofs.returnOfLoad a sat load lo hi

/-- All 497 occurrences together derive the specified reload, its source
and the value of the exact nullary installed return symbol. -/
theorem namedReturn (a : ReturnAdmits s d v w b fs) (link : attachedReturn rs = true)
    (sat : Satisfied fs c (selectReturn rs)) (p : project fs c = some u) :
    PayloadEquations s d v c u ∧ Decided d v w c u ∧ Returned v b fs c :=
  Proofs.namedReturn a link sat p

/-- Whenever the larger readout succeeds, its final field is this lookup. -/
theorem Returned.sampleResult (h : Returned v b fs c) {x : Sample}
    (observed : sample fs c = some x) : x.result = .specified 31 :=
  Proofs.sampleResult h observed

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract
