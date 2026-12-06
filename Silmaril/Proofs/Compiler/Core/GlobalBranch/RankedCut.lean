module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.RankedCut.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Thms
import Mathlib.Tactic.FinCases

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut

open Core Core.Dynamics Skeleton WitnessSmt WitnessSmt.RankedReplay
open Core.MemoryTrace.IntSlot

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {u : Upstream} {es : List Emission} {p : Prepared c file seed base} {k : p.Skeleton u es} {t : Nat}

theorem shapeProof : k.shape = p.shape := by
  have prepared : c.prepare (SlotRun.observations p.slot p.createId p.storeId) p.first = some p.shape := by
    unfold Capture.prepare GlobalScalarInit.project
    rw [c.projection.selectedGlobal]
    simp [p.observation, Branch.prepare, p.admitted, Prepared.shape]
  exact Option.some.inj (k.prepared.symm.trans prepared)

private theorem gate (q : Checked p k t) (a b : Rank 4) : relations p q.operations t a b = true :=
  List.all_eq_true.mp (List.all_eq_true.mp q.orderAndSlot a (List.mem_finRange a)) b (List.mem_finRange b)

theorem poProof (q : Checked p k t) {a b : Rank 4} (za : a ≠ 0) (zb : b ≠ 0)
    (aa : (fixed p q.operations t).active a = true) (ab : (fixed p q.operations t).active b = true) :
    (sourceFixed p t).structural .po (sourceRow a) (sourceRow b) = (fixed p q.operations t).structural .po a b := by
  have h := gate q a b
  unfold relations at h
  simpa [za,zb,aa,ab] using (Bool.and_eq_true_iff.mp h).2

theorem slotProof (q : Checked p k t) (a b : Rank 4) : (sourceFixed p t).sameLoc (sourceRow a) (sourceRow b) = true := by
  have h := gate q a b
  unfold relations at h
  simpa [fixed, synthesize, withComputedValues] using (Bool.and_eq_true_iff.mp h).1

theorem pathProof (q : Checked p k t) (i : Rank 4) : ∃! b, b ∈ k.bindings ∧ typedPath b = path p i := by
  have checked := List.all_eq_true.mp q.occurrences i (List.mem_finRange i)
  obtain ⟨b,hb,hit⟩ := List.any_eq_true.mp checked
  have hbpath : typedPath b = path p i := by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1
  apply k.byPath
  rw [← k.proved.typedPaths, ← hbpath]
  exact List.mem_map_of_mem hb

theorem primitiveProof (q : Checked p k t) (i : Rank 4) :
    ((sourceFixed p t).event (sourceRow i)).form = formOf (q.operations.op i) := by
  have h := List.all_eq_true.mp q.primitives i (List.mem_finRange i)
  unfold primitive at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem identityProof (q : Checked p k t) (i : Rank 4) :
    ∃ b ∈ k.bindings, typedPath b = path p i ∧ b.2.aid = (site p i).2.id ∧
      b.2.identity.origin = opOrigin (q.operations.op i) := by
  have checked : occurrence p k q.operations i = true := List.all_eq_true.mp q.occurrences i (List.mem_finRange i)
  unfold occurrence at checked
  obtain ⟨b,hb,hit⟩ := List.any_eq_true.mp checked
  have h := Bool.and_eq_true_iff.mp hit
  have key := Bool.and_eq_true_iff.mp h.1
  exact ⟨b,hb,by simpa using key.1,by simpa using key.2,by simpa using h.2⟩

theorem payloadProof (q : Checked p k t) {i : Rank 4} {z : Int} {range : Mem.Concrete.IntRange z}
    (write : q.operations.op i = .write z range) : p.shape.storePayload (sourceRow i) = some z := by
  have h : primitive p q.operations t i = true := List.all_eq_true.mp q.primitives i (List.mem_finRange i)
  unfold primitive at h
  simpa [write] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

private theorem cutActive (q : Checked p k t) (i : Rank 4) :
    (fixed p q.operations t).active i = (match Branch.Row.ofIndex (sourceRow i) with
      | .yes => p.shape.body.taken p.readValues | .no => !p.shape.body.taken p.readValues | _ => true) :=
  p.shape.alternate_activity t p.readValues (sourceRow i)

def serialProof (q : Checked p k t) : SerialStructure q.operations (fixed p q.operations t) := by
  have init : (sourceFixed p t).active (sourceRow 0) = true := cutActive q 0
  let s := synthesized q.operations (fun i => (sourceFixed p t).active (sourceRow i)) t init
  exact {
    readValue := readValue p
    writeValue := q.operations.payload
    initialActive := s.initialActive
    initialRank := s.initialRank
    form := s.form
    ordinaryOrder := s.ordinaryOrder
    oneSlot := s.oneSlot
    specifiedRead := s.specifiedRead
    writeOperand := fun _ _ => ⟨rfl,rfl⟩
    scalarIndex := s.scalarIndex
    valueOperand := fun _ _ _ _ => rfl
    oneThread := s.oneThread
    exactPo := s.exactPo
    sameSlot := s.sameSlot
    noAsw := s.noAsw }

theorem serialReadsProof (q : Checked p k t) (i : Rank 4) : (serialProof q).readValue i = readValue p i := by
  unfold serialProof
  exact Eq.symm (Eq.refl _)

theorem serialWritesProof (q : Checked p k t) (i : Rank 4) : (serialProof q).writeValue i = q.operations.payload i := by
  unfold serialProof
  exact Eq.symm (Eq.refl _)

theorem cutRows (q : Checked p k t) :
    Carrier.rows (fixed p q.operations t) =
      if p.shape.body.taken p.readValues then [1,2,4] else [1,3,4] := by
  have a0 : (fixed p q.operations t).active 0 = true := cutActive q 0
  have a1 : (fixed p q.operations t).active 1 = true := cutActive q 1
  have a2 : (fixed p q.operations t).active 2 = p.shape.body.taken p.readValues := cutActive q 2
  have a3 : (fixed p q.operations t).active 3 = !p.shape.body.taken p.readValues := cutActive q 3
  have a4 : (fixed p q.operations t).active 4 = true := cutActive q 4
  unfold Carrier.rows
  change [0,1,2,3,4].filter _ = _
  cases h : p.shape.body.taken p.readValues <;> simp [a0,a1,a2,a3,a4,h]

theorem readsProof (q : Checked p k t) : (serialProof q).ReadsAgree := by
  intro i _ rd
  fin_cases i
  · cases rd
  · simp [prefixValue, Carrier.prefix, cutRows q]
    split <;> rfl
  · cases rd
  · cases rd
  · simp only [prefixValue, Carrier.prefix, cutRows q]
    change p.value = _
    have ht : p.shape.body.taken p.readValues = (p.old == c.reader.compare) := rfl
    cases h : (p.old == c.reader.compare) <;> simp only [ht,Prepared.value,h, Bool.false_eq_true, ite_false, ite_true] <;> rfl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut
