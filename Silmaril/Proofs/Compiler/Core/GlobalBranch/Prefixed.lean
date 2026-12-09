module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Defs
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms
import Silmaril.Compiler.Core.Verified.StrongSequence.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed

open Core Core.Dynamics Core.MemoryTrace Core.MemoryTrace.IntSlot
open Silmaril.Compile.Core.Verified.StrongSequence

variable {p : TypedProfile.FileProjection}

theorem suffixRowsProof (q : Selected p) : q.node.rightRows = ReaderRows q.suffix := by
  apply Option.some.inj
  rw [← q.node.rightSites, ← q.suffixSource]
  exact q.suffix.sites_eq

theorem sourceRowsProof (q : Selected p) : sites 129 [] q.source = some q.rows := by
  rw [q.node.sourceSites, q.prefixRows, suffixRowsProof]
  rfl

theorem rawRowsProof (q : Selected p) : sites 129 [] q.node.raw = some q.rows := by
  change sites 129 [] (.mk q.node.ann (.sseq q.node.pat q.node.rawLeft q.node.rawRight)) = _
  rw [q.node.rawSites, q.prefixRows, suffixRowsProof]
  rfl

theorem stackProof (q : Selected p) :
    q.stack = [.procedureReturn (Map.ofList (saves q.node.rawRight).reverse)] := by
  simp [Selected.stack, Checked.raw, saves, q.noPrefixLabels]

theorem matchedProof (q : Selected p) : matchPattern q.node.pat .unit = some [] := by
  have h := q.discard
  unfold discardUnit at h
  split at h
  · simp_all [matchPattern]
  · contradiction

/-- The exact hand-off expected from a separately checked typed leaf proof. -/
theorem handoffProof (q : Selected p) {file : Program} {labels : Labels} {id addr old : Int}
    {env : Env} {m mid : Mem.Concrete.State} (fits : Mem.Concrete.IntRange q.value)
    (before : Mem.Concrete.InitializedInt.Holds m id addr old)
    (after : Mem.Concrete.InitializedInt.Holds mid id addr q.value)
    (leaf : LinkedStep file labels id addr (.write q.value fits) old
      ⟨.effectExpr q.node.rawLeft env,.strongBind q.node.pat q.node.rawRight env :: q.stack,m⟩
      ⟨.value .unit,.strongBind q.node.pat q.node.rawRight env :: q.stack,mid⟩) :
    RoutedPlan file labels id addr (q.entry env m) old [.write q.value fits] (q.suffixEntry env mid) := by
  have l : LocatedPlan file labels id addr q.node.leftRows q.node.leftRows [.write q.value fits]
      ⟨.effectExpr q.node.rawLeft env,.strongBind q.node.pat q.node.rawRight env :: q.stack,m⟩ old
      ⟨.value .unit,.strongBind q.node.pat q.node.rawRight env :: q.stack,mid⟩ :=
    ⟨.refl _,by rw [q.prefixRows]; rfl,.cons before leaf (.nil after)⟩
  have r : LocatedPlan file labels id addr q.node.rightRows [] []
      (q.suffixEntry env mid) q.value (q.suffixEntry env mid) :=
    ⟨List.nil_sublist _,rfl,.nil after⟩
  exact (q.node.compose (matchedProof q) l r).runs

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed
