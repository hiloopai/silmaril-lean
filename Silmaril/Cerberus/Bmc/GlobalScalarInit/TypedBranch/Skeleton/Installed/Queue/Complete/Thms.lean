module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Packet
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Arrays
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Certificate

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete
open Silmaril.Logic.Smt Relations

/-- Array operations are over Int, including keys outside every stored support. -/
theorem store_select (a : Cells) (i j : Int) (v : Base) :
    (a.store i v).select j = if i = j then v else a.select j :=
  Proofs.store_select a i j v

theorem array_extensional (a b : Cells) : a.equal b = true ↔ a.select = b.select :=
  Proofs.extensional a b

theorem loaded_extensional (a b : Loaded Cells) :
    arrayEqual a b = true ↔ arrayMeaning a = arrayMeaning b :=
  Proofs.arrays a b

theorem payload_extensional (a b : Payload) :
    a.equal b = true ↔ a.meaning = b.meaning :=
  Proofs.payload a b

/-- The evaluator's equality reflects semantic equality at every
supported sort. All admitted unary operations respect that equality. -/
theorem equality (s : Ty) (a b : s.Val) : s.equal a b = true ↔ Equivalent s a b :=
  Proofs.equality s a b

theorem congruent {s t : Ty} (op : Unary s t) (a b : s.Val) (h : Equivalent s a b) :
    Equivalent t (op.act a) (op.act b) := Proofs.congruent op a b h

/-- Successful checks give actual typed terms and their denotations. -/
theorem sound {fs : Table} {c : Extension} {rs : Rows} (h : verify fs c rs = true) :
    Satisfied fs c rs := Proofs.sound h

/-- All displayed definitions including mod0, under all arguments of
each declared domain. The unprinted SC binding occurs once in printed.
The remaining absent constants are appended only after decoding. -/
theorem display :
    displayRows.map Prod.fst = List.range 138 ∧ interpret displayRows = some printed ∧
    inventoryOK model = true ∧ Preserves model displayRows :=
  ⟨Proofs.display_order,Proofs.interpreted,Proofs.inventory,Proofs.retained⟩

/-- Earlier lookup, typed terms and hence their denotations under
the unchanged completion are preserved, including embedded call bodies. -/
theorem conservative :
    Extends extended model ∧ ∀ r ∈ combined, resolve model r.2 = formula extended r.2 :=
  ⟨Proofs.extends_prior,Proofs.old⟩

theorem prior_evaluation (r : Nat × SE) (h : r ∈ combined) (c : Extension) :
    (resolve model r.2).map (fun e => e.eval c .e0 .e0) =
    (formula extended r.2).map (fun e => e.eval c .e0 .e0) := by
  rw [conservative.2 r h]

/-- A single closed certificate for every original position, including
repeated syntax. It concerns the reified trees of this one installed queue. -/
theorem certified :
    interpret displayRows = some printed ∧ inventoryOK model = true ∧
    allRows.map Prod.fst = List.range 1714 ∧ Satisfied model chosen allRows ∧
    Truth (allRows.map Prod.snd) :=
  ⟨Proofs.interpreted,Proofs.inventory,Proofs.order,Proofs.full,Proofs.lookup⟩

/-- Conditional transport to parsed streams. Reading the files and
checking this premise on their bytes are executable packet tests. -/
theorem linked {ins gen ds : List SE} (h : attached ins gen ds = true) :
    ins = allRows.map Prod.snd ∧ ds = displayRows.map Prod.snd ∧ Ordered ins gen ds ∧ Truth ins :=
  Proofs.transport h

/-- Value projection, with active loaded payloads, both ordered pair
bits and the printed return. No identity claim about native AST handles. -/
theorem observations : sample model chosen = some expected := Proofs.readout

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete
