module

import Silmaril.Machine.Region.X86.ControlFlow.Thms
import Silmaril.Automata.Graph.RegionTree.Thms
import Silmaril.Elf.Staged.Pinned.HelloGcc.Regions.Thms

/-! External integration checks. Keep the ELF corpus and the dominator
implementation outside the SSA and machine imports. -/

namespace ControlFlowExplorer
open Silmaril.SSA.ControlFlow
open Silmaril.Semantics.Region.Tree
open Silmaril.Machine.Region.X86
open Silmaril.Elf.Staged.Pinned.HelloGcc.Regions

-- The two rows have just two active instructions each. The second
-- instruction is proposed as a child of the entry.
private def proposed (r : CFG.Row) (h : r.Valid) :
    TreeRow (RegionParser.Vertex r) Nat Nat :=
  RegionParser.decorate r (CFG.flat_entry h)
    (fun v => if v.val = r.entry then none else some ⟨r.entry, CFG.flat_entry h⟩) Subtype.val

private theorem parse_row (r : CFG.Row) (h : r.Valid) :
    RegionParser.Parses r (RegionParser.parse r (proposed r h)) :=
  RegionParser.parses_decorate r h (CFG.flat_source_closed h) (CFG.flat_entry h) _ _

example : RegionParser.Parses compareRow (RegionParser.parse compareRow
    (proposed compareRow compare_certified.2)) := parse_row _ _

example : RegionParser.Parses tailRow (RegionParser.parse tailRow
    (proposed tailRow tail_certified.2)) := parse_row _ _

-- Reconstructing a plausible incomplete graph cannot grant validity.
example {V Seg} (t : SegCFG V Seg Nat) : ¬ RegionParser.Parses missingFallthrough t := by
  exact fun h => (by decide +kernel : ¬ missingFallthrough.Valid) h.1

-- The stack, not the RET bytes, supplies this indirect target.
private def ret : CFG.Row := ⟨⟨0, [0xc3]⟩, 1, [⟨0, .ret, 1⟩], 0, [], []⟩
example : ¬ ret.Valid := by decide +kernel
example : instructionTargets ⟨0, .ret, 1⟩ = .top := rfl

-- Existing dominance certificates work unchanged, including inactive
-- vertices. Nothing in the structural parser asserts this certificate.
open Silmaril.Automata.Graph.RegionTree

example {Seg} {g : Silmaril.Machine.Graph.Digraph} {policy : ExitPolicy g}
    {r : TreeRow Nat Seg Nat} (cert : Witness g policy r) :
    RegionParser.Parses (flat g policy) (RegionParser.parse (flat g policy) r) :=
  RegionParser.parses_lift _ _ (witness_cover cert).source_closed
    (witness_unique_labels cert) (witness_cover cert)

end ControlFlowExplorer
