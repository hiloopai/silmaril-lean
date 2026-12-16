module

import Silmaril.SSA.ControlFlow.Hoare.Thms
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

open Silmaril.X86 (Word MState)
open Silmaril.Semantics.Region
open Silmaril.Logic.Hoare.Fragment

private def atPC (s : MState) (pc : Word) : MState := { s with core.rip := pc }

-- Execute ENDBR64 and the backward relative JMP. No state component
-- other than RIP changes. In particular the second fetch uses the same memory.
private theorem tail_path (ret : Word) (s : MState) (loaded : tailRow.code.LoadedIn s.memory) :
    FirstExit (system ret) tailRow.Support (atPC s 0x1160) [] (atPC s 0x10e0) := by
  have fetch := @Silmaril.X86.Decompile.Region.decode?_fetch _ _ _ _ tail_certified.2.1 loaded
  have first := fetch (d := ⟨0x1160, .endbr64, 4⟩) (by decide)
  have second := fetch (d := ⟨0x1164, .jmp 0xffffff77, 5⟩) (by decide)
  have one : (system ret).step (atPC s 0x1160) [] (atPC s 0x1164) := by
    refine ⟨rfl, ?_⟩
    unfold Silmaril.X86.Ext.step
    rw [show Silmaril.X86.Ext.fetch (atPC s 0x1160).memory (atPC s 0x1160).core.rip.toNat =
      .decoded .endbr64 4 from first]
    rfl
  have two : (system ret).step (atPC s 0x1164) [] (atPC s 0x10e0) := by
    refine ⟨rfl, ?_⟩
    unfold Silmaril.X86.Ext.step
    rw [show Silmaril.X86.Ext.fetch (atPC s 0x1164).memory (atPC s 0x1164).core.rip.toNat =
      .decoded (.jmp 0xffffff77) 5 from second]
    have addr : 0x1164#64 + 5#64 + (0xffffff77#32).signExtend 64 = 0x10e0#64 := by decide +kernel
    exact congrArg (fun pc => Silmaril.X86.Ext.Outcome.retired (atPC s pc)) addr
  exact .step (tail_certified.2.2.2.1) one
    (.leave (by change 0x1164 ∈ [0x1160, 0x1164]; decide) two
      (by change 0x10e0 ∉ [0x1160, 0x1164]; decide))

-- The fetch premise has a witness consisting of executable memory
-- for the exact certified bytes.
example : tailRow.code.LoadedIn tailRow.code.load :=
  tailRow.code.loadedIn_load tail_certified.2.2.2.2.1

private def tailWindow (ret : Word) : Window MState Nat Empty Silmaril.X86.Ext.Outcome (Unit ⊕ MState) where
  system := system ret
  support := tailRow.Support
  normal _ _ t := .returned (.inr t)
  halted _ _ _ := .trap

private abbrev P := Kernel.program (fun A : Type => A) MState

private def tailFragment (ret : Word) : P.Code MState Unit :=
  (tailWindow ret).fragment (F := fun A : Type => A) (fun s : MState => ⟨atPC s 0x1160, tail_certified.2.2.2.1⟩)

private theorem tail_done (ret : Word) (s : MState) (loaded : tailRow.code.LoadedIn s.memory) :
    (tailFragment ret).run s = Behavior.done (.inr (atPC s 0x10e0)) :=
  Window.done_of_exit (tailWindow ret) (ControlFlow.deterministic ret) _ (tail_path ret s loaded) rfl

-- The direct transfer escapes with the whole machine state. It never
-- enters an arbitrary sequel, including one which always traps.
private theorem total_tail (ret : Word) (Y : Type) (next : P.Code Unit Y) :
    Silmaril.Logic.Hoare.Typed.TotalCorrectness (Kernel.semantics (fun A : Type => A) MState).logic
      {s | tailRow.code.LoadedIn s.memory} (Algebra.seq (tailFragment ret) next)
      (fun s => {Sum.inr (atPC s 0x10e0)}) := by
  rw [Interpretation.total_iff]
  intro s loaded
  change (((tailFragment ret).run s).andThen next.run).all False False _
  rw [Behavior.all_andThen, tail_done ret s loaded, Behavior.all_done]
  rfl

-- Existing dominance certificates work unchanged, including inactive
-- vertices. Nothing in the structural parser asserts this certificate.
open Silmaril.Automata.Graph.RegionTree

example {Seg} {g : Silmaril.Machine.Graph.Digraph} {policy : ExitPolicy g}
    {r : TreeRow Nat Seg Nat} (cert : Witness g policy r) :
    RegionParser.Parses (flat g policy) (RegionParser.parse (flat g policy) r) :=
  RegionParser.parses_lift _ _ (witness_cover cert).source_closed
    (witness_unique_labels cert) (witness_cover cert)

#print axioms total_tail

end ControlFlowExplorer
