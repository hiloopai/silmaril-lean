module

public import Silmaril.Proofs.Machine.X86.SqliteVarint.Programs

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint

open Silmaril.X86.SqliteVarint
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)
open VexGhidra Monotonicity

attribute [local irreducible] ghidraLengthToVex vexToGhidraLengthPackets ghidraLengthPacketsToVex
  ghidraCodecToVex vexToGhidraCodecPackets ghidraCodecPacketsToVex

private theorem bindOK {α β} (x : α) (f : α → Except BridgeError β) :
    (Except.ok x >>= f) = f x := rfl

theorem bridge_equivalent :
    Equivalent (runs rawVex) ∧
    ∃ bs, bridges = .ok bs ∧ bs.length = 4 ∧ ∀ f ∈ bs, Equivalent (runs f) := by
  obtain ⟨lv, lg, lvgv, lgvg, cv, cg, cvgv, cgvg, a, b, c, d, e, f, g, h, eq, _⟩ :=
    bridge_monotonicity_refinement_and_mix
  have all (p s) (ready : Scoped p s) (y) :=
    eq p s layout (admitted ready).2 y
  refine ⟨fun p s hp y => (pcode_equivalent p s hp y).trans (all p s hp y).1.symm, ?_⟩
  unfold bridges
  rw [a, bindOK, b, bindOK, c, bindOK, d, bindOK, e, bindOK, f, bindOK, g, bindOK, h, bindOK]
  refine ⟨_, rfl, rfl, ?_⟩
  intro target ht p s hp y
  have exact := pcode_equivalent p s hp y
  obtain ⟨_, gv, vg, vgv, gvg⟩ := all p s hp y
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact exact.trans gv.symm
  · exact exact.trans vg.symm
  · exact exact.trans vgv.symm
  · exact exact.trans gvg.symm

end Silmaril.Proofs.Machine.X86.SqliteVarint
