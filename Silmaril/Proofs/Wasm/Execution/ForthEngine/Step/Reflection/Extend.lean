module

public import Silmaril.Wasm.Execution.ForthEngine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Wasm.Logic.Instr.Thms

/-! # Unsigned extension in the Forth stack query -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs

open Core Numerics
open SingleThreaded.Det (Head famOf)

/-- Conversions in general are profile-dependent. Extending a cell always
zero-fills the upper half and can never trap. -/
theorem extend_forced {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H}
    {f : Frame} {vs : List Val} {rest : List Admin} (i : Cell) :
    Register.Forced P host ⟨s, f, vals (vs ++ [.i32 i]) ++ .plain (.convert (.extend .unsigned)) :: rest⟩
      ⟨s, f, vals (vs ++ [.i64 (i.setWidth 64)]) ++ rest⟩ := by
  have cv (r : Except FloatTrap (BitVec 64)) :
      convertP P (.extend .unsigned) i r ↔ r = .ok (i.setWidth 64) := by
    unfold convertP
    split <;> rfl
  have h : Head P s f [.i32 i] (.plain (.convert (.extend .unsigned)))
      ⟨s, f, vals [.i64 (i.setWidth 64)]⟩ :=
    .numeric (.convert ((cv _).mpr rfl))
  refine .single ⟨?_, ?_⟩
  · simpa using Sim.Step.append_right (Sim.Step.vals_left (Core.Step.of_noHost host h.toStep) vs) rest
  · intro z step
    have fam : famOf (.plain (.convert (.extend .unsigned))) ≠ .control := by simp [famOf]
    obtain ⟨_, _, _, eq, h', rfl⟩ := SingleThreaded.inert_head_inv rfl (by simp) rfl step
    obtain ⟨rfl, rfl⟩ := Logic.Hoare.Head.split_unique fam h h' eq
    obtain ⟨_, hn, rfl⟩ := h'.fam_inv fam
    rcases Logic.Hoare.num_convert (op := .extend .unsigned) (x := i) hn with ⟨v, hv, rfl⟩ | ⟨e, he, _⟩
    · obtain rfl := Except.ok.inj ((cv _).mp hv)
      rw [vals_append]
      rfl
    · cases (cv _).mp he

end Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs
