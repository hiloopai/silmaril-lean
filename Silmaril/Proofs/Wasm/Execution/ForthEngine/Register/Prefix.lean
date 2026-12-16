module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
public import Silmaril.Wasm.Logic.Instr.Thms
public import Silmaril.Wasm.Execution.Core.Inversion.Thms

/-! # Invert just the provider-independent part of a Core execution -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
open Core
open SingleThreaded.Det (Head famOf)
open Logic.Hoare (ProfileFree inert_of_fam)

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H} {c d e : Config H}

theorem steps (h : Forced P host c d) : Steps P host c d := by
  induction h with
  | refl => exact .refl
  | tail _ last ih => exact ih.tail last.1

theorem reaches (h : Forced P host c d) (quiet : ∀ z, ¬Step P host e z) :
    Steps P host c e ↔ Steps P host d e := by
  refine ⟨?_, (steps h).trans⟩
  induction h with
  | refl => exact id
  | tail _ last ih =>
    intro run
    rcases Relation.ReflTransGen.cases_head (ih run) with rfl | ⟨z, step, rest⟩
    · exact (quiet _ last.1).elim
    · exact last.2 z step ▸ rest

theorem ends (h : Forced P host c d) (done : ∀ z, ¬Step P host d z)
    (quiet : ∀ z, ¬Step P host e z) : Steps P host c e ↔ e = d := by
  rw [reaches h quiet]
  constructor
  · intro run
    rcases Relation.ReflTransGen.cases_head run with rfl | ⟨_, step, _⟩
    · rfl
    · exact (done _ step).elim
  · rintro rfl
    exact .refl

variable {s t : Store H} {f g : Frame} {vs args : List Val} {i : Instr} {is rest : List Admin}

/-- The generic head inversion handles a stack prefix and any continuation. -/
theorem head (fam : famOf (.plain i) ≠ .control) (pf : ProfileFree i)
    (h : Head P s f args (.plain i) ⟨t, g, is⟩) :
    Forced P host ⟨s, f, vals (vs ++ args) ++ .plain i :: rest⟩ ⟨t, g, vals vs ++ is ++ rest⟩ := by
  refine .single ⟨?_, ?_⟩
  · have step := Step.of_noHost host h.toStep
    simpa using Sim.Step.append_right (Sim.Step.vals_left step vs) rest
  · intro z step
    have inert := inert_of_fam fam
    obtain ⟨us, xs, next, eq, h', rfl⟩ := SingleThreaded.inert_head_inv inert.1 inert.2.1 inert.2.2 step
    obtain ⟨rfl, _, rfl⟩ := Logic.Hoare.Head.unique fam pf h h' eq
    rfl

theorem indirect (ty : TypeIdx) :
    Forced P host ⟨s, f, vals vs ++ .plain (.callIndirect ⟨0⟩ ty) :: rest⟩
      ⟨s, f, vals vs ++ [.plain (.tableGet ⟨0⟩), .plain (.refCast ⟨true, .typeIdx ty⟩),
        .plain (.callRef ty)] ++ rest⟩ := by
  refine .single ⟨?_, ?_⟩
  · simpa using Sim.Step.append_right (Sim.Step.vals_left (Step.callIndirect
      (P := P) (host := host) (s := s) (f := f) (x := ⟨0⟩) (y := ty)) vs) rest
  · intro z step
    simpa using step.callIndirect_vals_inv_seq

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
