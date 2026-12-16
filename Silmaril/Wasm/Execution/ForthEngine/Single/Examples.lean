module

import Silmaril.Wasm.Execution.ForthEngine.Single.Thms

/-! Specializations of the installed-call theorem. -/

namespace Silmaril.Wasm.Execution.ForthEngine.Single

open Core Numerics SingleThreaded.Det

private def engine (m : ModuleInst) (base ma : Nat) (ws : Words.Table) : Engine :=
  ⟨.growing, ws, false, some 1, m, base, ma⟩

private def afterEnter {W : Type} (world : W) : State W :=
  ⟨{ code := [(Op.builtin.tag, 0)] }, 1, true, world⟩

variable {H : Type} {s : Store H} {m : ModuleInst} {base ma : Nat}

-- With no imports, an installed builtin call returns unavailable without
-- modifying the logical machine. No premise on provider calls is needed.
example {o : GrowKind → Nat → Nat → Nat → Bool}
    (old : Rep (engine m base ma []) (fun _ => ()) (fun _ => True) (afterEnter ()) s) :
    ∃ t, Session.Engine.invoked (.deterministic o) noHost base s .step t (.values [.i32 (-8)]) ∧
      Rep (engine m base ma []) (fun _ => ()) (fun _ => True) (afterEnter ()) t := by
  have both := empty_invocation (o := o) (.inl rfl) (e := engine m base ma [])
    (show Bounds.growing.valid by unfold Bounds.valid Bounds.growing; simp) rfl old
  have eq : Machine.step (engine m base ma []).bounds
      ((engine m base ma []).env (.deterministic o) (afterEnter ()) false) (afterEnter ()).vm =
      ((afterEnter ()).vm, .unavailable) := by rfl
  rw [eq] at both
  obtain ⟨t, run⟩ := both.1
  exact ⟨t, run, (both.2 _ _ run).2⟩

private def words : Words.Table := [⟨"tick", "counter", "tick", ⟨0, 0⟩⟩]

-- The tag address and the counter survive an exception. The interpreter
-- has not advanced the PC. The premise is about the imported word alone.
example {P : Profile} {view : Store H → Nat} {inv : Store H → Prop}
    {provider : Machine.Provider Nat Nat} {n addr : Nat}
    (ct : Contract P noHost (engine m base ma words) view inv provider)
    (old : Rep (engine m base ma words) view inv (afterEnter n) s)
    (tick : provider n 0 [] (n + 1) (.thrown addr)) :
    ∃ t, Session.Engine.invoked P noHost base s .step t (.throw addr) ∧
      Rep (engine m base ma words) view inv (afterEnter (n + 1)) t := by
  have both := exact_basic (.inl rfl) (e := engine m base ma words)
    (show Bounds.growing.valid by unfold Bounds.valid Bounds.growing; simp) ct
  apply both.forward old
  exact ⟨false, rfl, .thrown addr, .thrown (req := ⟨0, [], 0, []⟩) tick, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Single
