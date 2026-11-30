module

import Silmaril.Semantics.FunctionBag.Thms

/-! Two sibling bags with one exact cross-owner call and one open clock port. -/

namespace Silmaril.Semantics.FunctionBag.Example

private inductive ABI where
  | word | wide
  deriving DecidableEq

private inductive Effect where
  | read | write | clock
  deriving DecidableEq

private def entry : FunctionId := ⟨0, 0⟩
private def helper : FunctionId := ⟨1, 0⟩

private def callHelper : Import ABI Effect :=
  ⟨⟨"helper-call", (entry, 0), some helper⟩, "helper", .word, [.read, .write]⟩

private def askClock : Import ABI Effect :=
  ⟨⟨"clock-call", (helper, 1), none⟩, "clock", .word, [.clock]⟩

private def enter : Export ABI Effect :=
  ⟨⟨"entry", entry, none⟩, "entry", .word, [.read, .write, .clock]⟩

private def enterAlias : Export ABI Effect :=
  { enter with cut := ⟨"entry-alias", entry, none⟩, symbol := "entry_alias" }

private def offerHelper : Export ABI Effect :=
  ⟨⟨"from-entry", helper, some (entry, 0)⟩, "helper", .word, [.write]⟩

private def left : Shape ABI Effect :=
  ⟨[entry], [], [callHelper], [enter, enterAlias], [.read, .write, .clock]⟩

private def right : Shape ABI Effect :=
  ⟨[helper], [], [askClock], [offerHelper], [.write, .clock]⟩

private def siblings := left.append right
private def binding : Binding ABI Effect := ⟨callHelper, offerHelper⟩

private def placement (f : FunctionId) : Nat := 16 * f.owner

private def policy : LinkPolicy ABI Effect (FunctionId → Nat) where
  permits b := b.wire.caller.owner = 0 ∧ b.wire.target.owner = 1
  placed addr bindings :=
    ∀ b ∈ bindings, addr b.wire.caller + 8 ≤ addr b.wire.target

private theorem siblings_valid : siblings.Valid := by decide

private def linked : LinkWitness siblings policy where
  bindings := [binding]
  placement := placement
  checked := by decide
  permits b h := by
    have same : b = binding := List.mem_singleton.mp h
    subst b
    change binding.wire.caller.owner = 0 ∧ binding.wire.target.owner = 1
    decide
  placed := by
    change ∀ b ∈ [binding], placement b.wire.caller + 8 ≤ placement b.wire.target
    decide

example : left.Valid ∧ right.Valid := by decide

example : linked.flatten.Valid := linked.flatten_valid siblings_valid

example :
    linked.flatten.imports = [askClock] ∧
    linked.flatten.exports = [enter, enterAlias] ∧
    linked.flatten.wires = [⟨entry, 0, helper⟩] ∧
    linked.flatten.effects = siblings.effects := by decide

-- Duplicate resolutions are rejected even when each binding would be compatible.
example : ¬ planValid siblings [binding, binding] := by decide

example :
    let widened := { offerHelper with abi := ABI.wide }
    ¬ planValid { siblings with exports := [enter, enterAlias, widened] } [⟨callHelper, widened⟩] :=
  by decide

example :
    let openHelper := { callHelper with cut := { callHelper.cut with target := none } }
    ¬ planValid { siblings with imports := [openHelper, askClock] } [⟨openHelper, offerHelper⟩] :=
  by decide

private inductive Assembly where
  | increment | double

private def assembly : Bag siblings Assembly Unit where
  body f := if f.val = entry then .increment else .double
  residual := [()]

example : (linked.flattenBag assembly).residual = [()] := rfl

private def assemblyStep (body : Assembly) (x : Nat) (trace : List Effect)
    (move : Transfer) (after : Nat) : Prop :=
  match body with
  | .increment => trace = [.read] ∧ move = .openPort "helper-call" ∧ after = x + 1
  | .double => trace = [.write] ∧ move = .openPort "clock-call" ∧ after = 2 * x

private def source : Step Nat Effect := linked.wiredStep (assembly.step assemblyStep)

private def rename : Renaming := ⟨id, ("ir." ++ ·)⟩
private def irShape := rename.shape linked.flatten
private def matching := rename.matchShape linked.flatten

private structure Instruction where
  factor : Nat
  offset : Nat
  effect : Effect
  exit : Transfer

private def ir : Bag irShape Instruction Unit where
  body f :=
    if f.val = entry then ⟨1, 2, .read, .internal 0 helper⟩
    else ⟨2, 0, .write, .openPort "ir.clock-call"⟩
  residual := []

private def irStep (body : Instruction) (x : Nat) (trace : List Effect)
    (move : Transfer) (after : Nat) : Prop :=
  trace = [body.effect] ∧ move = body.exit ∧ after = body.factor * x + body.offset

private def target := ir.step irStep

private def reachable (f : FunctionId) (_ : Nat) := f = entry ∨ f = helper
private def scaled (s t : Nat) := t = 2 * s

private theorem entry_step {x trace move after} :
    source entry x trace move after ↔
      trace = [.read] ∧ move = .internal 0 helper ∧ after = x + 1 := by
  change (∃ original, (∃ _ : entry ∈ siblings.members,
    assemblyStep (if entry = entry then .increment else .double) x trace original after) ∧
    linked.dispatch original = move) ↔ _
  have member : entry ∈ siblings.members := by decide
  constructor
  · rintro ⟨_, ⟨_, h⟩, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := by simpa [assemblyStep] using h
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨.openPort "helper-call", ⟨member, by simp [assemblyStep]⟩, rfl⟩

private theorem helper_step {x trace move after} :
    source helper x trace move after ↔
      trace = [.write] ∧ move = .openPort "clock-call" ∧ after = 2 * x := by
  change (∃ original, (∃ _ : helper ∈ siblings.members,
    assemblyStep (if helper = entry then .increment else .double) x trace original after) ∧
    linked.dispatch original = move) ↔ _
  have different : helper ≠ entry := by decide
  have member : helper ∈ siblings.members := by decide
  constructor
  · rintro ⟨_, ⟨_, h⟩, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := by simpa [different, assemblyStep] using h
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨.openPort "clock-call", ⟨member, by simp [different, assemblyStep]⟩, rfl⟩

private theorem validation : Validation matching source target reachable scaled where
  covered := by
    intro f x trace move after hr hs
    rcases hr with rfl | rfl
    · obtain ⟨rfl, rfl, _⟩ := entry_step.mp hs
      decide
    · obtain ⟨rfl, rfl, _⟩ := helper_step.mp hs
      decide
  handoff := by
    intro f x trace site callee after hr hs
    rcases hr with rfl | rfl
    · have same := (entry_step.mp hs).2.1
      cases same
      exact Or.inr rfl
    · cases (helper_step.mp hs).2.1
  pointwise := by
    intro f x y trace move after hr hrel hs
    have hscaled : y = 2 * x := hrel
    rcases hr with rfl | rfl
    · obtain ⟨rfl, rfl, rfl⟩ := entry_step.mp hs
      have member : entry ∈ irShape.members := by decide
      refine ⟨y + 2, ⟨member, ?_⟩, ?_⟩
      · change irStep ⟨1, 2, .read, .internal 0 helper⟩ y [.read] (.internal 0 helper) (y + 2)
        simp [irStep]
      · change y + 2 = 2 * (x + 1)
        omega
    · obtain ⟨rfl, rfl, rfl⟩ := helper_step.mp hs
      have member : helper ∈ irShape.members := by decide
      refine ⟨2 * y, ⟨member, ?_⟩, ?_⟩
      · change irStep ⟨2, 0, .write, .openPort "ir.clock-call"⟩
          y [.write] (.openPort "ir.clock-call") (2 * y)
        simp [irStep]
      · change 2 * y = 2 * (2 * x)
        omega

private theorem source_run (x : Nat) :
    Run source entry x [.read, .write] (some "clock-call") (2 * (x + 1)) :=
  .internal (entry_step.mpr ⟨rfl, rfl, rfl⟩) (.openPort (helper_step.mpr ⟨rfl, rfl, rfl⟩))

/-- The two-effect trace reaches the renamed open clock port with a scaled result. -/
theorem reaches_clock (x : Nat) :
    Run (Step.Within irShape target) entry (2 * x)
      [.read, .write] (some "ir.clock-call") (4 * (x + 1)) := by
  obtain ⟨finish, run, hrel, _, _⟩ :=
    validation.lift matching (source_run x) (Or.inl rfl) (other := 2 * x) rfl
  have equal : finish = 4 * (x + 1) := by
    change finish = 2 * (2 * (x + 1)) at hrel
    omega
  exact equal ▸ run

end Silmaril.Semantics.FunctionBag.Example
