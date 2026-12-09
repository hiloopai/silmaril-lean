module

public import Mathlib.Computability.RE

@[expose] public section

namespace Silmaril.Computability.Complexity

/-! A finite dispatch table and a small executable finite-alphabet machine slice.
The table contains only finite codes, so its evaluator is a genuine encoded
function. Stack updates use a common finite alphabet and preserve every other
stack by construction. -/

abbrev FiniteTable (α : Type*) (n : Nat) := Fin n → α

 theorem finiteTable_eval_computable {α : Type*} [Primcodable α] {n : Nat} :
    Computable (fun p : FiniteTable α n × Fin n => p.1 p.2) := by
  exact Computable.fin_app.comp Computable.fst Computable.snd

abbrev DispatchCode (stackCount alphabet labels : Nat) :=
  Option (Fin labels) ⊕
    (Fin stackCount × Fin alphabet × Fin labels) ⊕
    (Fin stackCount × Fin labels)

abbrev DispatchTable (stackCount alphabet labels : Nat) :=
  FiniteTable (DispatchCode stackCount alphabet labels) labels

structure DispatchConfig (stackCount alphabet labels states : Nat) where
  label : Option (Fin labels)
  state : Fin states
  stackData : Fin stackCount → List (Fin alphabet)

def replaceStack {stackCount alphabet labels states : Nat}
    (config : DispatchConfig stackCount alphabet labels states)
    (stack : Fin stackCount) (contents : List (Fin alphabet)) :
    DispatchConfig stackCount alphabet labels states :=
  { config with stackData := fun k => if k = stack then contents else config.stackData k }

@[simp] theorem replaceStack_same {stackCount alphabet labels states : Nat}
    (config : DispatchConfig stackCount alphabet labels states)
    (stack : Fin stackCount) (contents : List (Fin alphabet)) :
    (replaceStack config stack contents).stackData stack = contents := by
  simp [replaceStack]

theorem replaceStack_other {stackCount alphabet labels states : Nat}
    (config : DispatchConfig stackCount alphabet labels states)
    {stack k : Fin stackCount} (different : k ≠ stack)
    (contents : List (Fin alphabet)) :
    (replaceStack config stack contents).stackData k = config.stackData k := by
  simp [replaceStack, different]

def dispatchStep {stackCount alphabet labels states : Nat}
    (table : DispatchTable stackCount alphabet labels)
    (config : DispatchConfig stackCount alphabet labels states) :
    Option (DispatchConfig stackCount alphabet labels states) :=
  match config.label with
  | none => none
  | some label =>
      match table label with
      | Sum.inl next => some {config with label := next}
      | Sum.inr (Sum.inl (stack, symbol, next)) =>
          some (replaceStack {config with label := some next} stack
            (symbol :: config.stackData stack))
      | Sum.inr (Sum.inr (stack, next)) =>
          some (replaceStack {config with label := some next} stack
            (config.stackData stack).tail)

@[simp] theorem dispatchStep_halted {stackCount alphabet labels states : Nat}
    (table : DispatchTable stackCount alphabet labels)
    (state : Fin states) (stackData : Fin stackCount → List (Fin alphabet)) :
    dispatchStep table ⟨none, state, stackData⟩ = none := rfl

@[simp] theorem dispatchStep_goto {stackCount alphabet labels states : Nat}
    (table : DispatchTable stackCount alphabet labels)
    (label next : Fin labels) (state : Fin states)
    (stackData : Fin stackCount → List (Fin alphabet))
    (tableAt : table label = Sum.inl (some next)) :
    dispatchStep table ⟨some label, state, stackData⟩ =
      some ⟨some next, state, stackData⟩ := by
  simp [dispatchStep, tableAt]

@[simp] theorem dispatchStep_halt {stackCount alphabet labels states : Nat}
    (table : DispatchTable stackCount alphabet labels)
    (label : Fin labels) (state : Fin states)
    (stackData : Fin stackCount → List (Fin alphabet))
    (tableAt : table label = Sum.inl none) :
    dispatchStep table ⟨some label, state, stackData⟩ =
      some ⟨none, state, stackData⟩ := by
  simp [dispatchStep, tableAt]

@[simp] theorem dispatchStep_push {stackCount alphabet labels states : Nat}
    (table : DispatchTable stackCount alphabet labels)
    (label next : Fin labels) (stack : Fin stackCount) (symbol : Fin alphabet)
    (state : Fin states) (stackData : Fin stackCount → List (Fin alphabet))
    (tableAt : table label = Sum.inr (Sum.inl (stack, symbol, next))) :
    ((dispatchStep table ⟨some label, state, stackData⟩).getD
        ⟨none, state, stackData⟩).stackData stack = symbol :: stackData stack := by
  simp [dispatchStep, tableAt, replaceStack]

@[simp] theorem dispatchStep_pop {stackCount alphabet labels states : Nat}
    (table : DispatchTable stackCount alphabet labels)
    (label next : Fin labels) (stack : Fin stackCount)
    (state : Fin states) (stackData : Fin stackCount → List (Fin alphabet))
    (tableAt : table label = Sum.inr (Sum.inr (stack, next))) :
    ((dispatchStep table ⟨some label, state, stackData⟩).getD
        ⟨none, state, stackData⟩).stackData stack = (stackData stack).tail := by
  simp [dispatchStep, tableAt, replaceStack]

end Silmaril.Computability.Complexity
