module

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS

private def integer (n : Int) : Expr := .lit (.int n)

-- Pinned BetaS requires both a closed callee and value arguments of matching arity.
example :
    ControlStep
      (.app (.recursive (.named "loop") [.named "x", .anon]
        (.app (.var "loop") [.var "x", integer 7])) [integer 3, integer 9])
      (.app (.recursive (.named "loop") [.named "x", .anon]
        (.app (.var "loop") [.var "x", integer 7])) [integer 3, integer 7]) := by
  refine .beta ?_ rfl rfl
  intro arg h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rfl

example (result : Expr) :
    ¬ ControlStep (.app (.recursive .anon [.anon] (integer 1)) []) result := by
  intro step
  cases step with
  | beta _ _ subst => contradiction

example (result : Expr) :
    ¬ ControlStep (.app (.recursive .anon [.anon] (integer 1)) [.var "open"]) result := by
  intro step
  cases step with
  | beta args _ _ =>
    have h := args (.var "open") (by simp)
    contradiction

example (result : Expr) :
    ¬ ControlStep (.app (.recursive .anon [] (.var "open")) []) result := by
  intro step
  cases step with
  | beta _ closed _ => contradiction

-- The CPS encodings place the return binder first and bind the continuation in both bodies.
example : Expr.funRec (.named "f") [.named "x"] (.named "ret")
    (.app (.var "ret") [.var "x"]) =
    .recursive (.named "f") [.named "ret", .named "x"] (.app (.var "ret") [.var "x"]) := rfl

example :
    ControlStep (.letCont (.named "k") [] (.app (.var "k") []) (.app (.var "k") []))
      (.app (.recursive (.named "k") [] (.app (.var "k") [])) []) := by
  refine .beta ?_ rfl rfl
  intro arg h
  have eq : arg = .recursive (.named "k") [] (.app (.var "k") []) := by simpa using h
  exact eq.symm ▸ rfl

example :
    (Expr.letCont (.named "k") [.named "arg"] (.app (.var "k") [.var "arg"])
      (.app (.var "k") [.var "arg"])).subst "arg" (integer 5) =
    .letCont (.named "k") [.named "arg"] (.app (.var "k") [.var "arg"])
      (.app (.var "k") [integer 5]) := rfl

-- subst_l folds right, even for repeated binders, and requires an operand for an anonymous slot.
example :
    (Expr.var "x").substValues [.named "x", .anon, .named "x"]
      [.lit (.int 1), .lit .poison, .lit (.int 2)] = some (integer 2) := rfl

-- Pinned CaseS requires a nonnegative tag and a successful zero-based lookup.
-- Only the scrutinee evaluates. The chosen branch can itself be an application.
example :
    ControlStep (.case (integer 1) [integer 4, .app (integer 0) []])
      (.app (integer 0) []) := .case (by decide) rfl

example (result : Expr) : ¬ ControlStep (.case (integer (-1)) [integer 4]) result := by
  intro step
  cases step with
  | case nonnegative _ =>
    exact (by decide : ¬ (0 : Int) ≤ -1) nonnegative

example (result : Expr) : ¬ ControlStep (.case (integer 1) [integer 4]) result := by
  intro step
  cases step with
  | case _ lookup => contradiction

example : (ContextItem.appR (.lit (.int 0)) [.lit (.int 1)] [integer 3]).fill (integer 2) =
    .app (integer 0) [integer 1, integer 2, integer 3] := rfl

private def address : Operational.Location := ⟨3, -2⟩

private def pointer : Expr := .lit (.loc address)

private def identity : Value := .recursive .anon [.named "x"] (.var "x") rfl

-- A two-phase write retains the old payload while holding WSt. A two-phase read
-- of the installed recursive value returns that value and decrements the count.
example :
    let start := Heap.empty.set address ⟨.rst 0, .lit .poison⟩
    let locked := start.set address ⟨.wst, .lit .poison⟩
    let written := locked.set address ⟨.rst 0, identity⟩
    let reading := written.set address ⟨.rst 1, identity⟩
    HeadStep (.write .na1 pointer identity.toExpr) start
        (.write .na2 pointer identity.toExpr) locked [] ∧
    HeadStep (.write .na2 pointer identity.toExpr) locked (.lit .poison) written [] ∧
    HeadStep (.read .na1 pointer) written (.read .na2 pointer) reading [] ∧
    HeadStep (.read .na2 pointer) reading identity.toExpr
        (reading.set address ⟨.rst 0, identity⟩) [] := by
  dsimp only
  refine ⟨.writeNa1 (toValue_toExpr _) ?_, .writeNa2 (old := .lit .poison) (toValue_toExpr _) ?_,
    .readNa1 (n := 0) ?_, .readNa2 ?_⟩ <;> simp [Heap.set]

-- Even with a live reader, CAS on distinct pointers can fail or explicitly fault
-- when one of the compared locations is dangling.
example :
    let other := address.shift 1
    let heap : Heap := Heap.empty.set address ⟨.rst 1, .lit (.loc address)⟩
    let cas := Expr.cas pointer (.lit (.loc other)) (integer 42)
    HeadStep cas heap (integer 0) heap [] ∧ HeadStep cas heap Expr.stuck heap [] := by
  dsimp only
  constructor
  · exact .casFail (n := 1) (old := .loc address) rfl rfl (by simp [Heap.set]) (.locNe (by decide))
  · refine .casStuck (n := 1) (old := .loc address) rfl rfl (by simp [Heap.set]) (by decide) (.locUnallocL ?_)
    change ((Heap.empty.set address ⟨.rst 1, .lit (.loc address)⟩).literalView
      (address.shift 1)) = none
    have different : address.shift 1 ≠ address := by decide
    simp [Heap.literalView, Heap.set, Heap.empty, different]

-- A fork in a let operand takes a contextual step and emits its child unwrapped.
example :
    ContextStep (Expr.letIn .anon (.fork (integer 4)) (integer 5)) Heap.empty
      (Expr.letIn .anon (.lit .poison) (integer 5)) Heap.empty [integer 4] :=
  ContextStep.fill [.appR (.recursive .anon [.anon] (integer 5) rfl) [] []] HeadStep.fork

end Silmaril.Semantics.Rust.RustBelt.CPS
