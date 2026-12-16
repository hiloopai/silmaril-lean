module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Defs

/-! # Compile regions within a grouped scope or as isolated blocks -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

open Silmaril.MLIR
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)

variable {O : Pure.OpSignature} {Γ S P C J R : Ctx} {k : Kind}

/-- A region extends the current scope. Its continuation gets the
terminator, the local layout and the caller's saved references. -/
abbrev Emit (O : Pure.OpSignature) (Γ : Ctx) (k : Kind) :=
  ∀ {F out g}, Finish O k.Term F out → Layout g Γ → Layout g F → Code (Instr O) g out

def isolate (c : Emit O Γ (.yield R)) : Code (Instr O) [row Γ] (row R) :=
  c (fun (.yield xs) σ _ => .yield (Layout.pick σ xs)) (Layout.first Γ) (Layout.first Γ)

def switch (t : Arith.Var Γ Pure.i1) (yes no : Emit O Γ (.yield J)) (next : Emit O (J ++ Γ) k) :
    Emit O Γ k := fun endAt ρ saved =>
  .choose (extra := 0) (.cons (ρ t) (Layout.all ρ)) (fun b => if b = 0 then isolate no else isolate yes)
    (next endAt (Layout.append (Layout.last _ J) (Layout.older ρ J)) (Layout.older saved J))

/-- Evaluate the test, then pass the selector and a closed payload
to the caller. Save the original scope even under nested binders. -/
def testCode (test : Emit O (scope S C Γ) (.condition P)) {F out}
    (endAt : ∀ {g}, Operands g (.control 2 :: row (scope P C Γ)) → Layout g F → Code (Instr O) g out)
    {g} (ρ : Layout g (scope S C Γ)) (saved : Layout g F) : Code (Instr O) g out :=
  test (fun (.condition t xs) σ old =>
    let env : Layout _ (scope P C Γ) := replaceArgs S C Γ (Layout.front (scope S C Γ) old) (Layout.select σ xs)
    endAt (.cons (σ t) (Layout.all env)) (Layout.suffix (scope S C Γ) old)) ρ (Layout.append ρ saved)

def cycle (test : Emit O (scope S C Γ) (.condition P)) (body : Emit O (scope P C Γ) (.yield S)) :
    Code (Instr O) [row (scope P C Γ)] (.control 2 :: row (scope P C Γ)) :=
  let ρ : Layout _ (scope P C Γ) := Layout.first _
  body (fun (.yield xs) σ old =>
    let frame : Layout _ (scope S C Γ) := replaceArgs P C Γ old (Layout.select σ xs)
    testCode test (fun ws _ => .yield ws) frame old) ρ ρ

def repeatCode (c : Code (Instr O) [row R] (.control 2 :: row R)) (b : Fin 2) :
    Code (Instr O) [row R] (row R) :=
  let ws := Layout.all (Layout.first R)
  if b = 0 then .yield ws else .feedback ws c (.yield (Layout.all (Layout.last _ R)))

def loopCode (setup : Emit O Γ (.enter S C)) (test : Emit O (scope S C Γ) (.condition P))
    (body : Emit O (scope P C Γ) (.yield S)) (next : Emit O (scope P C Γ) k) : Emit O Γ k :=
  fun endAt ρ saved =>
    setup (fun t σ old =>
      let frame : Layout _ (scope S C Γ) := Layout.append (Layout.append (Layout.select σ t.init) (Layout.select σ t.captures))
        (Layout.front Γ old)
      testCode test (fun ws rest => .choose (extra := 0) ws (repeatCode (cycle test body))
        (next endAt (Layout.last _ (scope P C Γ)) (Layout.older rest (scope P C Γ))))
        frame (Layout.suffix Γ old)) ρ (Layout.append ρ saved)

def emit : {Γ : Ctx} → {k : Kind} → Block O Γ k → Emit O Γ k
  | _, _, .done t => fun endAt ρ saved => endAt t ρ saved
  | _, _, .letOp (w := w) f xs next => fun endAt ρ saved =>
      .prim (.call f) (Layout.pick ρ xs) (emit next endAt (Layout.push ρ w) (Layout.older saved [w]))
  | _, _, .letIf t yes no next => switch t (emit yes) (emit no) (emit next)
  | _, _, .letWhile setup test body next => loopCode (emit setup) (emit test) (emit body) (emit next)

/-- Pass free values to isolated grouped regions without effects. -/
def close (c : Block O Γ (.yield R)) : Code (Instr O) [row Γ] (row R) := isolate (emit c)

def lower (c : Block O Γ (.yield R)) : Program (Instr O) [row Γ] (row R) := Loops.lower (close c)

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive
