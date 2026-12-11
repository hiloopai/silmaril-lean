module

import Silmaril.Logic.Lem.Numeric.Shallow.MatrixCode
meta import Silmaril.Logic.Lem.Numeric.Shallow.MatrixCode
import Silmaril.Logic.Lem.Numeric.Vector.Church.Canonical.Defs
meta import Silmaril.Logic.Lem.Numeric.Vector.Church.Canonical.Defs

/-! Replay inputs for ordinary polymorphic lambda terms. For these
instances, the kernel compares the complete translated terms and binder
types. Both renderings are produced from the shared syntax and fail on
any node outside the tested subset. -/

open Silmaril.Logic Lem.Numeric
open Lem.Numeric.Vector.Church

/-- Type parameter zero corresponds to the first atom in the checked frame. -/
private def ty {O k} : HOL4.Fam O 1 k → Option HOLLight.Ty
  | .var _ => some (.app 0 [])
  | .arr a b => return .arr (← ty a) (← ty b)
  | _ => none

private def view {O} {S : HOL4.Signature O} {Γ : List (HOL4.Ty O 1)} {a} :
    HOL4.Term S Γ a → Option HOLLight.Tm
  | .var v => some (.bvar v.index.val)
  | .app f x => return .app (← view f) (← view x)
  | .lam a t => return .lam (← ty a) (← view t)
  | _ => none

private abbrev Closed (a : Lem.Core.Ty 1) := Lem.Core.Term pure Fin.elim0 a
private def syntaxOf {a} (t : Closed a) := (Lem.ToIsabelle.fits t).checked.term

private def Same {a} (t : Closed a) : Prop :=
  (Lem.ToIsabelle.frame t).types.head? = some (.param 0) ∧
    ∀ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O),
      view (HOL4.FromLem.closed (link B S) t) = some (syntaxOf t)

open Matrix

private abbrev args (s w i j : Nat) : Assignment 4 := [s, w, i, j].get
private def row {s w i j} (h : Satisfies sc.ranges (args s w i j)) := rowCode _ h
private def flat {s w i j} (h : Satisfies sc.ranges (args s w i j)) : Closed (.arr (code elem (s*w)) elem) :=
  get elem _ ⟨s*i+j, in_bounds _ h⟩

private def renderType (hol : Bool) : HOLLight.Ty → IO String
  | .app 0 [] => return "'a"
  | .arr a b => do
      let a' ← renderType hol a
      let b' ← renderType hol b
      return "(" ++ a' ++ (if hol then " -> " else " => ") ++ b' ++ ")"
  | _ => throw (IO.userError "Unexpected type")

private def renderTerm (hol : Bool) (d : Nat) : HOLLight.Tm → IO String
  | .lam a t => do
      let a' ← renderType hol a
      let t' ← renderTerm hol (d+1) t
      let binder := if hol then "\\(x" else "%(x"
      return "(" ++ binder ++ toString d ++ (if hol then ":" else "::") ++ a' ++ "). " ++ t' ++ ")"
  | .app f u => do return "(" ++ (← renderTerm hol d f) ++ " " ++ (← renderTerm hol d u) ++ ")"
  | .bvar i => if i < d then return ("x" ++ toString (d-1-i)) else throw (IO.userError "open term")
  | _ => throw (IO.userError "Unexpected term")

/-- Only a kernel-checked match of both translations can enter the replay. -/
private def render (hol : Bool) {a} (t : Closed a) (_ : Same t) : IO String :=
  renderTerm hol 0 (syntaxOf t)

private def vars (start len : Nat) : String :=
  String.join ((List.range len).map fun i => " u" ++ toString (start+i))

private def packed (hol : Bool) (w : Nat) (start := 0) : String :=
  (if hol then "(\\f. f" else "(%f. f") ++ vars start w ++ ")"

private abbrev Goals := List (String × String)

private def cellGoals (hol : Bool) (label : String) {s w i j} (h : Satisfies sc.ranges (args s w i j))
    (hr : Same (row h)) (hf : Same (flat h)) : IO Goals := do
  let r ← render hol (row h) hr
  let f ← render hol (flat h) hf
  return [(label ++ "_fusion", r ++ " = " ++ f),
    (label ++ "_value", r ++ " " ++ packed hol (s*w) ++ " = u" ++ toString (s*i+j))]

private def part {w lo k : Nat} (h : lo + k ≤ w) : Closed (.arr (code elem w) (code elem k)) :=
  gather elem w k (Lem.Pattern.sliceIndex lo k h)

private def sliceGoal (hol : Bool) (label : String) {w lo k : Nat} (h : lo + k ≤ w)
    (p : Same (part h)) : IO Goals := do
  let term ← render hol (part h) p
  return [(label, term ++ " " ++ packed hol w ++ " g = g" ++ vars lo k)]

private def consGoal (hol : Bool) (w : Nat) (p : Same (cons elem w)) : IO Goals := do
  let term ← render hol (cons elem w) p
  return [("prepend" ++ toString w, term ++ " a " ++ packed hol w ++ " g = g a" ++ vars 0 w)]

private theorem single : Satisfies sc.ranges (args 1 1 0 0) := by decide +kernel

private def singleCell (hol : Bool) : IO Goals :=
  cellGoals hol "single" single ⟨rfl, fun _ _ _ => rfl⟩ ⟨rfl, fun _ _ _ => rfl⟩

private theorem first : Satisfies sc.ranges (args 2 3 0 0) := by decide +kernel

private def firstCell (hol : Bool) : IO Goals :=
  cellGoals hol "first" first ⟨rfl, fun _ _ _ => rfl⟩ ⟨rfl, fun _ _ _ => rfl⟩

private theorem middle : Satisfies sc.ranges (args 3 2 1 1) := by decide +kernel

private def middleCell (hol : Bool) : IO Goals :=
  cellGoals hol "middle" middle ⟨rfl, fun _ _ _ => rfl⟩ ⟨rfl, fun _ _ _ => rfl⟩

private theorem last : Satisfies sc.ranges (args 2 3 2 1) := by decide +kernel

private def lastCell (hol : Bool) : IO Goals :=
  cellGoals hol "last" last ⟨rfl, fun _ _ _ => rfl⟩ ⟨rfl, fun _ _ _ => rfl⟩

private def noInput (hol : Bool) : IO Goals :=
  sliceGoal hol "no_input" (show 0 + 0 ≤ 0 by decide) ⟨rfl, fun _ _ _ => rfl⟩

private def endpoint (hol : Bool) : IO Goals :=
  sliceGoal hol "endpoint" (show 3 + 0 ≤ 3 by decide) ⟨rfl, fun _ _ _ => rfl⟩

private def full (hol : Bool) : IO Goals :=
  sliceGoal hol "full" (show 0 + 3 ≤ 3 by decide) ⟨rfl, fun _ _ _ => rfl⟩

private def interior (hol : Bool) : IO Goals :=
  sliceGoal hol "interior" (show 1 + 3 ≤ 5 by decide) ⟨rfl, fun _ _ _ => rfl⟩

private def prepend0 (hol : Bool) : IO Goals :=
  consGoal hol 0 ⟨rfl, fun _ _ _ => rfl⟩

private def prepend3 (hol : Bool) : IO Goals :=
  consGoal hol 3 ⟨rfl, fun _ _ _ => rfl⟩

-- Lower a complete higher-order term. Its parameter consumes a vector.
private def pass {w lo k : Nat} (h : lo + k ≤ w) :
    Closed (.arr (.arr (code elem k) elem) (.arr (code elem w) elem)) :=
  let t : Lem.Core.Term Vector.fragment Fin.elim0
      (.arr (.arr (Vector.vec elem k) elem) (.arr (Vector.vec elem w) elem)) :=
    .lam (.lam (.app (.var 1) (.app (Lem.Numeric.Vector.sub elem w lo k h) (.var 0))))
  vectors.closed t

private def passGoal (hol : Bool) {w lo k} (h : lo + k ≤ w) (p : Same (pass h)) : IO Goals := do
  let term ← render hol (pass h) p
  return [("pass" ++ toString k, term ++ " g " ++ packed hol w ++ " = g " ++ packed hol k lo)]

private def pass0 (hol : Bool) : IO Goals :=
  passGoal hol (show 3 + 0 ≤ 3 by decide) ⟨rfl, fun _ _ _ => rfl⟩

private def pass2 (hol : Bool) : IO Goals :=
  passGoal hol (show 1 + 2 ≤ 4 by decide) ⟨rfl, fun _ _ _ => rfl⟩

-- Avoid allocating any target constant. The correspondence check
-- covers all widths, before the finite external samples are chosen.
private def normConsumer (w : Nat) : Closed (endo (.arr (code elem w) elem)) :=
  .lam (.lam (.app (.lam (.var 0)) (.app (.var 1) (.app (.app (mapVector elem w) (.lam (.var 0))) (.var 0)))))

example {G : Lem.Core.Fragment} (D : Lem.Core.Hom Lem.Core.Data.fragment G)
    (L : Lem.Core.Hom Lem.Core.Lists.fragment G) (w : Nat) :
    (normConsumer w).map fromPure = normalize D L (.arr (Vector.vec elem w) elem) := rfl

private def normalize0 (hol : Bool) : IO Goals := do
  let t ← render hol (normConsumer 0) ⟨rfl, fun _ _ _ => rfl⟩
  return [("normalize0", t ++ " g xs = g " ++ packed hol 0)]

private def normalize2 (hol : Bool) : IO Goals := do
  let t ← render hol (normConsumer 2) ⟨rfl, fun _ _ _ => rfl⟩
  return [("normalize2", t ++ " (" ++ t ++ " g) xs = " ++ t ++ " g xs")]

private def goals (hol : Bool) : IO Goals := do
  let cases := [singleCell, firstCell, middleCell, lastCell,
    noInput, endpoint, full, interior, prepend0, prepend3, pass0, pass2, normalize0, normalize2]
  return (← cases.mapM (fun c => c hol)).flatten

public def main (argv : List String) : IO Unit := do
  let [dir] := argv | throw (IO.userError "Pass the output directory")
  for hol in [true, false] do
    let gs ← goals hol
    IO.FS.writeFile (System.FilePath.mk dir / (if hol then "hol.tsv" else "isabelle.tsv"))
      (String.join (gs.map fun (k, formula) => k ++ "\t" ++ formula ++ "\n"))
    IO.println s!"{gs.length} goals, hol={hol}"
