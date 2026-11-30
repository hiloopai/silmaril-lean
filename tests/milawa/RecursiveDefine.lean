module

import Silmaril.Logic.Milawa.Admission.Recursive.Thms
import Silmaril.Logic.Milawa.Admission.Len.Thms
import Silmaril.Logic.Milawa.InitialTheory.Thms
import Silmaril.ProofFormats.Milawa.Admission.Defs
meta import Silmaril.Logic.Milawa.Admission.Recursive.Defs
meta import Silmaril.Logic.Milawa.Admission.Len.Defs
meta import Silmaril.Logic.Milawa.InitialTheory.Defs
meta import Silmaril.ProofFormats.Milawa.Admission.Defs

open Silmaril.Milawa Silmaril.Milawa.Admission

private def parseDefine (line : String) : Except String DefineEvent := do
  let .define defn ← Wire.readObject line >>= Wire.decodeHistoryEvent
    | throw "expected DEFINE"
  return defn

private def compileError (line reason : String) : Bool :=
  match parseDefine line >>= Recursive.compile with
  | .ok _ => false
  | .error actual => actual == reason

#guard compileError "(define f (x) (f (f x)) (rank x) ())" "nested self-call in recursive actuals"
#guard compileError "(define f (x) (if (f x) t nil) (rank x) ())" "self-call in IF test"
#guard compileError "(define f (x) ((lambda (y) (f y)) (f x)) (rank x) ())"
  "self-calls in both lambda body and actuals"
#guard compileError "(define f (x) ((lambda (y y) (f y)) x x) (rank x) ())" "invalid applied lambda"
#guard compileError "(define f (x) ((lambda (y) (f x)) x) (rank x) ())" "invalid applied lambda"
#guard compileError "(define f (x) ((lambda (y) (f y)) x x) (rank x) ())" "invalid applied lambda"
#guard compileError "(define f (x) (f (cdr x)) (f x) ())" "self-call in measure"

private def prior : Interpretation := InitialTheory.interpretation (fun _ _ => .nil)

#guard match parseDefine
    "(define f (x) (if (consp x) (if (natp (car x)) (f (car x)) (+ 2 (f (cdr x)))) 0) (rank x) ())" with
  | .error _ => false
  | .ok event =>
    match Recursive.compile event with
    | .error _ => false
    | .ok body =>
      let env (_ : String) := Object.cons (.symbol "A") (.nat 7)
      let map := callMap event.name event.body
      map.length == 2 &&
        body.demanded prior env == map.drop 1 &&
        (body.demanded prior (fun _ => .nil)).isEmpty &&
        body.eval prior env (fun args => args.headD .nil) == .nat 9

-- The source MEMBERP shape translates OR through a lambda. A hit suppresses
-- the recursive callback. A miss exposes the original tail argument and rulers.
#guard match parseDefine
    "(define memberp (a x) (if (consp x) (or (equal a (car x)) (memberp a (cdr x))) nil) (rank x) ())" with
  | .error _ => false
  | .ok event =>
    match Recursive.compile event with
    | .error _ => false
    | .ok body =>
      let input := Object.cons (.nat 4) (.nat 7)
      let env (a : Nat) (name : String) := if name == "A" then .nat a else input
      let callback (_ : List Object) := Object.symbol "RECURRED"
      let hit := env 4
      let miss := env 5
      (body.demanded prior hit).isEmpty &&
        body.eval prior hit callback == .symbol "T" &&
        (body.demanded prior miss).map (fun call => call.actuals.map (Term.eval prior miss)) ==
          [[.nat 5, .nat 7]] &&
        body.eval prior miss callback == .symbol "RECURRED"

-- Nested local bindings shadow caller names. The demand and its ruler are
-- evaluated in the local frame and represented by the original substituted entries.
#guard match parseDefine
    "(define f (x) ((lambda (y) ((lambda (x) (if (consp x) (f (cdr x)) 0)) (cdr y))) x) (rank x) ())" with
  | .error _ => false
  | .ok event =>
    match Recursive.compile event with
    | .error _ => false
    | .ok body =>
      let input := Object.cons (.nat 4) (.cons (.nat 5) (.nat 6))
      let env (_ : String) := input
      let demands := body.demanded prior env
      body.term event.name == event.body &&
        demands.length == 1 &&
        demands == callMap event.name event.body &&
        (body.demanded prior (fun _ => .nil)).isEmpty &&
        body.eval prior env (fun args => args.headD .nil) == .nat 6

-- A self-free lambda body may branch on the result of a recursive actual.
-- That branch is inside the local body, so it supplies no ruler for the actual.
#guard match parseDefine
    "(define f (x) (if (consp x) ((lambda (n) (if n (+ 1 n) 0)) (f (cdr x))) 0) (rank x) ())" with
  | .error _ => false
  | .ok event =>
    match Recursive.compile event with
    | .error _ => false
    | .ok body =>
      let env (_ : String) := Object.cons (.nat 4) (.nat 6)
      let demands := body.demanded prior env
      demands == callMap event.name event.body &&
        (demands.map (·.rulers.length)) == [1] &&
        body.eval prior env (fun args => args.headD .nil) == .nat 7 &&
        body.eval prior env (fun _ => .nil) == .nat 0

private def raw (name : String) (args : List Object) : Object :=
  .cons (.symbol name) (args.foldr .cons .nil)

private def lenFixture : DefineEvent :=
  let x := Object.symbol "X"
  ⟨"LEN", ["X"], raw "IF" [raw "CONSP" [x],
    raw "+" [.nat 1, raw "LEN" [raw "CDR" [x]]], .nat 0], Len.body, Len.measure,
    Len.terminationFormulas.map (fun f => .node .axiom f [] none)⟩

-- Authored prior premises, proved from the seed semantics below. These are synthetic
-- axiom appeals for the evaluator fixture, separate from the pinned original proofs.
private def lenWorld : State :=
  ⟨{ InitialTheory.context with axioms := Len.terminationFormulas ++ InitialTheory.context.axioms }, []⟩

private theorem lenWorld_valid : lenWorld.ValidModel prior := by
  let base := InitialTheory.base_compatible (fun _ _ => .nil)
  let ordinal := InitialTheory.ordinal_compatible (fun _ _ => .nil)
  have exact := Len.obligations_valid_of_rank (event := lenFixture) (by decide)
    base ordinal (fun _ => rfl)
  rw [Len.source_obligations (event := lenFixture) (by decide)] at exact
  refine ⟨⟨?_, (InitialTheory.context_valid _).2⟩, base, ordinal⟩
  intro f mem
  rcases List.mem_append.mp mem with inLen | inSeed
  · exact exact f inLen
  · exact (InitialTheory.context_valid _).1 f inSeed

private def runFixture : Except String (List Object → Object) :=
  match compiled : Recursive.compile lenFixture with
  | .error reason => .error reason
  | .ok body =>
    match accepted : lenFixture.admit lenWorld with
    | .error reason => .error reason
    | .ok _ =>
      let wf := Recursive.admitted_wellFounded lenWorld_valid (Recursive.compile_checked compiled) accepted
      .ok (Recursive.run lenFixture prior body wf)

#guard match runFixture with
  | .error _ => false
  | .ok run =>
    run [.nil] == .nat 0 &&
      run [.cons (.nat 1) (.cons (.nat 2) (.nat 7))] == .nat 2

#guard lenFixture.freshSignature { lenWorld with
  definitions := [("LEN", .function lenFixture.formals lenFixture.rawBody)] }

#guard !lenFixture.freshSignature { lenWorld with
  definitions := [("LEN", .function lenFixture.formals .nil)] }

#guard !lenFixture.freshSignature { lenWorld with definitions := [("LEN", .reserved)] }

-- The next definition's original measure and formal order. Varying ACC cannot
-- change the measure. The fixture checks this independently of nested-call admission.
private def flagTermVarsMeasure : DefineEvent :=
  { lenFixture with
    name := "LOGIC.FLAG-TERM-VARS"
    formals := ["FLAG", "X", "ACC"]
    measure := .call "RANK" (.ofList [.var "X"]) }

example (interpret : Interpretation) (flag x acc₁ acc₂ : Object) :
    Recursive.measureAt flagTermVarsMeasure interpret [flag, x, acc₁] =
      Recursive.measureAt flagTermVarsMeasure interpret [flag, x, acc₂] :=
  (Recursive.measure_ignores_suffix flagTermVarsMeasure interpret ["FLAG", "X"] ["ACC"]
    [flag, x] [acc₁] rfl rfl (by decide)).trans
      (Recursive.measure_ignores_suffix flagTermVarsMeasure interpret ["FLAG", "X"] ["ACC"]
        [flag, x] [acc₂] rfl rfl (by decide)).symm

#print axioms Recursive.compile_checked
#print axioms Recursive.eval_only_demands
#print axioms Recursive.eval_substituted_call
#print axioms Recursive.demands_in_source_order
#print axioms Recursive.measure_unchanged
#print axioms Recursive.measure_ignores_suffix
#print axioms Recursive.demand_decreases
#print axioms Recursive.admitted_wellFounded
#print axioms Recursive.admit_valid
