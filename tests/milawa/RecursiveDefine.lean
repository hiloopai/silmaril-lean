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
        body.demanded event.name prior env == map.drop 1 &&
        (body.demanded event.name prior (fun _ => .nil)).isEmpty &&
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
      (body.demanded event.name prior hit).isEmpty &&
        body.eval prior hit callback == .symbol "T" &&
        (body.demanded event.name prior miss).map (fun call => call.actuals.map (Term.eval prior miss)) ==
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
      let demands := body.demanded event.name prior env
      body.term event.name == event.body &&
        demands.length == 1 &&
        demands == callMap event.name event.body &&
        (body.demanded event.name prior (fun _ => .nil)).isEmpty &&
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
      let demands := body.demanded event.name prior env
      demands == callMap event.name event.body &&
        (demands.map (·.rulers.length)) == [1] &&
        body.eval prior env (fun args => args.headD .nil) == .nat 7 &&
        body.eval prior env (fun _ => .nil) == .nat 0

-- The source map lists the outer call first. Its argument values include the
-- result of the inner call, which the executable evaluator computes first.
#guard match parseDefine
    "(define f (x acc) (if (consp x) (f (car x) (f (cdr x) acc)) acc) (rank x) ())" with
  | .error _ => false
  | .ok event =>
    match Recursive.compile event with
    | .error _ => false
    | .ok body =>
      let env (name : String) := if name == "X" then Object.cons (.nat 4) (.nat 6) else .nat 1
      let run (args : List Object) : Object :=
        match args with
        | [.nat x, .nat acc] => .nat (x + acc)
        | _ => .nil
      let approx := event.assign run prior
      let demands := body.demanded event.name approx env
      demands == callMap event.name event.body &&
        demands.map (fun call => call.actuals.map (Term.eval approx env)) ==
          [[.nat 4, .nat 7], [.nat 6, .nat 1]] &&
        body.eval prior env (approx event.name) == .nat 11

-- A recursive test can change which other recursive call is demanded.
#guard match parseDefine
    "(define f (x) (if (consp x) (if (f (cdr x)) (f (car x)) 0) nil) (rank x) ())" with
  | .error _ => false
  | .ok event =>
    match Recursive.compile event with
    | .error _ => false
    | .ok body =>
      let env (_ : String) := Object.cons (.nat 4) (.nat 6)
      let hit := event.assign (fun _ => .symbol "T") prior
      let miss := event.assign (fun _ => .nil) prior
      let map := callMap event.name event.body
      map.length == 2 && body.demanded event.name hit env == map &&
        body.demanded event.name miss env == map.take 1 &&
        body.eval prior env (hit event.name) == .symbol "T" &&
        body.eval prior env (miss event.name) == .nat 0

-- Recursive actuals are evaluated in the caller, then substituted into
-- the source map for the recursion in the bound lambda body.
#guard match parseDefine
    "(define f (x) ((lambda (y) (if y (f y) nil)) (f x)) (rank x) ())" with
  | .error _ => false
  | .ok event =>
    match Recursive.compile event with
    | .error _ => false
    | .ok body =>
      let env (_ : String) := Object.nat 4
      let approx := event.assign (fun _ => .nat 7) prior
      let miss := event.assign (fun _ => .nil) prior
      let map := callMap event.name event.body
      let demands := body.demanded event.name approx env
      map.length == 2 && demands == map &&
        demands.map (fun call => call.actuals.map (Term.eval approx env)) == [[.nat 4], [.nat 7]] &&
        body.demanded event.name miss env == map.take 1

-- Compiler acceptance supplies no termination proof and cannot admit a cycle.
#guard match parseDefine "(define f (x) (f (f x)) (rank x) ())" with
  | .error _ => false
  | .ok event =>
    let seed : State := ⟨InitialTheory.context, []⟩
    let forged := { event with appeals := event.obligations.map (fun f => .node .axiom f [] none) }
    match Recursive.compile event, event.admit seed, forged.admit seed with
    | .ok _, .error "wrong ordered termination conclusions", .error "termination proof rejected" => true
    | _, _, _ => false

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
  let base : prior.BaseCompatible := InitialTheory.base_compatible (fun _ _ => .nil)
  let ordinal : prior.OrdinalCompatible := InitialTheory.ordinal_compatible (fun _ _ => .nil)
  have exact := Len.obligations_valid_of_rank (event := lenFixture) (by decide)
    base ordinal (fun _ => rfl)
  rw [Len.source_obligations (event := lenFixture) (by decide)] at exact
  refine ⟨⟨?_, (InitialTheory.context_valid _).2⟩, base, ordinal⟩
  intro f mem
  rcases List.mem_append.mp mem with inLen | inSeed
  · exact exact f inLen
  · exact (InitialTheory.context_valid _).1 f inSeed

private def runFixture (event : DefineEvent) (state : State) (model : state.ValidModel prior) :
    Except String { run : List Object → Object // event.Realizes (event.assign run prior) } := do
  if fresh : event.freshSignature state then
    if notPresent : Recursive.notEquation ∈ state.context.axioms then
      match compiled : Recursive.compile event with
      | .error reason => throw reason
      | .ok body =>
        match accepted : event.admit state with
        | .error reason => throw reason
        | .ok _ =>
          let checked := Recursive.compile_checked compiled
          let wf := Recursive.admitted_wellFounded model checked accepted
          return ⟨Recursive.run event prior body wf,
            (Recursive.admit_valid model fresh checked notPresent accepted wf).2.1⟩
    else throw "missing NOT axiom"
  else throw "fixture signature is not fresh"

#guard match runFixture lenFixture lenWorld lenWorld_valid with
  | .error _ => false
  | .ok run =>
    run.val [.nil] == .nat 0 &&
      run.val [.cons (.nat 1) (.cons (.nat 2) (.nat 7))] == .nat 2

private def call (name : String) (args : List Term) : Term :=
  .call name (.ofList args)

private def nestedFixture : DefineEvent :=
  let x := Object.symbol "X"
  let acc := Object.symbol "ACC"
  let rawBody := raw "IF" [raw "CONSP" [x],
    raw "NESTED" [raw "CDR" [x], raw "NESTED" [raw "CDR" [x], raw "+" [.nat 1, acc]]], acc]
  let body := call "IF" [call "CONSP" [.var "X"],
    call "NESTED" [call "CDR" [.var "X"],
      call "NESTED" [call "CDR" [.var "X"], call "+" [.quote (.nat 1), .var "ACC"]]], .var "ACC"]
  let event : DefineEvent := ⟨"NESTED", ["X", "ACC"], rawBody, body, Len.measure, []⟩
  { event with appeals := event.obligations.map (fun f => .node .axiom f [] none) }

private def nestedWorld : State :=
  ⟨{ InitialTheory.context with axioms := nestedFixture.obligations ++ InitialTheory.context.axioms }, []⟩

private def nestedProgress : Formula :=
  .por (.pequal (call "ORD<" [call "RANK" [call "CDR" [.var "X"]], Len.measure])
    (.quote (.symbol "T"))) (.pequal (call "CONSP" [.var "X"]) (.quote .nil))

private theorem nestedWorld_valid : nestedWorld.ValidModel prior := by
  let base : prior.BaseCompatible := InitialTheory.base_compatible (fun _ _ => .nil)
  let ordinal : prior.OrdinalCompatible := InitialTheory.ordinal_compatible (fun _ _ => .nil)
  refine ⟨⟨?_, (InitialTheory.context_valid _).2⟩, base, ordinal⟩
  intro f mem
  rcases List.mem_append.mp mem with inNested | inSeed
  · change f ∈ [nestedFixture.ordinalObligation, nestedProgress, nestedProgress] at inNested
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at inNested
    rcases inNested with rfl | rfl
    · intro env
      exact Len.rank_recognized ordinal (fun _ => rfl) (env "X")
    · intro env
      by_cases live : prior "CONSP" [env "X"] = .nil
      · exact Or.inr live
      · exact Or.inl (Len.rank_decreases base ordinal (fun _ => rfl) (env "X") live)
  · exact (InitialTheory.context_valid _).1 f inSeed

#guard match runFixture nestedFixture nestedWorld nestedWorld_valid with
  | .error _ => false
  | .ok run =>
    let input := Object.cons (.cons (.nat 4) (.nat 7)) (.cons (.nat 5) (.nat 6))
    run.val [input, .nat 2] == .nat 5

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
