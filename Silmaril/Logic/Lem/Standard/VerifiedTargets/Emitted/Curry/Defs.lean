module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Check
public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Two instances of the library's polymorphic curry definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry

open Core Shallow
open scoped Shallow
open Library.Basic (Op)
open HOL4.FromLem.Basic.Lowering (pairScheme)

-- Project the module renames and the original declarations from the
-- pinned library (basic_classes.lem 55–60 and function.lem 74–75).
def files := lem_files% ["library/basic_classes.lem" =>
"declare {isabelle;ocaml;hol;coq} rename module = lem_basic_classes\x20
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool

declare hol      target_rep function unsafe_structural_equality = infix `=`
declare ocaml    target_rep function unsafe_structural_equality = infix `=`
declare isabelle target_rep function unsafe_structural_equality = infix `=`
declare coq      target_rep function unsafe_structural_equality = `classical_boolean_equivalence`
",
"library/function.lem" =>
"declare {isabelle;hol;ocaml;coq} rename module = lem_function
val curry : forall 'a 'b 'c. (('a * 'b) -> 'c) -> 'a -> 'b -> 'c
let curry f = (fun a b -> f (a, b))
",
"client.lem" =>
"open import Basic_classes Function
val matches : bool -> bool -> bool
let matches = Function.curry (fun p -> unsafe_structural_equality p (true, false))
assert different : matches true false
"]

abbrev scheme : Scheme :=
  ⟨3, .arr (.arr (.prod (.param 0) (.param 1)) (.param 2)) (.arr (.param 0) (.arr (.param 1) (.param 2)))⟩
abbrev args : Fin 3 → Ty 0 := fun _ => .bool
def distinctArgs (i : Fin 3) : Ty 0 := if i = 0 then .bool else if i = 1 then .list .bool else .nat
abbrev bits : Ty 0 := .prod .bool .bool
abbrev binary : Scheme := ⟨0, .arr .bool (.arr .bool .bool)⟩
abbrev curryKey := ["Function", "curry"]
abbrev testKey := ["Client", "matches"]

variable (isa : Bool)

def target : Surface.Target := if isa then .isabelle else .hol
def profile := if isa then "isabelle" else "hol"
def client := if isa then "Client" else "client"
def curryName := [if isa then "Lem_function" else "lem_function", "curry"]
def testName := [client isa, "matches"]
def pairName := if isa then ["Product_Type", "Pair"] else ["pair", ","]
def eqName := if isa then ["HOL", "eq"] else ["min", "="]

def tuple (a b : Ty 0 := .bool) : Fields :=
  ["app", "app", "const"] ++ pairName isa ++ typeFields (.arr a (.arr b (.prod a b)))

def curryFields (swap := false) (σ := args) : Fields :=
  let a := σ 0
  let b := σ 1
  [profile isa, "def"] ++ curryName isa ++ typeFields (scheme.body.subst σ) ++
    ["abs"] ++ typeFields (.arr (.prod a b) (σ 2)) ++ ["abs"] ++ typeFields a ++ ["abs"] ++ typeFields b ++
    ["app", "bound", "2"] ++ tuple isa a b ++
    if swap then ["bound", "0", "bound", "1"] else ["bound", "1", "bound", "0"]

def testFields (reverse := false) : Fields :=
  let value := tuple isa ++ ["true", "false"]
  let operands := if reverse then value ++ ["bound", "0"] else ["bound", "0"] ++ value
  [profile isa, "def"] ++ testName isa ++ typeFields binary.body ++ ["app", "const"] ++ curryName isa ++
    typeFields (scheme.body.subst args) ++ ["abs", "prod", "bool", "bool", "app", "app", "const"] ++
    eqName isa ++ typeFields (Library.Basic.cmpTy bits) ++ operands

def claimFields : Fields :=
  [profile isa, "claim", client isa ++ "Auxiliary", "different", "bool", "app", "app", "const"] ++
    testName isa ++ typeFields binary.body ++ ["true", "false"]

/-- Resolve the same six instances in the projected or complete library. -/
def tableFor (w : Elaboration.World)
    (lib : w.frag.Const scheme) (test : w.frag.Const binary) (eq : w.frag.Const Op.structural.scheme) :
    ImportsTable w.frag :=
  let pair : (Fin 3 → Ty 0) → Ref w.frag 0 := fun σ => ⟨pairScheme, w.data _ .pair, fun i => σ i.castSucc⟩
  ⟨fun r => if r.scheme = pairScheme then pairName isa
    else if r.scheme = Op.structural.scheme then eqName isa
    else if r.scheme = scheme then curryName isa else testName isa,
    [pair args, pair distinctArgs, ⟨_, eq, fun _ => bits⟩, ⟨_, lib, args⟩,
      ⟨_, lib, distinctArgs⟩, ⟨_, test, Fin.elim0⟩]⟩

noncomputable section

def project := files.standardWith (target isa) (some fullPredicates) (by cases isa <;> decide +kernel)
abbrev build := (project isa).development
abbrev world := (build isa).world
abbrev retain := retainSites (project isa).foreignSites

def keepCurry (k : Elaboration.Key) := k == curryKey
def keepTest (k : Elaboration.Key) := k == testKey || keepCurry k

def curry := (value? (build isa) curryKey scheme).get (by cases isa <;> decide +kernel)
def test := (value? (build isa) testKey binary).get (by cases isa <;> decide +kernel)
def comparison := (value? (build isa) Op.structural.key Op.structural.scheme).get (by cases isa <;> decide +kernel)
def claim := namedClaim (build isa) ["Client", "different"] (by cases isa <;> decide +kernel)

def curried (σ := args) : Subject (build isa) (scheme.body.subst σ) :=
  .specialize (curry isa) (by cases isa <;> decide +kernel) σ
def tested : Subject (build isa) binary.body :=
  .specialize (test isa) (by cases isa <;> decide +kernel) Fin.elim0

def pairRef (σ := args) : Ref (world isa).frag 0 := ⟨pairScheme, (world isa).data _ .pair, fun i => σ i.castSucc⟩
def eqRef : Ref (world isa).frag 0 := ⟨_, (comparison isa).symbol, fun _ => bits⟩
def curryRef (σ := args) : Ref (world isa).frag 0 := ⟨_, (curry isa).symbol, σ⟩
def testRef : Ref (world isa).frag 0 := ⟨_, (test isa).symbol, Fin.elim0⟩

def table : ImportsTable (world isa).frag :=
  tableFor isa (world isa) (curry isa).symbol (test isa).symbol (comparison isa).symbol

def check {A : Ty 0} (s : Subject (build isa) A) (r : Selection) (xs : Fields) (expand := false) :=
  validateSymbols s r (table isa) (.id _) xs expand

end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry
