module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Check
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Located list construction and an assertion in the same client -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists

open Core Shallow
open scoped Shallow

-- Omit the dependency imports. Preserve the physical offsets, lines
-- and columns of lines 14 and 34–40 of the pinned library/list.lem.
local macro "located_list% " decls:str client:str : term => do
  let pad := fun bytes lines => String.ofList
    (List.replicate (bytes - lines) ' ' ++ List.replicate lines '\n')
  let src := pad 653 13 ++ "declare {isabelle;ocaml;hol;coq} rename module = lem_list \n" ++
    pad 687 19 ++ decls.getString
  `(lem_files% ["library/list.lem" => $(Lean.Syntax.mkStrLit src), "client.lem" => $client])

def files := located_list%
"val (::) : forall 'a. 'a -> list 'a -> list 'a

declare ascii_rep function (::) = `cons`
declare hol      target_rep function cons = infix `::`
declare ocaml    target_rep function cons = infix `::`
declare isabelle target_rep function cons = infix `#`
declare coq      target_rep function cons = infix `::`
"
"open import List
val addbits : bool -> bool -> list bool -> list bool
let addbits = fun a b xs -> a :: (b :: xs)
declare {hol} rename function addbits = addbits_h
declare {isabelle} rename function addbits = addbits_i
val keepbit : bool -> bool -> bool
let keepbit = fun x y -> x
assert keep : keepbit true false
"

variable (isa : Bool)

def project := files.standard (Examples.target isa) (by cases isa <;> decide +kernel)

abbrev build := (project isa).development
abbrev world := (build isa).world
abbrev ids := (build isa).files.extension.trackKeys (fun _ _ => none)
abbrev retain := retainSites (project isa).foreignSites

abbrev bits : Ty 0 := .arr .bool Examples.mono
abbrev first : Ty 0 := .arr .bool (.arr .bool .bool)

def cons := (value? (build isa) ["List", "cons"] Recursion.Spine.Cons.scheme).get
  (by cases isa <;> decide +kernel)

def addbits := (value? (build isa) ["Client", "addbits"] ⟨0, bits⟩).get
  (by cases isa <;> decide +kernel)

def keepbit := (value? (build isa) ["Client", "keepbit"] ⟨0, first⟩).get
  (by cases isa <;> decide +kernel)

def keep := namedClaim (build isa) ["Client", "keep"] (by cases isa <;> decide +kernel)

def added : Subject (build isa) bits := .definition (addbits isa) (by cases isa <;> decide +kernel)

def kept : Subject (build isa) first := .definition (keepbit isa) (by cases isa <;> decide +kernel)

def claim : Subject (build isa) .bool := .claim (keep isa)

def consRef : Ref (world isa).frag 0 := ⟨_, (cons isa).symbol, fun _ => .bool⟩
def firstRef : Ref (world isa).frag 0 := ⟨_, (keepbit isa).symbol, Fin.elim0⟩

def client := if isa then "Client" else "client"

def consName := if isa then ["List", "list.Cons"] else ["list", "CONS"]

def table : ImportsTable (world isa).frag :=
  ⟨fun r => if r.scheme = Recursion.Spine.Cons.scheme then consName isa else [client isa, "keepbit"],
   [consRef isa, firstRef isa]⟩

def profile := if isa then "isabelle" else "hol"

def consType : Fields := ["arr", "bool", "arr", "list", "bool", "list", "bool"]

def addFields (swap := false) : Fields :=
  let call := ["app", "app", "const"] ++ consName isa ++ consType
  [profile isa, "def", client isa, if isa then "addbits_i" else "addbits_h", "arr", "bool"] ++ consType ++
    ["abs", "bool", "abs", "bool", "abs", "list", "bool"] ++
    call ++ ["bound", if swap then "1" else "2"] ++
    call ++ ["bound", if swap then "2" else "1", "bound", "0"]

def firstType : Fields := ["arr", "bool", "arr", "bool", "bool"]

def firstFields : Fields :=
  [profile isa, "def", client isa, "keepbit"] ++ firstType ++ ["abs", "bool", "abs", "bool", "bound", "1"]

def claimFields : Fields :=
  [profile isa, "claim", client isa ++ "Auxiliary", "keep", "bool", "app", "app", "const", client isa, "keepbit"] ++
    firstType ++ ["true", "false"]

def select (k : Elaboration.Key) := k == ["Client", "keepbit"] || retain isa k

def check {A : Ty 0} (s : Subject (build isa) A) (r : Selection) (xs : Fields) :=
  validate s r (table isa) (.id _) (ids isa) xs

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists
