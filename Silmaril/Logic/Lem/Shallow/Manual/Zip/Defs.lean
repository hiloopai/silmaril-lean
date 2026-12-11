module

public import Silmaril.Logic.Lem.Shallow.StandardClaims
public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Replay
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The manual's `unzip_zip` claim

The client is displays 11 and 8 of the Lem manual. Use the existing
Bool, Eq and Tuple slice, the relevant List declarations, and a smaller
Pervasives export list. Source from rems-project/lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Manual.Zip
open Core
open scoped Shallow
set_option Elab.async false
set_option maxRecDepth 60000

lem_file lists "list.lem" => "open import Basic_classes Bool
val (::) : forall 'a. 'a -> list 'a -> list 'a
val listEqual : forall 'a. Eq 'a => list 'a -> list 'a -> bool
val listEqualBy : forall 'a. ('a -> 'a -> bool) -> list 'a -> list 'a -> bool

let rec listEqualBy eq l1 l2 = match (l1,l2) with
  | ([], []) -> true
  | ([], (_::_)) -> false
  | ((_::_), []) -> false
  | (x::xs, y :: ys) -> (eq x y && listEqualBy eq xs ys)
end
declare termination_argument listEqualBy = automatic

let inline listEqual = listEqualBy (=)
declare hol      target_rep function listEqual = infix `=`
declare isabelle target_rep function listEqual = infix `=`
declare coq      target_rep function listEqualBy = `list_equal_by`

instance forall 'a. Eq 'a => (Eq (list 'a))
  let (=) = listEqual
  let (<>) l1 l2 = not (listEqual l1 l2)
end
val zip : forall 'a 'b. list 'a -> list 'b -> list ('a * 'b) (* before combine *)
let rec zip l1 l2 = match (l1, l2) with
  | (x :: xs, y :: ys) -> (x, y) :: zip xs ys
  | _ -> []
end
declare termination_argument zip = automatic

declare isabelle target_rep function zip = `List.zip`
declare {ocaml;hol} rename function zip = list_combine
val unzip: forall 'a 'b. list ('a * 'b) -> (list 'a * list 'b)
let rec unzip l = match l with
  | [] -> ([], [])
  | (x, y) :: xys -> let (xs, ys) = unzip xys in (x :: xs, y :: ys)
end
declare termination_argument unzip = automatic

declare hol      target_rep function unzip = `UNZIP`\x20
declare isabelle target_rep function unzip = `list_unzip`"

lem_file facade "pervasives.lem" => "include import Basic_classes Bool Tuple List"
lem_file display "context/display11_8.lem" => "open import Pervasives
lemma unzip_zip:
   forall l1 l2. unzip (zip l1 l2) = (l1, l2)"

def sources := ((StandardClaims.Tuple.files.append lists).append facade).append display

noncomputable section

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def linked (isa : Bool) := sources.standardWith (target isa) (some Standard.fullPredicates)
  (by cases isa <;> lem_rfl)

def goal (isa : Bool) := namedObligation (linked isa).development ["Display11_8", "unzip_zip"]
  (by cases isa <;> lem_rfl)

def lefts : Ty 2 := .list (.param 0)
def rights : Ty 2 := .list (.param 1)
def pairs : Ty 2 := .list (.prod (.param 0) (.param 1))

def zipRef (isa : Bool) := (value? (linked isa).development ["Pervasives", "zip"]
  ⟨2, .arr lefts (.arr rights pairs)⟩).get (by cases isa <;> lem_rfl)

def unzipRef (isa : Bool) := (value? (linked isa).development ["Pervasives", "unzip"]
  ⟨2, .arr pairs (.prod lefts rights)⟩).get (by cases isa <;> lem_rfl)

theorem reexports (isa : Bool) :
    (zipRef isa).key = ["List", "zip"] ∧ (unzipRef isa).key = ["List", "unzip"] := by
  cases isa <;> constructor <;> lem_rfl

def zip (isa : Bool) (δ : TyEnv 2) :
    List (δ 0).carrier → List (δ 1).carrier → List ((δ 0).carrier × (δ 1).carrier) :=
  (zipRef isa).apply δ

def unzip (isa : Bool) (δ : TyEnv 2) :
    List ((δ 0).carrier × (δ 1).carrier) → List (δ 0).carrier × List (δ 1).carrier :=
  (unzipRef isa).apply δ

/-- The inferred Eq dictionaries precede the two universally bound lists. -/
def ctx : Ctx 2 4 :=
  let v : Ctx 2 1 := fun _ => rights
  ((v.push lefts).push (StandardClaims.Tuple.dict (.param 1))).push (StandardClaims.Tuple.dict (.param 0))

/-- Evaluate the actual sentence at this context. Decline a different
type arity, term arity or binder type. -/
def project {F : Fragment} (M : Interpretation F) :
    Sentence F → (δ : TyEnv 2) → @Env _ _ M.types δ ctx → Option Bool
  | ⟨2, 4, Γ, body⟩, δ, ρ =>
    if eq : ∀ i, Γ i = ctx i then
      some (@Term.eval _ M.types _ M.terms δ _ _ _ body (fun i => (eq i).symm ▸ ρ i))
    else none
  | _, _, _ => none

variable (isa : Bool)

abbrev model := Development.runtime (linked isa).development.world

def result (δ : TyEnv 2) (ρ : @Env _ _ (model isa).types δ ctx) :=
  project (model isa) (goal isa).claim.sentence δ ρ

end
end Silmaril.Logic.Lem.Shallow.Manual.Zip
