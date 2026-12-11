module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Library.Structural.Source.Thms
public import Silmaril.Logic.Lem.Recursion.Unfold.Domain
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The open recursive body of List_extra.unfoldr -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold

open Core Library.Structural
open scoped Shallow
set_option maxRecDepth 40000

/-- Selected declarations from list.lem, maybe.lem and list_extra.lem
at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
def inputs := lem_files% [
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a",
  "maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a",
  "list_extra.lem" => "open import Maybe List
val     unfoldr: forall 'a 'b. ('a -> maybe ('b * 'a)) -> 'a -> list 'b
let rec unfoldr f x =
  match f x with
    | Just (y, x') ->
        y :: unfoldr f x'
    | Nothing ->
        []
  end"]

def sources : Elaboration.Sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) inputs
def file := inputs.val[2]'(by decide +kernel)
def binding : Recursion.Source.Binding :=
  (file.decls.findSome? fun d => match d.val with
    | .value (.recursive .all [b]) => some b
    | _ => none).get (by lem_rfl)
theorem name_eq : Recursion.Source.name binding = "unfoldr" := by lem_rfl

def rhs : Surface.Expr := ((Elaboration.bindingRhs binding).get (by lem_rfl)).2

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

/-- Cache the two linked imports for each selection. The recursive job
in the third file retains its pending type signature. -/
def holImports := (Shallow.success (Lem.Standard.linkFiles .hol (inputs.val.take 2)) (by lem_rfl)).val
def isaImports := (Shallow.success (Lem.Standard.linkFiles .isabelle (inputs.val.take 2)) (by lem_rfl)).val

def imports : (isa : Bool) →
    Σ p : Lem.Standard.Prepared (target isa), Elaboration.DevelopmentWith p.rules p.types (inputs.val.take 2)
  | false => holImports
  | true => isaImports

abbrev world (isa : Bool) := (imports isa).2.world
abbrev types (isa : Bool) := (imports isa).1.types
def runtime (isa : Bool) : @Model (types isa) (world isa).frag :=
  (world isa).runtimeAt (imports isa).2.files.extension.types_eq

def layout (isa : Bool) := (Shallow.success (Elaboration.layoutWith (imports isa).1.hooks.plan
  (target isa) default 200 (Elaboration.fileScope (imports isa).2.exports (world isa) file "List_extra")
  file.decls) (by cases isa <;> lem_rfl)).val

def scope (isa : Bool) := ((layout isa).val.2.findSome? fun job => match job with
    | .install s ⟨_, .value (.recursive ..)⟩ _ => some s
    | _ => none).get (by cases isa <;> lem_rfl)

/-- This is the sole recursive job in the third file and uses the binding
whose right-hand side is elaborated below. -/
theorem planned (isa : Bool) :
    ((layout isa).val.2.filterMap fun job => match job with
      | .install s ⟨_, .value (.recursive ts bs)⟩ _ => some (s, ts, bs)
      | _ => none) = [(scope isa, .all, [binding])] := by cases isa <;> lem_rfl

def args (i : Fin 1) : Ty 2 :=
  (Datatype.Template.arguments ([.prod (.param 1) (.param 0)] : List (Numeric.Ty 2 0)) i).erase Fin.elim0

def output : Ty 2 := .named Maybe.head Library.Structural.Source.sizes args
def producer : Ty 2 := .arr (.param 0) output
def ty : Ty 2 := .arr producer (.arr (.param 0) (.list (.param 1)))

theorem signature (isa : Bool) :
    (scope isa).pending.lookup "unfoldr" = some ⟨["a", "b"], ty⟩ := by
  cases isa <;> lem_rfl

abbrev OpenBody (isa : Bool) :=
  Elaboration.Checked (world isa) (scope isa).visible ["a", "b"] ["unfoldr"] (one ty) rhs.val ty

/-- Check the original right-hand side with its recursive name local.
This elaboration installs no global. -/
def check (isa : Bool) : Elaboration.Check (OpenBody isa) := do
  let b := imports isa
  let h := b.1.hooks.runGroup (world isa) b.2.files.extension.rules_eq b.2.files.extension.types_eq
  let go := Elaboration.synthUsing (world isa) h (scope isa).visible ["a", "b"] 120
  let u ← Spine.bindParameters go 2 ["unfoldr"] (one ty) rhs (some ty)
  Elaboration.requireType (ps := ["a", "b"]) rhs.span ty u

def holBody := (Shallow.success (check false) (by lem_rfl)).val
def isaBody := (Shallow.success (check true) (by lem_rfl)).val

/-- Reuse the checked term when evaluating an unfolding. -/
def body : (isa : Bool) → OpenBody isa
  | false => holBody
  | true => isaBody

open Library.Structural.Source (sizes)

def family (isa : Bool) := (imports isa).1.groups.families[0]'(by cases isa <;> decide +kernel)
def prior (isa : Bool) := (family isa).schema.header.old
theorem header_eq (isa : Bool) : (family isa).schema.header = Maybe.header (prior isa) := by cases isa <;> lem_rfl

abbrev Variant (P : Datatype.Adapter.Prepared) (old : List TypeCtor) :=
  Library.Structural.Source.Checked P (Maybe.header old) (Maybe.group old)

def variant (isa : Bool) : Variant (imports isa).1.groups (prior isa) :=
  ⟨family isa, by cases isa <;> lem_rfl, by cases isa <;> lem_rfl, header_eq isa,
    Library.Structural.Source.shape_injective (by cases isa <;> lem_rfl)⟩

def params (D : TypeModel) (δ : TyEnv 2) : TyEnv 1 := fun i => @Ty.denote _ D δ (args i)
abbrev State (δ : TyEnv 2) := (δ 0).carrier
abbrev Item (δ : TyEnv 2) := (δ 1).carrier

def reprAt {P : Datatype.Adapter.Prepared} {old : List TypeCtor} (c : Variant P old)
    (ν : Fin 0 → Nat) (α : TyEnv 1) : Option (α 0).carrier ≃ @Val _ P.types α ((Maybe.header old).self ν 0) :=
  (Maybe.view c.law α).symm.trans (Equiv.cast (congrArg (fun s => @Val _ P.types α ((Maybe.header old).self s 0))
    (Subsingleton.elim Fin.elim0 ν)))

def rep {P : Datatype.Adapter.Prepared} {old : List TypeCtor} (c : Variant P old) (δ : TyEnv 2) :
    Option (Item δ × State δ) ≃ @Val _ P.types δ output :=
  reprAt c sizes (params P.types δ)

abbrev Producer (isa : Bool) (δ : TyEnv 2) := State δ → @Val _ (types isa) δ output
abbrev Candidate (isa : Bool) (δ : TyEnv 2) := Producer isa δ → State δ → List (Item δ)

def next (isa : Bool) (δ : TyEnv 2) (f : Producer isa δ) (x : State δ) :
    Option (Item δ × State δ) :=
  (rep (variant isa) δ).symm (f x)

def step (isa : Bool) (δ : TyEnv 2) (g : Candidate isa δ) : Candidate isa δ :=
  letI := types isa
  (body isa).term.eval (runtime isa) δ ((emptyEnv δ).push g)

/-- Extend the unique finite outputs with independently supplied off-domain values. -/
noncomputable def solution (isa : Bool) (δ : TyEnv 2) (outside : Candidate isa δ) : Candidate isa δ :=
  fun f => complete (next isa δ f) (outside f)

/-- Every inhabited instance has a producer which repeats the initial state. -/
def repeatState (isa : Bool) (δ : TyEnv 2) : Producer isa δ :=
  fun x => rep (variant isa) δ (some ((δ 1).point, x))

end Silmaril.Logic.Lem.Recursion.Unfold
