module

public import Silmaril.Logic.HOL4.FromLem.Family.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Equations
public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Library.Lists.Extra.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Ordinary partial list selectors in both Standard links -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Extra.Literal
open Core Elaboration
open scoped Shallow

/-- Declarations from library/assert_extra.lem and library/list_extra.lem
at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
def files := lem_files% ["assert_extra.lem" =>
"val failwith: forall 'a. string -> 'a
declare hol      target_rep function failwith = `failwith`
declare isabelle target_rep function failwith = `failwith`",
"list_extra.lem" =>
"open import Assert_extra
val head : forall 'a. list 'a -> 'a
let head l = match l with | x::xs -> x | [] -> failwith \"List_extra.head of empty list\" end
declare compile_message head = \"head is only defined on non-empty list and should therefore be avoided. Use matching instead and handle the empty case explicitly.\"
declare hol      target_rep function head = `HD`
declare isabelle target_rep function head = `List.hd`
val tail : forall 'a. list 'a -> list 'a
let tail l = match l with | x::xs -> xs | [] -> failwith \"List_extra.tail of empty list\" end
declare compile_message tail = \"tail is only defined on non-empty list and should therefore be avoided. Use matching instead and handle the empty case explicitly.\"
declare hol      target_rep function tail = `TL`
declare isabelle target_rep function tail = `List.tl`"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def project (isa : Bool) := files.standard (target isa) (by cases isa <;> lem_rfl)
abbrev elt : Ty 1 := .param 0
abbrev hdType := elt.list.arr elt
abbrev tlType := elt.list.arr elt.list

def hd (isa : Bool) := (Shallow.value? (project isa).development ["List_extra", "head"] ⟨1, hdType⟩).get
  (by cases isa <;> lem_rfl)

def tl (isa : Bool) := (Shallow.value? (project isa).development ["List_extra", "tail"] ⟨1, tlType⟩).get
  (by cases isa <;> lem_rfl)

def publishesFailure : Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.key "failwith" = Adapter.Symbol.failwith.key ∧
      p = Adapter.Symbol.failwith.publication)
  | _ => false

abbrev world (isa : Bool) := (project isa).development.world

/-- The primitive clauses common to HD/TL and List.hd/List.tl. -/
inductive Clause where
  | headCons | tailCons | tailNil

def Clause.ty : Clause → Ty 1
  | .headCons => elt.arr hdType
  | .tailCons => elt.arr tlType
  | .tailNil => elt.list

def cons (isa : Bool) : Term (world isa).frag ((Ctx.push Fin.elim0 elt).push elt.list) elt.list :=
  .app (.app ((Core.Lists.cons elt).map (world isa).lists) (.var 1)) (.var 0)

def sides (isa : Bool) (j : Clause) :
    let t := Term (world isa).frag Fin.elim0 j.ty
    t × t :=
  match j with
  | .headCons => (.lam (.lam (.app (Indreln.Binders.global (hd isa).symbol) (cons isa))), .lam (.lam (.var 1)))
  | .tailCons => (.lam (.lam (.app (Indreln.Binders.global (tl isa).symbol) (cons isa))), .lam (.lam (.var 0)))
  | .tailNil =>
    let nil := (Core.Lists.nil elt).map (world isa).lists
    (.app (Indreln.Binders.global (tl isa).symbol) nil, nil)

def isabelleStmt (isa : Bool) (j : Clause) := ToIsabelle.comparison (sides isa j).1 (sides isa j).2

def hol4Stmt {isa} {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
    (L : HOL4.FromLem.Link B (world isa).frag S) (j : Clause) (σ : Fin 1 → HOL4.Ty O 0) : HOL4.Sentence S :=
  .eq ((HOL4.FromLem.closed L (sides isa j).1).subst σ) ((HOL4.FromLem.closed L (sides isa j).2).subst σ)

variable {isa : Bool} {I : TypeModel} (M : Model (world isa).frag)

def Completion : Prop :=
  ∀ (δ : TyEnv 1), ∃ bad : (δ 0).carrier,
    M _ (hd isa).symbol δ = Extra.head bad ∧ M _ (tl isa).symbol δ = @List.tail (δ 0).carrier

abbrev types (isa : Bool) := (project isa).prepared.types
def runtime (isa : Bool) : @Model (types isa) (world isa).frag :=
  (world isa).runtimeAt (project isa).development.files.extension.types_eq

end Silmaril.Logic.Lem.Library.Lists.Extra.Literal
