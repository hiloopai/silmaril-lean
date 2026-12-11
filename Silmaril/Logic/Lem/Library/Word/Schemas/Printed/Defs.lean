module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Check

/-! # Typed readings of the five quantified propositions stored in HOL4 and Isabelle -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed
open Core Elaboration
open Standard.VerifiedTargets.Emitted (Fields typeFields)
open scoped Core

/-- These are roles in the two kernel propositions. Each points to an
installed symbol or a primitive from the link. No constants are added. -/
inductive Import : Scheme → Type where
  | pad : Import ⟨0, .arr .nat (seq.arr bits)⟩
  | pack : Import ⟨0, bits.arr (opt seq)⟩
  | read : Import ⟨0, signed.arr int⟩
  | write : Import ⟨0, int.arr signed⟩
  | decode : Import ⟨0, seq.arr int⟩
  | encode : Import ⟨0, (opt .nat).arr (int.arr seq)⟩
  | len : Import ⟨1, α.list.arr .nat⟩
  | null : Import ⟨1, α.list.arr .bool⟩
  | rev : Import ⟨1, α.list.arr α.list⟩
  | skip : Import ⟨1, (α.arr .bool).arr (α.list.arr α.list)⟩
  | empty : Import ⟨1, (opt α).arr .bool⟩
  | none : Import ⟨1, opt α⟩
  | eq : Import Basic.Op.structural.scheme
  | all : Import ⟨1, (α.arr .bool).arr .bool⟩
  | pair : Import ⟨2, .arr (.param 0) (.arr (.param 1) (.prod (.param 0) (.param 1)))⟩
  | nil : Import ⟨1, .list α⟩

abbrev F := Fragment.mk Import
variable {w : World} (e : Exports w)

def resolve : Hom F w.frag
  | _, .pad => e.pad.val
  | _, .pack => e.pack.val
  | _, .read => e.read.val
  | _, .write => e.write.val
  | _, .decode => e.decode.val
  | _, .encode => e.encode.val
  | _, .len => e.len.val
  | _, .null => e.null.val
  | _, .rev => e.rev.val
  | _, .skip => e.skip.val
  | _, .empty => e.empty.val
  | _, .none => e.none.val
  | _, .eq => e.eq.val
  | _, .all => letI := w.types; e.Q.hom _ .all
  | _, .pair => w.data _ .pair
  | _, .nil => w.lists _ .nil

def word (isa : Bool) := if isa then "Lem_word" else "lem_word"

/-- Qualified identities in the five stored native theorems. -/
def name (isa : Bool) : {s : Scheme} → Import s → Key
  | _, .pad => [word isa, "boolListFrombitSeq"]
  | _, .pack => [word isa, "bitSeqFromBoolList"]
  | _, .read => [word isa, "integerFromBoolList"]
  | _, .write => [word isa, "boolListFromInteger"]
  | _, .decode => [word isa, "integerFromBitSeq"]
  | _, .encode => [word isa, "bitSeqFromInteger"]
  | _, .len => if isa then ["Nat", "size_class.size"] else ["list", "LENGTH"]
  | _, .null => if isa then [] else ["list", "NULL"]
  | _, .rev => if isa then ["List", "rev"] else ["list", "REVERSE"]
  | _, .skip => [if isa then "Lem_list" else "lem_list", "dropWhile"]
  | _, .empty => if isa then [] else ["option", "IS_NONE"]
  | _, .none => if isa then ["Option", "option.None"] else ["option", "NONE"]
  | _, .eq => if isa then ["HOL", "eq"] else ["min", "="]
  | _, .all => if isa then ["HOL", "All"] else ["bool", "!"]
  | _, .pair => if isa then ["Product_Type", "Pair"] else ["pair", ","]
  | _, .nil => if isa then ["List", "list.Nil"] else []

variable {n m : Nat} {Γ : Ctx n m} {a : Ty n}

def atType {a : Ty 1} (op : Import ⟨1, a⟩) (b : Ty n) : Term F Γ (a.subst (fun _ => b)) :=
  .global ⟨_, op, fun _ => b⟩
def fixed {a : Ty 0} {Γ : Ctx 0 m} (op : Import ⟨0, a⟩) : Term F Γ a :=
  (Ref.mk _ op Ty.param).term a.subst_id
def all (a : Ty n) (b : Term F (Γ.push a) .bool) : Term F Γ .bool := (atType .all a).app (.lam b)
def eq (a : Ty n) (x y : Term F Γ a) : Term F Γ .bool := lem_app% (atType .eq a) [x, y]
def length : Closed F .bool :=
  all .nat (all seq (eq .nat ((atType .len .bool).app (lem_app% (fixed .pad) [.var 1, .var 0])) (.var 1)))
def packed (isa : Bool) : Closed F .bool :=
  let xs : Term F (Ctx.push Fin.elim0 bits) bits := .var 0
  let z := (fixed .pack).app xs
  all bits (if isa then eq .bool (eq (opt seq) z (atType .none seq)) (eq bits xs (atType .nil .bool))
    else eq .bool ((atType .empty seq).app z) ((atType .null .bool).app xs))
def integer : Closed F .bool :=
  all int (eq int ((fixed .read).app ((fixed .write).app (.var 0))) (.var 0))
def unbounded : Closed F .bool :=
  all int (eq int ((fixed .decode).app (lem_app% (fixed .encode) [atType .none .nat, .var 0])) (.var 0))

abbrev ctx := ((Ctx.push Fin.elim0 .bool).push bits).push α
/-- Isabelle eta-expands the equality predicate. Both kernels retain
the unused polymorphic binder between the list and predicate arguments. -/
def same (isa : Bool) : Term F ctx (.arr .bool .bool) :=
  if isa then .lam (eq .bool (.var 3) (.var 0)) else (atType .eq .bool).app (.var 2)
def trim (isa : Bool) : Term F ctx .bool :=
  let rd : Term F ctx (signed.arr int) := .global ⟨_, Import.read, Fin.elim0⟩
  let wr : Term F ctx (int.arr signed) := .global ⟨_, Import.write, Fin.elim0⟩
  let pair : Term F ctx (.arr .bool (bits.arr signed)) := .global ⟨_, Import.pair, args₂ .bool bits⟩
  let rev : Term F ctx (bits.arr bits) := atType .rev .bool
  let zs := rev.app (lem_app% (atType .skip .bool) [same isa, rev.app (.var 1)])
  eq signed (wr.app (rd.app (lem_app% pair [.var 2, .var 1]))) (lem_app% pair [.var 2, zs])

def matrix (isa : Bool) : Law → Sentence F
  | .length => length.close
  | .nothing => (packed isa).close
  | .integer => integer.close
  | .trim => (all .bool (all bits (all α (trim isa)))).close
  | .unbounded => unbounded.close

/-- Extend the ground field notation at the exact nominal type and
parameter of these matrices. Only the five complete rows are accepted. -/
def types (isa : Bool) : Ty n → Fields
  | .param i => if i.val != 0 then ["unsupported"] else
      if isa then ["typevar", "'a", "0", "HOL.type"] else ["typevar", "'a"]
  | .list a => "list" :: types isa a
  | .prod a b => "prod" :: types isa a ++ types isa b
  | .arr a b => "arr" :: types isa a ++ types isa b
  | .named ⟨["Word"], "bitSequence", 0, 0⟩ .. => ["bitSequence"]
  | .named ⟨["Maybe"], "maybe", 1, 0⟩ _ args => "option" :: types isa (args 0)
  | .bool => typeFields .bool
  | .nat => typeFields .nat
  | .named ⟨["Num"], "integer", 0, 0⟩ .. => typeFields int
  | _ => ["unsupported"]

def render (isa : Bool) : {m : Nat} → Core.Linked F n m → Fields
  | _, .bool b => [if b then "true" else "false"]
  | _, .var i => ["bound", ["0", "1", "2", "3"][i.val]?.getD "unsupported"]
  | _, .global r => "const" :: name isa r.sym ++ types isa r.type
  | _, .app f x => "app" :: render isa f ++ render isa x
  | _, .lam a b => "abs" :: types isa a ++ render isa b

def row (isa : Bool) (a : Law) :=
  [if isa then "isabelle" else "hol", "claim",
    if isa then "Lem_wordAuxiliary" else "lem_wordAuxiliary", a.name, "bool"] ++
    render isa (matrix isa a).body.erase

/-- Check the entire qualified expression and binder types at the
given label. The result is the Core sentence whose syntax was compared. -/
def decode (isa : Bool) (a : Law) (xs : Fields) : Option (Sentence F) :=
  if xs = row isa a then some (matrix isa a) else none

abbrev M := (Development.runtime w).reduct (resolve e)
abbrev run : @Model w.types F := (M e).terms
abbrev ev (δ : TyEnv n) (ρ : @Env _ _ w.types δ Γ) {a} (u : Term F Γ a) :=
  @Term.eval _ w.types _ (run e) δ _ _ _ u ρ

abbrev noneVal {D : TypeModel} (r : @Model D w.frag) := r _ e.none.val (fun _ => @Ty.denote 0 D Fin.elim0 seq)
def NoneLaw {D : TypeModel} (r : @Model D w.frag) :=
  ∀ xs, (project e r).pack xs = noneVal e r ↔ xs = []

def HoldsAt (p : Sentence F) (δ : TyEnv p.params) :=
  ∀ ρ, ev e δ ρ p.body = true

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed
