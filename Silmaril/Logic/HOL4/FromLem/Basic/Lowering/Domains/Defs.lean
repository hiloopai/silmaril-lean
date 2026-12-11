module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Thms
public import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Thms
public import Silmaril.Logic.HOL4.FromLem.Word.Thms

@[expose] public section

/-! # The six comparisons in tests/hol4/domains.lem -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains

open Lem

def maybe {n} (a : Core.Ty n) : Core.Ty n :=
  .named HOL4.FromLem.Datatype.Maybe.decl.head Fin.elim0 (fun _ => a)

def callback : Core.Ty 1 := .arr .nat (maybe (.list (.param 0)))

inductive Op where
  | optional | sameNat | sameList | callbacks | word (w : Word.Width)
  deriving DecidableEq

def label : Op → String
  | .optional => "optional"
  | .sameNat => "sameNat"
  | .sameList => "sameList"
  | .callbacks => "callbacks"
  | .word .w32 => "distinctWord"
  | .word .w64 => "equalLong"

def arity : Op → Nat
  | .callbacks => 1
  | _ => 0

def neg (i : Op) := i == .word .w32

def dict : Op → Bool
  | .sameList | .callbacks => false
  | _ => true

def tyOf : (i : Op) → Core.Ty (arity i)
  | .optional => maybe .bool
  | .sameNat => .nat
  | .sameList => .list .bool
  | .callbacks => callback
  | .word w => w.ty

def source (i : Op) : Elaboration.Key := ["Domains", label i]
def name (i : Op) : QName := ⟨"domains", label i⟩

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)

def checked (i : Op) := Comparator.Checked d (tyOf i) (source i) (name i) (neg i)

def inspect (i : Op) : Option (checked d i) :=
  Comparator.check d (tyOf i) (source i) (name i) (neg i) (dict i)

/-- Recover the original option printer using the shared structural-library recognizer. -/
def optionPrinter : Elaboration.Job → Bool
  | .install s x p =>
    match Lem.Library.Structural.identify .hol s x.val with
    | some (.ty .maybe) => p == (Lem.Library.Structural.Site.ty .maybe).publication
    | _ => false
  | _ => false

structure Accepted where
  optionSite : d.development.files.jobs.any optionPrinter
  natSite : d.development.files.jobs.any (Word.printer "nat")
  printers : ∀ w : Word.Width, d.development.files.jobs.any w.printer
  comparisons : ∀ i, checked d i

def check : Option (Accepted d) := do
  let jobs := d.development.files.jobs
  if h : jobs.any optionPrinter ∧ jobs.any (Word.printer "nat") ∧
      jobs.any Word.Width.w32.printer ∧ jobs.any Word.Width.w64.printer then
    let a ← inspect d .optional
    let n ← inspect d .sameNat
    let l ← inspect d .sameList
    let c ← inspect d .callbacks
    let x ← inspect d (.word .w32)
    let y ← inspect d (.word .w64)
    return ⟨h.1, h.2.1, fun w => match w with | .w32 => h.2.2.1 | .w64 => h.2.2.2,
      fun i => match i with
      | .optional => a
      | .sameNat => n
      | .sameList => l
      | .callbacks => c
      | .word .w32 => x
      | .word .w64 => y⟩
  else none

variable {d} {O : TypeOps} (B : Library O)
  (unused : O HOL4.FromLem.Datatype.Maybe.head = none)

abbrev pin := HOL4.FromLem.Datatype.Maybe.pin B unused

variable (free : Word.free (pin B unused).ops)

def library := Word.library (pin B unused).library free

def target : (i : Op) → Ty (Word.ops (pin B unused).ops) (arity i)
  | .word w => Word.wordTy (pin B unused).ops w.level
  | i => ty (library B unused free) (tyOf i)

/-- The option name stays pinned after adding the Cartesian operators. -/
theorem option_type {n} (a : Core.Ty n) :
    ty (library B unused free) (maybe a) =
      .arg (.op HOL4.FromLem.Datatype.Maybe.head 1 rfl (by decide)) (ty (library B unused free) a) := rfl

def fresh (i : Op) : FreshName (Product.sig (library B unused free)) :=
  ⟨name i, by unfold name QName.external; simp, rfl⟩

theorem covers (i : Op) : ∀ j, j ∈ (cmpTy (target B unused free i)).vars := by
  cases i <;> first | exact fun j => (show Fin 0 from j).elim0 | change ∀ j : Fin 1, j ∈ [0, 0]; decide

def decl (i : Op) := Comparator.atType (target B unused free i) (fresh B unused free i) (neg i)
  (covers B unused free i)

variable (H : Families (pin B unused).ops)
  (std : @FromLem.Standard _ d.development.world.types (pin B unused).library H)

/-- Use the Cartesian bijection on words and the Standard identification elsewhere. -/
def representation (i : Op) (σ : Fin (arity i) → Ty (Word.ops (pin B unused).ops) 0) :
    @Core.Val _ d.development.world.types (params (Word.families H) σ) (tyOf i) ≃
      Value (Word.families H) ((target B unused free i).subst σ) :=
  match i with
  | .word .w32 => Word.encode H d (params (Word.families H) σ) .w32
  | .word .w64 => Word.encode H d (params (Word.families H) σ) .w64
  | .optional => Equiv.cast (value_ty (Word.standard H free std) σ (tyOf .optional)).symm
  | .sameNat => Equiv.cast (value_ty (Word.standard H free std) σ (tyOf .sameNat)).symm
  | .sameList => Equiv.cast (value_ty (Word.standard H free std) σ (tyOf .sameList)).symm
  | .callbacks => Equiv.cast (value_ty (Word.standard H free std) σ (tyOf .callbacks)).symm

/-- The named function on *all* target arguments, including at higher-order instances. -/
def Realizes (cs : Accepted d) (K : KernelModel (Word.ops (pin B unused).ops)) (i : Op) : Prop :=
  letI := K.families.toHOL
  letI := K.terms
  let f := decl B unused free i
  ∀ (σ : Fin (arity i) → Ty _ 0) (ν : HOL.FreeEnv _),
    ∃ v, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (f.ref (Γ := []) σ).lower.tm (f.scheme.type.subst σ).lower v ∧
      HEq v ((cs.comparisons i).via _ (representation B unused free H std i σ))

/-- Qualified operators in prefix order with their arities. Parameters use scheme order. -/
def typeFields {O n k} : Fam O n k → List String
  | .op q k .. => [q.thy, q.name, toString k]
  | .arg f a => typeFields f ++ typeFields a
  | .var j => ["param", toString j.val]
  | .bool => ["min", "bool", "0"]
  | .ind => ["min", "ind", "0"]
  | .arr a b => ["min", "fun", "2"] ++ typeFields a ++ typeFields b

/-- No nominal-name supply is needed to check these six resolved types. -/
def fields (i : Op) : List String :=
  let node := fun (thy name : String) (arity : Nat) => [thy, name, toString arity]
  let b := ["min", "bool", "0"]
  let arr := ["min", "fun", "2"]
  let a := match i with
    | .optional => node "option" "option" 1 ++ b
    | .sameNat => node "num" "num" 0
    | .sameList => node "list" "list" 1 ++ b
    | .callbacks => arr ++ node "num" "num" 0 ++ node "option" "option" 1 ++
      node "list" "list" 1 ++ ["param", toString (0 : Nat)]
    | .word w => typeFields (Word.wordTy (fun _ => none) w.level)
  ["domains", label i, if neg i then "<>" else "="] ++ arr ++ a ++ arr ++ a ++ b

theorem fields_eq {O : TypeOps} (B : Library O) (unused : O HOL4.FromLem.Datatype.Maybe.head = none)
    (free : Word.free (pin B unused).ops) (i : Op) :
    let f := decl B unused free i
    fields i = [f.key.thy, f.key.name, if neg i then "<>" else "="] ++ typeFields f.scheme.type := by
  rcases i with _ | _ | _ | _ | (_ | _) <;> rfl

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains
