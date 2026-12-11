module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Source
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Eval
public import Silmaril.Logic.Lem.Library.Collections.Map.Quantification.Tests

/-! # The same two-update application in the ordinary and native vocabularies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
open Core Elaboration Literals

/-- The key literals are checked at 36 and 16, respectively. No result
or mapping is indexed by the name of an assertion. -/
structure Test where
  q : Quant
  negative : Bool
  inverse : Bool
  first : Bool
  second : Bool
  deriving DecidableEq, Repr

def sign (b u : Bool) := if b then !u else u

variable (c : Test)
def Test.pred (_ : Nat) (v : Bool) := sign c.inverse v
def Test.table := Map.pairMap c.first c.second

def Test.value (r : Native.Reading) : Bool :=
  match r, c.q with
  | .corrected, .all => false
  | .corrected, .any => true
  | .entrywise, .all => c.pred 36 c.first && c.pred 16 c.second
  | .entrywise, .any => c.pred 36 c.first || c.pred 16 c.second

def Test.result (r : Native.Reading) : Bool := sign c.negative (c.value r)

variable {w : World} (i : Input w)

/-- The checker recovers the dictionaries without evaluating them. -/
structure Operands where
  dk : Literals.Closed w .bool
  dv : Literals.Closed w (dict .bool)
  m : Literals.Closed w tab
  law : i.v m = c.table

theorem operatorType : sig.body.subst (args₂ .nat .bool) = qualified (n := 0) .nat .bool :=
  congrArg (fun t : Ty 0 => Ty.arr .bool ((dict .bool).arr ((predTy .nat .bool).arr (t.arr .bool))))
    (subst_map K V (args₂ .nat .bool))

def operator (f : Definition i c.q) : Literals.Closed w (qualified .nat .bool) :=
  (Ref.mk sig f.symbol.sym (args₂ .nat .bool)).term operatorType

def application (f : Definition i c.q) (x : Operands c i) : Literals.Closed w .bool :=
  letI := types i.base
  let v := lem_app% (operator c i f) [x.dk, x.dv, .lam (.lam (polar i c.inverse (.var 0))), x.m]
  if c.negative then i.L.neg v else v

namespace Native
open Standard.VerifiedTargets.Emitted

abbrev instanceNB : Instance := ⟨.nat, .bool, tab⟩

/-- Finite-map and partial-function interpretations of the nominal map
operator. Only the former cuts down the representable graphs. -/
def finiteMeaning : mapHead.Meaning := fun _ a =>
  ⟨Finmap (fun _ : (a 0).carrier => (a 1).carrier), ∅⟩

abbrev hol4Types := TypeModel.unit.bind mapHead finiteMeaning
abbrev isabelleTypes := TypeModel.unit.bind mapHead mapMeaning

def hol4Tables (k v : Ty 0) [DecidableEq (Value hol4Types k)] :
    Tables ⟨k, v, mapTy k v⟩ hol4Types :=
  let T := Finmap (fun _ : Value hol4Types k => Value hol4Types v)
  ⟨Map.read (K := Value hol4Types k), (∅ : T),
    fun x y m => @Finmap.insert (Value hol4Types k) (fun _ => Value hol4Types v) _ x y m⟩

def isabelleTables (k v : Ty 0) [DecidableEq (Value isabelleTypes k)] :
    Tables ⟨k, v, mapTy k v⟩ isabelleTypes :=
  ⟨id, Map.empty, Map.insert⟩

theorem hol4_representable (k v : Ty 0) [DecidableEq (Value hol4Types k)]
    (m : Map.Table (Value hol4Types k) (Value hol4Types v)) :
    (Map.domain m).Finite ↔ ∃! t, (hol4Tables k v).read t = m :=
  Map.finite_domain_iff m

abbrev hol := @hol4Tables .nat .bool Nat.decEq
abbrev isa := @isabelleTables .nat .bool Nat.decEq

variable {D : TypeModel} (B : Tables instanceNB D)

structure Updates : Prop where
  empty : B.read B.empty = Map.empty
  update : ∀ (k : Nat) (v : Bool) m, B.read (B.update k v m) = Map.insert k v (B.read m)

theorem hol_updates : Updates hol :=
  ⟨Map.read_empty (K := Nat), fun k v m => Map.read_insert (K := Nat) m k v⟩
theorem isa_updates : Updates isa := ⟨rfl, fun _ _ _ => rfl⟩

abbrev Expr := Standard.VerifiedTargets.Emitted.Closed (F instanceNB)
def numeral : Nat → Expr .nat
  | 0 => atom instanceNB .zero
  | n+1 => .app (atom instanceNB .suc) (numeral n)

def write (isabelle : Bool) (k : Nat) (v : Bool) (m : Expr tab) : Expr tab :=
  if isabelle then lem_app% (atom instanceNB .update) [numeral k, .bool v, m]
  else lem_app% (atom instanceNB .fupdate) [m, lem_app% (atom instanceNB .pair) [numeral k, .bool v]]

def signed {d} {Γ : Ctx 0 d} (neg : Bool) (v : Term (F instanceNB) Γ .bool) : Term (F instanceNB) Γ .bool :=
  if neg then .app (atom instanceNB .neg) v else v

def assertion (isabelle : Bool) (r : Reading) : Expr .bool :=
  let m := write isabelle 36 c.first (write isabelle 16 c.second (atom instanceNB .empty))
  signed c.negative (lem_app% (lower instanceNB isabelle r c.q) [.lam (.lam (signed c.inverse (.var 0))), m])

end Native

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
