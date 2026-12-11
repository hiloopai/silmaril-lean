module

public import Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
public import Silmaril.Logic.Lem.Reconstruction.Language.Terms

/-! # No confusion, coverage and induction at specialized type heads -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
open Core
open Elaboration (Key Scope)
open Datatype.Source (profile)
open Pattern.Expression (packed pack)

variable {g : Store} {s : Scope} {ds : List Surface.TypeDef} {D : TypeModel} {n : Nat}

/-- Members of one group may have different arities. A recursive field
can change the type arguments, sizes or both. -/
structure Instance (ds : List Surface.TypeDef) (n : Nat) where
  d : {d // d ∈ ds}
  sizes : Numeric.Assignment (profile d.val.params).lengths.length
  types : Fin (profile d.val.params).types.length → Ty n

namespace Instance
variable (X : Instance ds n)

def parent (path : Key) : Ty n := .named (head path X.d) X.sizes X.types
abbrev Tag := Fin (ctors X.d).length
abbrev Slot (i : X.Tag) := Fin ((ctors X.d).get i).2.length
abbrev Field := Fin (fields X.d).length

def specialize (t : (profile X.d.val.params).Ty) : Ty n :=
  ((TupleShape.Symbolic.lower t).erase X.sizes).subst X.types

def args (a : Group g s ds) (i : X.Tag) (j : X.Slot i) : Ty n :=
  X.specialize ((a.ctor X.d i).args j)

def field (a : Group g s ds) (j : X.Field) : Ty n :=
  X.specialize ((a.field X.d j).args 0)

def key (path : Key) (i : X.Tag) := path ++ [((ctors X.d).get i).1.val]

end Instance

/-- Nullary constructors denote constants. All other introductions
use precisely the argument packing of the source pattern rule. -/
def introduce {δ : TyEnv n} (ops : @Patterns.Ops D n δ) (k : Key) (r : Ty n) :
    {m : Nat} → (ts : Ctx n m) → Env δ ts → Val δ r
  | 0, _, _ => ops.constant k r
  | _+1, ts, xs => ops.make k r (packed ts) (pack δ ts xs)

namespace Group
variable (a : Group g s ds) (I : Inputs D) (δ : TyEnv n) (X : Instance ds n)

abbrev Payload (D : TypeModel) := Σ i : X.Tag, @Curried.Args _ D _ δ (X.args a i)

def node (x : a.Payload δ X D) : Val δ (X.parent s.path) :=
  introduce (I.ops δ).patterns (X.key s.path x.1) _ (X.args a x.1) x.2

def read (x : Val δ (X.parent s.path)) (j : X.Field) : Val δ (X.field a j) :=
  (I.ops δ).patterns.field (s.key ((fields X.d).get j).1.val) _ _ x

/-- The exported curried symbol and the constructor tested by a pattern
have the same meaning, including after further type substitution. -/
def Equation (V : Valuation D a.publish) (i : X.Tag) : Prop :=
  let m := a.ctor X.d i
  let k := X.key s.path i
  let fn := Curried.curry δ (X.args a i) (X.parent s.path) (fun xs => a.node I δ X ⟨i, xs⟩)
  if (profile X.d.val.params).lengths.isEmpty then
    ∃ h : a.publish.known k ⟨_,m.binding.body.erase X.sizes⟩,
      HEq ((Ref.mk (F := a.publish.frag) _ ⟨k, h⟩ X.types).eval V.plain δ) fn
  else
    ∃ h : (Numeric.Class.signatures a.publish.numeric).lookup k = some m.signature,
      HEq ((Ref.mk (F := Qualified.fragment a.publish) _ (.family k m.signature h X.sizes (fun _ hc => nomatch hc)) X.types).eval V.qualified δ) fn

end Group

abbrev Value (D : TypeModel) (δ : TyEnv n) := Σ a : Ty n, @Val _ D δ a

/-- Traversal through built-in positive positions. A function field is
observed at every argument. Other nominal wrappers require separate laws. -/
inductive Within (D : TypeModel) (δ : TyEnv n) : Value D δ → Value D δ → Prop
  | self (x) : Within D δ x x
  | fst {a b x y z} : Within D δ z ⟨a,x⟩ → Within D δ z ⟨.prod a b,(x,y)⟩
  | snd {a b x y z} : Within D δ z ⟨b,y⟩ → Within D δ z ⟨.prod a b,(x,y)⟩
  | item {a x z} {xs : List (Val δ a)} : x ∈ xs → Within D δ z ⟨a,x⟩ → Within D δ z ⟨.list a,xs⟩
  | result {a b x z} {f : Val δ (.arr a b)} : Within D δ z ⟨b,f x⟩ → Within D δ z ⟨.arr a b,f⟩

/-- A descent first crosses a declared constructor or selector. -/
inductive Child (a : Group g s ds) (I : Inputs D) (δ : TyEnv n) : Value D δ → Value D δ → Prop
  | argument (X : Instance ds n) (c : a.Payload δ X D) (j : X.Slot c.1) {z} :
      Within D δ z ⟨X.args a c.1 j, c.2 j⟩ → Child a I δ z ⟨X.parent s.path, a.node I δ X c⟩
  | field (X : Instance ds n) (x : Val δ (X.parent s.path)) (j : X.Field) {z} :
      Within D δ z ⟨X.field a j, a.read I δ X x j⟩ → Child a I δ z ⟨X.parent s.path, x⟩

/-- Semantic obligations only. Opaque heads take their carriers from
`D`. Abbreviations are expanded in the declaration's lexical scope. -/
structure Group.Means (a : Group g s ds) (I : Inputs D) (V : Valuation D a.publish) : Prop where
  equation : ∀ {n} (δ : TyEnv n) (X : Instance ds n) i, a.Equation I δ X V i
  variants : ∀ {n} (δ : TyEnv n) (X : Instance ds n),
    (ctors X.d).length > 0 → Function.Bijective (a.node I δ X)
  records : ∀ {n} (δ : TyEnv n) (X : Instance ds n),
    (fields X.d).length > 0 → Function.Bijective (a.read I δ X)
  layouts : ∀ {n} (δ : TyEnv n) (X : Instance ds n) {ns} (r : Extras.RecordLayout ns (X.parent s.path)),
    X.d.val.body = .record r.fields → r.head = head s.path X.d → HEq r.types (X.field a) →
    r.Laws (I.ops δ).patterns.field (I.ops δ).records
  induction : ∀ {n} (δ : TyEnv n), WellFounded (Child a I δ)

end Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
