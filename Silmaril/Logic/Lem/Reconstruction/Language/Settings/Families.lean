module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Calls
public import Silmaril.Logic.Lem.Directives.Family.Semantics

/-! # Pattern family headers at every type and length specialization -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings
open Core Elaboration

/-- Saturation preserves the order of the two kinds of parameter. -/
def typeArgs (xs : List Surface.Param) : List Surface.Ty :=
  xs.map fun
    | .ty x => ⟨x.span, .var x.val⟩
    | .length x => ⟨x.span, .length ⟨x.span, .var x.val⟩⟩

namespace Families
open Directives.Family (Layout)

variable {g : Store} {k : Key} {n b : Nat} {D : TypeModel}

/-- A constructor or case function uses a real exported scheme. For
indexed heads the substitution includes a proof of all range constraints. -/
inductive Operation (g : Store) (k : Key) (n : Nat) where
  | plain (r : Ref g.frag n) (key : r.sym.val = k)
  | qualified (u : Qualified.Head g n) (key : u.application.key = k) (clear : u.Clear)

def Operation.publicScheme : Operation g k n → Scheme
  | .plain r _ => r.scheme
  | .qualified (.value _ q ..) .. => q.plain
  | .qualified (.method c i ..) .. => (c.signature i).plain
  | .qualified (.family _ q _ ν ..) .. => ⟨_, q.plain.scheme.body.erase ν⟩

def Operation.result : Operation g k n → Ty n
  | .plain r _ => r.type
  | .qualified u .. => u.application.result

def Operation.Args (δ : TyEnv n) : Operation g k n → Type
  | .plain .. => Unit
  | .qualified u .. => @Curried.Args _ D _ δ (fun i => (u.application.needs i).domain)

def Operation.value (M : @Model D g.frag) (Q : Model (Qualified.fragment g)) (δ : TyEnv n) :
    (u : Operation g k n) → u.Args (D := D) δ → Val δ u.result
  | .plain r _, _ => r.eval M δ
  | .qualified u .., xs =>
    Curried.uncurry δ _ _ (u.application.layout ▸ u.application.ref.eval Q δ) xs

structure Member (g : Store) (k : Key) (carrier : Ty n) where
  op : Operation g k n
  fields : List (Ty n)
  arity : fields.length = (Datatype.Adapter.argumentTypes op.publicScheme.body).length
  determined : ∀ i, Directives.Family.visible (Datatype.Adapter.resultType op.publicScheme.body) i
  typed : op.result = Ty.arrows fields.get carrier

def layout {keys : Fin b → Key} {carrier : Ty n} (ex : Bool)
    (ms : ∀ j, Member g (keys j) carrier) : Layout n b :=
  ⟨carrier, ex, fun j => (ms j).fields.length, fun j => (ms j).fields.get⟩

structure Case (g : Store) (k : Key) (l : Layout n b) (r : Ty n) where
  op : Operation g k n
  generic : Directives.Family.caseScheme l op.publicScheme
  typed : op.result = l.caseType r

/-- One header and one ordered list of canonical identities. Lem writes
no ranges here, so every width must have admissible members even if a
member's own signature has ranges. Hidden dictionaries remain separate
from the declared fields. -/
structure Registration (g : Store) (ns : Namespace) (ex : Bool) (id : Surface.Path)
    (xs : List Surface.Param) (paths : List Surface.Path) (elim : Option Surface.Path) where
  key : Key
  address : Directives.Linker.Address ns .ty id key
  unique : (xs.map Directives.paramKey).Nodup
  carrier : (Numeric.Source.partition xs).Ty
  formed : Numeric.Source.TypeIn ns (Numeric.Source.partition xs) (.app id (typeArgs xs)) carrier
  keys : Fin paths.length → Key
  named : ∀ i, Directives.Linker.Address ns .function (paths.get i) (keys i)
  distinct : (List.ofFn keys).Nodup
  members : ∀ ν {n} (σ : Fin (Numeric.Source.partition xs).types.length → Ty n) i,
    Member g (keys i) ((carrier.erase ν).subst σ)
  caseKey : (p : Surface.Path) → elim = some p → {k // Directives.Linker.Address ns .function p k}
  cases : ∀ p (has : elim = some p) ν {n} (σ : Fin (Numeric.Source.partition xs).types.length → Ty n)
    (r : Ty n), Case g (caseKey p has).val (layout ex (members ν σ)) r

namespace Registration
variable {ns ex id xs paths elim} (q : Registration g ns ex id xs paths elim)
  (ν : Numeric.Assignment (Numeric.Source.partition xs).sizes.length)
  (σ : Fin (Numeric.Source.partition xs).types.length → Ty n)
  (M : @Model D g.frag) (Q : Model (Qualified.fragment g)) (δ : TyEnv n)

abbrev atTypes := layout ex (q.members ν σ)

abbrev Dicts := ∀ i, (q.members ν σ i).op.Args (D := D) δ

def make (ds : q.Dicts ν σ (D := D) δ) (v : (q.atTypes ν σ).Payload (D := D) δ) :
    Val δ (q.atTypes ν σ).carrier :=
  let u := q.members ν σ v.1
  Curried.uncurry δ _ _ (u.typed ▸ u.op.value M Q δ (ds v.1)) v.2

def Realizes (ds : q.Dicts ν σ (D := D) δ) (r : Ty n) : Prop :=
  let l := q.atTypes ν σ
  let ctor := q.make ν σ M Q δ ds
  l.Separates δ ctor ∧ ∀ p (h : elim = some p),
    let u := q.cases p h ν σ r
    ∀ args, l.Computes δ ctor (u.typed ▸ u.op.value M Q δ args)

end Registration
end Families
end Silmaril.Logic.Lem.Reconstruction.Language.Settings
