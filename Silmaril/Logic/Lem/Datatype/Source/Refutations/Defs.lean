module

public import Silmaril.Logic.Lem.Datatype.Source.BackendTests
public import Silmaril.Logic.Lem.Datatype.Source.Check

/-! # Two obstructions checked on the constructor fields of an original group

Use the ordinary first pass and type formation before recursive field
classification or the search for inhabitants. Neither check installs a type.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.BackendTests
open Core
open Elaboration (Key)

abbrev self (p : Profile) (path : Key) (d : Surface.TypeDef) : p.Ty :=
  (p.nominal path d.name.val).body

def forms? (E : Env) (p : Profile) (x : Surface.Ty) (a : p.Ty) :
    Option (PLift (Forms E p x.val (.ty a))) := do
  let t ← (lowerType E p x).toOption
  if eq : t.val = a then some ⟨eq ▸ t.property⟩ else none

/-- No interpretation with two injective unary constructors at these
expanded field types. Arrows in Core range over the full function space. -/
def NoJointInjection (p : Profile) (a b c : p.Ty) : Prop :=
  ∀ (D : TypeModel) (ν : Sizes p.lengths.length) (δ : TyEnv p.types.length),
    letI := D
    ∀ (f : Val δ (a.erase ν) → Val δ (c.erase ν)) (g : Val δ (b.erase ν) → Val δ (c.erase ν)),
      Function.Injective f → ¬Function.Injective g

/-- The first constructor is irrelevant to the cardinality obstruction. -/
def ArrowObstruction (path : Key) (E : Env) (d : Surface.TypeDef) : Prop :=
  let p := profile d.params
  ∃ F c₁ c₂ c₃ x y, ∃ a b : p.Ty, DeclaresAll path E [d] F ∧
    d.body = .variant [c₁, (c₂, [x]), (c₃, [y])] ∧
    Forms F p x.val (.ty a) ∧ Forms F p y.val (.ty b) ∧ NoJointInjection p a b (self p path d)

def arrow? (path : Key) (E : Env) (d : Surface.TypeDef) : Option (PLift (ArrowObstruction path E d)) := do
  let F ← (declareAll path E [d]).toOption
  match e : d.body with
  | .variant [c₁, (c₂, [x]), (c₃, [y])] =>
    let p := profile d.params
    let c := self p path d
    let h ← forms? F.val p x .bool
    let k ← forms? F.val p y (.arr c c)
    return ⟨F.val, c₁, c₂, c₃, x, y, _, _, F.property, e, h.down, k.down,
      fun _ _ _ f g => noFullC3 f g⟩
  | _ => none

/-- Core carriers are pointed. Simultaneous induction is impossible
if both constructors require a child from the other carrier. -/
def NoInduction (p : Profile) (x y : p.Ty) : Prop :=
  ∀ (D : TypeModel) (ν : Sizes p.lengths.length) (δ : TyEnv p.types.length),
    letI := D
    let X := Val δ (x.erase ν)
    let Y := Val δ (y.erase ν)
    ∀ (n : Y → X) (o : X → Y), ¬ (∀ (P : X → Prop) (Q : Y → Prop),
      (∀ v, Q v → P (n v)) → (∀ u, P u → Q (o u)) → (∀ u, P u) ∧ (∀ v, Q v))

def MutualObstruction (path : Key) (E : Env) (x y : Surface.TypeDef) : Prop :=
  let p := profile x.params
  ∃ F n o a b, DeclaresAll path E [x, y] F ∧ profile y.params = p ∧
    x.body = .variant [(n, [a])] ∧ y.body = .variant [(o, [b])] ∧
    Forms F p a.val (.ty (self p path y)) ∧ Forms F p b.val (.ty (self p path x)) ∧
    NoInduction p (self p path x) (self p path y)

def mutual? (path : Key) (E : Env) (x y : Surface.TypeDef) :
    Option (PLift (MutualObstruction path E x y)) := do
  let F ← (declareAll path E [x, y]).toOption
  let p := profile x.params
  if eq : profile y.params = p then
    match ex : x.body, ey : y.body with
    | .variant [(n, [a])], .variant [(o, [b])] =>
      let h ← forms? F.val p a (self p path y)
      let k ← forms? F.val p b (self p path x)
      return ⟨F.val, n, o, a, b, F.property, eq, ex, ey, h.down, k.down,
        fun D ν δ f g ind => (emptyXY f g ind).1 ⟨(@Ty.denote _ D δ ((self p path x).erase ν)).point⟩⟩
    | _, _ => none
  else none

end Silmaril.Logic.Lem.Datatype.Source.BackendTests
