module

public import Silmaril.Logic.Lem.Datatype.Link.Defs
public import Silmaril.Logic.Lem.Pattern.Resolver.Thms
import Silmaril.Proofs.Logic.Lem.Datatype.Patterns

/-! # Instantiated constructor inverses for the Lem pattern compiler -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Group
open Core

variable {H : Header} {G : Group H} {I : TypeModel} {h : G.Realizes I}
  {F : Fragment} {M : Model F} (f : Pattern.Includes M h.model)
  {n : Nat} (ν : Sizes H.lengths) (i : H.Index) (c : G.Tag i) (σ : Fin H.params → Ty n)

def useOp {d : Nat} {Γ : Ctx n d} {a : Ty H.params} (o : G.Op ν i c a) :
    Term F Γ (a.subst σ) :=
  (o.term σ).map f.hom

theorem literal_at (hz : (G.layout i c).arity = 0) (δ : TyEnv n)
    (x : Val δ ((H.self ν i).subst σ)) :
    (useOp f ν i c σ .test).value M δ x = true ↔
      x = (useOp f ν i c σ (.literal hz)).value M δ :=
  Proofs.literal f ν i c σ δ hz x

theorem payload_at (hn : (G.layout i c).arity ≠ 0) (δ : TyEnv n)
    (x : Val δ ((H.self ν i).subst σ)) (y : Val δ ((G.payload ν i c).subst σ)) :
    x = (useOp f ν i c σ .make).value M δ y ↔
      (useOp f ν i c σ .test).value M δ x = true ∧ (useOp f ν i c σ .select).value M δ x = y :=
  Proofs.payload f ν i c σ δ hn x y

variable {d : Nat} {Γ : Ctx n d}

def read (r : G.FieldId) (x : Term F Γ ((H.self ν r.index).subst σ)) :
    Term F Γ ((G.args ν r.index r.record.tag r.slot).subst σ) :=
  .app (useOp f ν r.index r.record.tag σ (.get r.slot)) x

def write (r : G.FieldId) (x : Term F Γ ((H.self ν r.index).subst σ))
    (v : Term F Γ ((G.args ν r.index r.record.tag r.slot).subst σ)) :
    Term F Γ ((H.self ν r.index).subst σ) :=
  .app (.app (useOp f ν r.index r.record.tag σ (.set r.slot)) x) v

theorem read_write (r : G.FieldId) (x : Term F Γ ((H.self ν r.index).subst σ))
    (v : Term F Γ ((G.args ν r.index r.record.tag r.slot).subst σ))
    (δ : TyEnv n) (ρ : Env δ Γ) :
    (read f ν σ r (write f ν σ r x v)).eval M δ ρ = v.eval M δ ρ :=
  (Proofs.field f ν r.index r.record.tag σ δ r.record.single r.slot).1 _ _

theorem write_read (r : G.FieldId) (x : Term F Γ ((H.self ν r.index).subst σ))
    (δ : TyEnv n) (ρ : Env δ Γ) :
    (write f ν σ r x (read f ν σ r x)).eval M δ ρ = x.eval M δ ρ :=
  (Proofs.field f ν r.index r.record.tag σ δ r.record.single r.slot).2 _

variable [@Pattern.Observations I]

def constant (hz : (G.layout i c).arity = 0) : Pattern.Constant M ((H.self ν i).subst σ) where
  value := useOp f ν i c σ (.literal hz)
  test u := .app (useOp f ν i c σ .test) u
  law δ ρ u := literal_at f ν i c σ hz δ (u.eval M δ ρ)

def view (hn : (G.layout i c).arity ≠ 0) :
    Pattern.View M (.ctor (useOp f ν i c σ .make)) where
  test u := .app (useOp f ν i c σ .test) u
  select u := .app (useOp f ν i c σ .select) u
  law δ ρ u y := payload_at f ν i c σ hn δ (u.eval M δ ρ) y

def constructor : Pattern.Constructor M ((H.self ν i).subst σ) :=
  if hz : (G.layout i c).arity = 0 then .constant (constant f ν i c σ hz)
  else .applied ((G.layout i c).arity - 1) _ _ (view f ν i c σ hz)

def head (id : G.ConstructorId) : Pattern.Head M n where
  arity := (G.layout id.1 id.2).arity
  instantiate t := do
    let inst ← H.instance? id.1 t
    return inst.eq ▸ constructor f inst.sizes id.1 id.2 inst.args

def member (id : G.FieldId) : Pattern.Member M ((H.self ν id.index).subst σ) where
  key := H.modulePath ++ [id.record.label id.slot]
  type := (G.args ν id.index id.record.tag id.slot).subst σ
  field.get := useOp f ν id.index id.record.tag σ (.get id.slot)
  field.select u := read f ν σ id u
  field.law _ _ _ := rfl

def memberAt (id : G.FieldId) (t : Ty n) : Option (Pattern.Member M t) := do
  let inst ← H.instance? id.index t
  return inst.eq ▸ member f inst.sizes inst.args id

/-- Install views in an existing resolver. Qualification, visibility and shadowing
of imported names are supplied separately for constructors and record fields. -/
def resolver (R : Pattern.Resolver M n) (ctorKey fieldKey : Surface.Path → Option Elaboration.Key) :
    Pattern.Resolver M n :=
  { R with
    head? p := match ctorKey p >>= G.constructor? with
      | some id => some (head f id)
      | none => R.head? p
    member? p t := match fieldKey p >>= G.field? with
      | some id => memberAt f id t
      | none => R.member? p t }

end Silmaril.Logic.Lem.Datatype.Group
