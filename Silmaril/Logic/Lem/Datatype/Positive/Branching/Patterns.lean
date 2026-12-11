module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Operators
public import Silmaril.Logic.Lem.Datatype.Link.Defs
public import Silmaril.Logic.Lem.Pattern.Resolver.Thms
import Silmaril.Logic.Lem.Datatype.Patterns.Specialization

/-! # Pattern inverses at every type instance of a branching datatype -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Labels.Realizes
open Core
variable {H : Header} {G : Group H} {C : Description} {L : Labels G C} [Carriers C] [View C] {D : TypeModel} {h : L.Realizes D}
  {F : Fragment} {M : Model F} (f : Pattern.Includes M h.model)
  {n : Nat} (ν : Sizes H.lengths) (i : H.Index) (c : G.Tag i) (σ : Fin H.params → Ty n)

def useOp {d} {Γ : Ctx n d} {a} (o : L.Op ν i c a) : Term F Γ (a.subst σ) :=
  .global ⟨_, f.hom _ (.op ν i c o), σ⟩

variable (δ : TyEnv n)

theorem eval_useOp {a} (o : L.Op ν i c a) :
    HEq ((useOp f ν i c σ o).value M δ) (h.model _ (.op ν i c o) (fun j => (σ j).denote δ)) := by
  change HEq ((Ref.mk (F := L.fragment) _ (.op ν i c o) σ).eval (M.reduct f.hom) δ) _
  rw [f.agrees]
  exact cast_heq _ _

theorem literal_at (hz : (G.layout i c).arity = 0) (x : Val δ ((H.self ν i).subst σ)) :
    (useOp f ν i c σ .test).value M δ x = true ↔ x = (useOp f ν i c σ (.literal hz)).value M δ :=
  Specialization.transferZero (congrArg HOL.Pointed.carrier ((H.self ν i).denote_subst σ δ))
    (eval_useOp f ν i c σ δ (.literal hz)) (eval_useOp f ν i c σ δ .test) (h.literal ν i c _ hz) x

theorem payload_at (hn : (G.layout i c).arity ≠ 0) (x : Val δ ((H.self ν i).subst σ))
    (y : Val δ ((Payload.type (L.args ν i c)).subst σ)) :
    x = (useOp f ν i c σ .make).value M δ y ↔
      (useOp f ν i c σ .test).value M δ x = true ∧ (useOp f ν i c σ .select).value M δ x = y :=
  Specialization.transfer (congrArg HOL.Pointed.carrier ((H.self ν i).denote_subst σ δ))
    (congrArg HOL.Pointed.carrier ((Payload.type (L.args ν i c)).denote_subst σ δ))
    (eval_useOp f ν i c σ δ .make) (eval_useOp f ν i c σ δ .test) (eval_useOp f ν i c σ δ .select)
    (h.payload ν i c _ hn) x y

variable [@Pattern.Observations D]

def constructor : Pattern.Constructor M ((H.self ν i).subst σ) :=
  if hz : (G.layout i c).arity = 0 then .constant {
    value := useOp f ν i c σ (.literal hz)
    test u := .app (useOp f ν i c σ .test) u
    law δ ρ u := literal_at f ν i c σ δ hz (u.eval M δ ρ) }
  else .applied ((G.layout i c).arity - 1) _ (useOp f ν i c σ .make) {
    test u := .app (useOp f ν i c σ .test) u
    select u := .app (useOp f ν i c σ .select) u
    law δ ρ u y := payload_at f ν i c σ δ hz (u.eval M δ ρ) y }

def head (id : G.ConstructorId) : Pattern.Head M n where
  arity := (G.layout id.1 id.2).arity
  instantiate t := do
    let inst ← H.instance? id.1 t
    return inst.eq ▸ constructor f inst.sizes id.1 id.2 inst.args

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Labels.Realizes
