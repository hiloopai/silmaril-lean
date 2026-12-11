module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Operators
public import Silmaril.Logic.Lem.Datatype.Link.Defs
public import Silmaril.Logic.Lem.Pattern.Resolver.Thms
import Silmaril.Logic.Lem.Datatype.Patterns.Specialization

/-! # Pattern inverses at every type instance of a branching datatype -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Labels.Realizes
open Core
variable {H : Header} {G : Group H} {P : Profiles} {C : Description P} {L : Labels G C} [Carriers C] [View C] {D : TypeModel} {h : L.Realizes D}
  {F : Fragment} {M : Model F} (f : Pattern.Includes M h.model)
  {n : Nat} (i : H.Index) (ν : Sizes (P.site H i).lengths) (c : G.Tag i) (σ : Fin (P.site H i).params → Ty n)

def useOp {d} {Γ : Ctx n d} {a} (o : L.Op i ν c a) : Term F Γ (a.subst σ) :=
  .global ⟨_, f.hom _ (.op i ν c o), σ⟩

variable (δ : TyEnv n)

theorem eval_useOp {a} (o : L.Op i ν c a) :
    HEq ((useOp f i ν c σ o).value M δ) (h.model _ (.op i ν c o) (fun j => (σ j).denote δ)) := by
  change HEq ((Ref.mk (F := L.fragment) _ (.op i ν c o) σ).eval (M.reduct f.hom) δ) _
  rw [f.agrees]
  exact cast_heq _ _

theorem literal_at (hz : (G.layout i c).arity = 0) (x : Val δ (((P.site H i).self ν i).subst σ)) :
    (useOp f i ν c σ .test).value M δ x = true ↔ x = (useOp f i ν c σ (.literal hz)).value M δ :=
  Specialization.transferZero (congrArg HOL.Pointed.carrier (((P.site H i).self ν i).denote_subst σ δ))
    (eval_useOp f i ν c σ δ (.literal hz)) (eval_useOp f i ν c σ δ .test) (h.literal i ν c _ hz) x

theorem payload_at (hn : (G.layout i c).arity ≠ 0) (x : Val δ (((P.site H i).self ν i).subst σ))
    (y : Val δ ((Payload.type (L.argsAt i ν c)).subst σ)) :
    x = (useOp f i ν c σ .make).value M δ y ↔
      (useOp f i ν c σ .test).value M δ x = true ∧ (useOp f i ν c σ .select).value M δ x = y :=
  Specialization.transfer (congrArg HOL.Pointed.carrier (((P.site H i).self ν i).denote_subst σ δ))
    (congrArg HOL.Pointed.carrier ((Payload.type (L.argsAt i ν c)).denote_subst σ δ))
    (eval_useOp f i ν c σ δ .make) (eval_useOp f i ν c σ δ .test) (eval_useOp f i ν c σ δ .select)
    (h.payload i ν c _ hn) x y

variable [@Pattern.Observations D]

def constructor : Pattern.Constructor M (((P.site H i).self ν i).subst σ) :=
  if hz : (G.layout i c).arity = 0 then .constant {
    value := useOp f i ν c σ (.literal hz)
    test u := .app (useOp f i ν c σ .test) u
    law δ ρ u := literal_at f i ν c σ δ hz (u.eval M δ ρ) }
  else .applied ((G.layout i c).arity - 1) _ (useOp f i ν c σ .make) {
    test u := .app (useOp f i ν c σ .test) u
    select u := .app (useOp f i ν c σ .select) u
    law δ ρ u y := payload_at f i ν c σ δ hz (u.eval M δ ρ) y }

def head (id : G.ConstructorId) : Pattern.Head M n where
  arity := (G.layout id.1 id.2).arity
  instantiate t := do
    let inst ← (P.site H id.1).instance? id.1 t
    return inst.eq ▸ constructor f id.1 inst.sizes id.2 inst.args

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Labels.Realizes
