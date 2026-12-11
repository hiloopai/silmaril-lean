module

public import Silmaril.Logic.Lem.CrossTarget.Coherence.Reference

/-! # Agreement when dictionary selection uses source tuple keys -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Coherence
open Core Classes Indreln.Binders
open Elaboration (World Key)

variable {F : Fragment} {n : Nat}

/-- Use the arguments of a checked specialization. Bare Core products
cannot distinguish a triple from a pair with a pair on the right. -/
abbrev Keys (r : Ref (source F) n) :=
  (i : Fin r.scheme.arity) → TupleShape.Key (r.args i)

variable (w : World) (q : Qualified) (rs ts : List (Entry w.frag))
    (r : Ref (source w.frag) q.plain.arity) (keys : Keys r)

def KeyedValues (δ : TyEnv q.plain.arity) (ds : @Env _ _ w.types δ (q.domains Ty.param))
    (xs : Args w.types δ r) : Prop :=
  letI := w.types
  let u := Symbol.signature r.sym
  let ρ := extend (Γ := Fin.elim0) (fun j => j.elim0) ds
  ∀ i v, Adapter.ValueAt w.runtime δ ρ q.bindings.env rs (u.goals r.args i) (keys (u.needs.get i).param) v ↔ v = xs i

/-- Existence and uniqueness of both semantic dictionary vectors and
agreement at the consumed result, even if the vectors differ. -/
def KeyedAgreement : Prop :=
  letI := w.types
  ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)),
    ∃ xs ys, KeyedValues w q rs r keys δ ds xs ∧ KeyedValues w q ts r keys δ ds ys ∧
      Symbol.meaning w.runtime δ r.sym r.args xs = Symbol.meaning w.runtime δ r.sym r.args ys

abbrev Choices :=
  let u := Symbol.signature r.sym
  (i : Fin u.needs.length) → {v // Adapter.ChosenAt q.bindings.env rs (u.goals r.args i) (keys (u.needs.get i).param) v}

def choices? (depth : Nat) : Option (Choices w q rs r keys) :=
  let u := Symbol.signature r.sym
  collect fun i => Adapter.buildKey q.bindings.env rs depth (u.goals r.args i) (keys (u.needs.get i).param)

def Choices.body (xs : Choices w q rs r keys) : Body w.frag ⟨_, Ty.arrows (q.domains Ty.param) r.type⟩ :=
  abstractArgs (q.domains Ty.param) (Symbol.lower w.data r.sym r.args (fun i => (xs i).val))

end Silmaril.Logic.Lem.CrossTarget.Coherence
