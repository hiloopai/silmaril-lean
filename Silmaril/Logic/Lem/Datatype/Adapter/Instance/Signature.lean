module

public import Silmaril.Logic.Lem.Datatype.Indexed.Operators
public import Silmaril.Logic.Lem.Datatype.Patterns.Thms

/-! # Viewing either construction through its typed branch operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core
variable {H : Header} {G : Group H} {D : TypeModel}

inductive Interpretation (G : Group H) (D : TypeModel) where
  | regular (h : G.Realizes D)
  | indexed {heads : H.Index → TypeCtor} {L : Indexed.Labels G heads} (h : L.Realizes D)

instance : Coe (G.Realizes D) (Interpretation G D) := ⟨.regular⟩

namespace Interpretation

def head : Interpretation G D → H.Index → TypeCtor
  | .regular _ => H.head
  | .indexed (heads := cs) _ => cs

def fragment : Interpretation G D → Fragment
  | .regular _ => G.fragment
  | .indexed (L := L) _ => L.fragment

def model : (h : Interpretation G D) → @Model D h.fragment
  | .regular h => h.model
  | .indexed h => h.model

def fields : (h : Interpretation G D) → (i : H.Index) → Sizes (h.head i).numArity →
    (c : G.Tag i) → G.Slot i c → Ty (h.head i).arity
  | .regular _, i, ν, c => G.args ν i c
  | .indexed (L := L) _, i, ν, c => L.args i ν c

abbrev self (h : Interpretation G D) (i : H.Index) (ν : Sizes (h.head i).numArity) :=
  Indexed.Labels.self (h.head i) ν

def symbol : (h : Interpretation G D) → (i : H.Index) → (ν : Sizes (h.head i).numArity) →
    (c : G.Tag i) → {a : Ty (h.head i).arity} →
      Method (h.self i ν) (h.fields i ν c) a → h.fragment.Const ⟨_, a⟩
  | .regular _, i, ν, c, _, o => .op ν i c o
  | .indexed _, i, ν, c, _, o => .op i c ν o

def tag : (h : Interpretation G D) → (i : H.Index) → (ν : Sizes (h.head i).numArity) →
    (δ : TyEnv (h.head i).arity) → Val δ (h.self i ν) → G.Tag i
  | .regular h, i, ν, δ, x => (h.out ν δ i x).1
  | .indexed h, i, ν, δ, x => (h.out i (ν, δ) x).1

def make : (h : Interpretation G D) → (i : H.Index) → (ν : Sizes (h.head i).numArity) →
    (δ : TyEnv (h.head i).arity) → (c : G.Tag i) → Curried.Args δ (h.fields i ν c) → Val δ (h.self i ν)
  | .regular h, i, ν, δ, c => h.make ν δ i c
  | .indexed h, i, ν, δ, c => h.make i (ν, δ) c

def select : (h : Interpretation G D) → (i : H.Index) → (ν : Sizes (h.head i).numArity) →
    (δ : TyEnv (h.head i).arity) → (c : G.Tag i) → Val δ (h.self i ν) → Curried.Args δ (h.fields i ν c)
  | .regular h, i, ν, δ, c => h.select ν δ i c
  | .indexed h, i, ν, δ, c => h.select i (ν, δ) c

variable (h : Interpretation G D) (i : H.Index) (ν : Sizes (h.head i).numArity)
  (δ : TyEnv (h.head i).arity) (c : G.Tag i)

def test (x : Val δ (h.self i ν)) : Bool := decide (h.tag i ν δ x = c)

theorem eval {a} (o : Method (h.self i ν) (h.fields i ν c) a) :
    h.model _ (h.symbol i ν c o) δ =
      o.eval δ (h.make i ν δ c) (h.test i ν δ c) (h.select i ν δ c) := by cases h <;> rfl

theorem match_iff (x : Val δ (h.self i ν)) (xs : Curried.Args δ (h.fields i ν c)) :
    x = h.make i ν δ c xs ↔ h.test i ν δ c x = true ∧ h.select i ν δ c x = xs := by
  cases h with
  | regular g => exact g.make_iff ν δ i c xs x
  | indexed g => exact g.match_iff i (ν, δ) c x xs

theorem eta (single : ∀ d, d = c) (x : Val δ (h.self i ν)) : h.make i ν δ c (h.select i ν δ c x) = x := by
  cases h with
  | regular g => exact g.record_eta ν δ i c x single
  | indexed g => exact g.make_select i (ν, δ) c x (decide_eq_true (single _))

end Interpretation
end Silmaril.Logic.Lem.Datatype.Adapter
