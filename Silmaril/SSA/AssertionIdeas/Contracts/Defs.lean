module

public import Silmaril.SSA.AssertionIdeas.State.Thms

/-! # Postcondition insertion, §6.4 -/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Abstract

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (G : Tests.{u,v,w} V) (Op : V → V → Type w)

/-- One instruction may have many contracts, including ghost and frame
instances. The argument is a pure map from the ambient context. -/
structure Contracts where
  admits {Δ A B : V} : Op A B → (Δ ⟶ A) → G.Pred Δ → G.Pred (Δ ⊗ B) → Prop

variable {G Op}

/-- Insert the known postcondition before any continuation. -/
inductive PostLaw (C : Contracts G Op) : {Δ E : V} → Code G Op Δ E → Code G Op Δ E → Prop
  | step {Δ A B E : V} {i : Op A B} {u : Δ ⟶ A} {p : G.Pred Δ} {q : G.Pred (Δ ⊗ B)}
      (ok : C.admits i u p q) (k : Code G Op (Δ ⊗ B) E) :
      PostLaw C (.gate p (.bind (.reidx u (.call i)) k))
        (.gate p (.bind (.reidx u (.call i)) (.gate q k)))

def Contracts.theory (C : Contracts G Op) : Theory G Op := ⟨PostLaw C⟩

/-- Safety and partial correctness at every admissible environment and
state. The view need not expose the whole state. -/
def Valid {H S : Type u} {O : Type u → Type u → Type u}
    (C : Contracts (State.tests H) O) (view : S → H)
    (inst : ∀ {D A}, O D A → D → AssertionPowerset.Beh S A) : Prop :=
  ∀ {D A B : Type u} (i : O A B) (u : D ⟶ A) (p : Set (D × H)) (q : Set ((D × B) × H)),
    C.admits i u p q → ∀ d, {s | (d, view s) ∈ p} ⊆
      AssertionPowerset.raw (inst i (u d)) (fun b => {s | ((d, b), view s) ∈ q})

end Silmaril.SSA.AssertionIdeas.Abstract
