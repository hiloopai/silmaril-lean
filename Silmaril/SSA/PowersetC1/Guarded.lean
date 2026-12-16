module

public import Silmaril.SSA.PowersetC1.Contracts
public import Silmaril.SSA.PowersetC1.Separation
import Silmaril.Proofs.SSA.PowersetC1.Guarded

/-!
# Postcondition intersection and powerset C1

Finite guarded proofs can use the intersection of two postconditions,
even if no contract instance supplies their intersection. This is a new
obstruction to reflection into Neel Krishnaswami's unextended §4 rules.
-/

public section

namespace Silmaril.SSA.PowersetC1

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory PowersetComparison.Guarded
open AssertionIdeas AssertionIdeas.Abstract
open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-- Every §6 interpretation satisfying I2 validates the exact framed
postcondition equations of the guarded instruction theory. -/
theorem concrete_models {H : Type} [SepAlg H] {S : Sig} (C : Spec H S) (ok : C.Valid) :
    Abstract.Models (concrete H S) (contracts C).theory :=
  Proofs.concrete_models C ok

universe u v w z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Tests.{u,v,w} V} {O : V → V → Type w}
  {K : Abstract.Contracts G O} {Δ A B E : V}

/-- Insert each postcondition into the *same* continuation. This
calculation is independent of the model of heaps and uses no iteration. -/
theorem bind_inter {i : O A B} {a : Δ ⟶ A} {p : G.Pred Δ} {q r : G.Pred (Δ ⊗ B)}
    (h : K.admits i a p q) (j : K.admits i a p r) {s t : Code G O (Δ ⊗ B) E}
    (e : Der K.theory (.gate (q ⊓ r) s) (.gate (q ⊓ r) t)) :
    Der K.theory (.gate p (.bind (.reidx a (.call i)) s))
      (.gate p (.bind (.reidx a (.call i)) t)) :=
  Proofs.bind_inter h j e

variable (D : Data) [DecidableEq D.Loc] (c : Call D)

/-- Closed under arbitrary input frames. The proof splits on vacancy of
one location and inserts both postconditions in each branch. -/
theorem guarded_der :
    Der (contracts (spec D c)).theory
      ((symbols (spec D c)).label (forward D)) ((symbols (spec D c)).label (constant D)) :=
  Proofs.guarded_der D c

theorem guardProof : GuardProof (spec D c) (forward D) (constant D) (fun _ _ => {emp}) :=
  Der.gate _ (guarded_der D c)

/-- Every guarded interpretation satisfying postcondition insertion,
in any hom universe, identifies the *original* regions. Any further
restrictions on such models retain this equation. -/
theorem in_every_model (M : Abstract.Model.{1,0,0,z} (State.tests D.State) (Ops D.State (sig D)))
    (h : Abstract.Models M (contracts (spec D c)).theory) :
    ((symbols (spec D c)).interpret M).interpL (forward D) =
      ((symbols (spec D c)).interpret M).interpL (constant D) := by
  have e := Abstract.sound M h (guarded_der D c)
  exact eq_of_heq ((eval_label _ M _).symm.trans ((heq_of_eq e).trans (eval_label _ M _)))

end Silmaril.SSA.PowersetC1
