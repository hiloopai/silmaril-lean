module

public import Silmaril.SSA.PowersetC1.Guarded
public import Silmaril.SSA.PowersetC1.HeapLaws

/-!
# Historical powerset C1

Neel Krishnaswami, *λ_lab with assertions: the calculus, powerset
version*, §7.4. Silmaril separates §4 from the proposed guarded
semantics even on independently typed programs. Without guards, there
is also an obstruction to unconditional completeness for any class
with conjunctive postconditions. See NOTICES/KrishnaswamiSSA.
-/

public section

namespace Silmaril.SSA.PowersetC1

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory PowersetC1.Finite

universe u
variable (D : Data) [DecidableEq D.Loc] (c : Call D)

/-- Every fixed input with emp in its precondition already defeats the
equation, regardless of the exit type. The leaves may be any subset of
the uniform schemas, including just the mandatory instruction rules. -/
theorem not_finite (a : Input D) {I : Type u} (i : I)
    {Ax : Leaves.{u} (spec D c)}
    (ok : ∀ {J Γ L} (t s : Reg (sig D) Γ L) (W : Pred (spec D c) J Γ .reg) R,
      Ax t s W R → fromSchemas (spec D c) (uniform D c) t s W R)
    {U : Pred (spec D c) I [argTy D] .reg} (hu : emp ∈ U i ((), a) .unit)
    {Q : Pred (spec D c) I [argTy D] (.lab (.arr (bitTy D)))} :
    ¬ Proof (spec D c) Ax (forward D) (constant D) U Q :=
  fun h => not_at D c a hu (fun _ _ _ k => k) (specialize_proof ok h i ((), a) .unit)

/-- The guarded calculus proves an equation on the original terms
that has no finite §4 proof, with both finite §3 typings present. -/
theorem counterexample (a : Input D) :
    Typing (spec D c) (I := Unit) (forward D) (fun _ _ _ => {emp}) (fun _ _ _ => {emp}) ∧
    Typing (spec D c) (I := Unit) (constant D) (fun _ _ _ => {emp}) (fun _ _ _ => {emp}) ∧
    GuardProof (spec D c) (forward D) (constant D) (fun _ _ => {emp}) ∧
    ¬ Proof (spec D c) (fromSchemas (spec D c) (uniform D c)) (I := Unit)
      (forward D) (constant D) (fun _ _ _ => {emp}) (fun _ _ _ => {emp}) :=
  ⟨(finite_typed D c).1, (finite_typed D c).2, guardProof D c,
    not_finite D c a () (fun _ _ _ _ k => k) rfl⟩

/-- Exact limit for the untyped reading of “every valid equation”.
Here `V m Q` is validity of the reflexive equation on `forward` at
emp with exits `Q`. If every member of a class validates both ghost
instances and respects intersection, *no* choice of equation leaves
can make §4 complete on those reflexive judgments. -/
theorem no_meet_completeness (a : Input D) {M : Type u} (Ax : Leaves.{0} (spec D c))
    (V : M → (spec D c).Refine [argTy D] (.lab (.arr (bitTy D))) → Prop)
    (instances : ∀ m e, V m (fun γ => (probe D γ.2).post e))
    (meet : ∀ m Q R, V m Q → V m R → V m (Q ⊓ R)) :
    ¬ (∀ Q, (∀ m, V m Q) → Proof (spec D c) Ax (I := Unit)
      (forward D) (forward D) (fun _ _ _ => {emp}) (fun _ => Q)) := by
  intro complete
  have h := complete _ fun m => meet m _ _ (instances m (.inl ())) (instances m (.inr ()))
  exact not_typed_inter D c a (specialize_typing (endpoints h).1 ())

end Silmaril.SSA.PowersetC1
