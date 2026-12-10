module

public import Silmaril.Logic.Lem.Core.Datatype.Defs
import Silmaril.Proofs.Logic.Lem.Core.Datatype.Trees

/-! # Nonemptiness, constructor laws and structural induction -/

public section

namespace Silmaril.Logic.Lem.Core.Datatype.Decl

variable (D : Decl) {δ : TyEnv D.params} {B : Type}

theorem base_iff (δ : TyEnv D.params) : D.base?.isSome ↔ Nonempty (D.Tree δ) :=
  Proofs.base_iff D δ

theorem check_iff (δ : TyEnv D.params) :
    D.check?.isSome ↔ (D.ctors.map Constructor.name).Nodup ∧ Nonempty (D.Tree δ) := by
  unfold check?
  split <;> simp [*, D.base_iff δ]

theorem realizes_install (i : D.Base) (I : TypeModel) : D.Realizes (D.install i I) := by
  intro δ
  rw [install, TypeModel.bind_self]
  rfl

theorem Realizes.bind_other {I : TypeModel} (h : D.Realizes I) (c : TypeCtor)
    (fresh : c ≠ D.head) (f : c.Meaning) : D.Realizes (I.bind c f) := by
  intro δ
  rw [TypeModel.bind_other I fresh f]
  exact h δ

theorem inductionOn (P : D.Tree δ → Prop)
    (step : ∀ i p xs, (∀ j, P (xs j)) → P (D.node i p xs)) (t : D.Tree δ) : P t :=
  Proofs.inductionOn P step t

theorem node_disjoint {i j : D.Index} (h : i ≠ j) (p : D.Payload δ i) (q : D.Payload δ j)
    (xs : D.Child i → D.Tree δ) (ys : D.Child j → D.Tree δ) :
    D.node i p xs ≠ D.node j q ys :=
  fun e => h (congrArg (fun t => t.toSigma.1.1) e)

theorem node_inj {i : D.Index} {p q : D.Payload δ i} {xs ys : D.Child i → D.Tree δ} :
    D.node i p xs = D.node i q ys ↔ p = q ∧ xs = ys := by
  simp [node, WType.mk.injEq]

@[simp] theorem cases_node (b : D.Branches δ (D.Tree δ) B) (i : D.Index)
    (p : D.Payload δ i) (xs : D.Child i → D.Tree δ) :
    D.cases b (D.node i p xs) = b i p xs := rfl

@[simp] theorem fold_node (b : D.Branches δ B B) (i : D.Index)
    (p : D.Payload δ i) (xs : D.Child i → D.Tree δ) :
    D.fold b (D.node i p xs) = b i p (fun j => D.fold b (xs j)) := rfl

theorem fold_unique (b : D.Branches δ B B) (f : D.Tree δ → B)
    (eqn : ∀ i p xs, f (D.node i p xs) = b i p (fun j => f (xs j))) :
    f = D.fold b :=
  Proofs.fold_unique b f eqn

end Silmaril.Logic.Lem.Core.Datatype.Decl
