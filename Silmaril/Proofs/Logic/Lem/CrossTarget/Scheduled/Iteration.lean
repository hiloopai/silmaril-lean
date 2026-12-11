module

public import Silmaril.Logic.Lem.Recursion.Iteration.Retained
public import Silmaril.Logic.Lem.CrossTarget.Compound.Check

namespace Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
open Core Elaboration Recursion.Iteration

variable {D : TypeModel} {F G : Fragment} {n : Nat} {d a : Ty n} {k : Recursion.Iteration.Kind}

public theorem outcomes (M : Model F) (N : Model G) (δ : TyEnv n)
    (x : Kernel F d a) (y : Kernel G d a) {v z : Val δ (.arr d (k.type a))}
    (left : x.Implements M δ k v) (right : y.Implements N δ k z)
    (same : ∀ dm f, x.loop M δ dm f = y.loop N δ dm f) : v = z := by
  cases k
  · refine left.trans (Eq.trans ?_ right.symm)
    unfold Kernel.bounded
    simp only [same]
    rfl
  · apply funext; intro dm
    apply funext; intro f
    apply funext; intro u
    have h := left dm f
    rw [same] at h
    by_cases on : (y.loop N δ dm f).Domain u
    · obtain ⟨b, hb⟩ := on
      exact (h.1 u b hb).trans ((right dm f).1 u b hb).symm
    · exact (h.2 u on).trans ((right dm f).2 u on).symm

variable {l r : World} {key : Key} (e : l.types = r.types)
    (x : InstalledFor k l key d a) (y : InstalledFor k r key d a)

private theorem implements (eq : r.types = D) (δ : TyEnv n) :
    y.kernel.Implements (r.runtimeAt eq) δ k (r.runtimeAt eq _ y.sym δ) := by
  cases eq
  exact y.equation δ

private theorem valueAt {s} (c : r.frag.Const s) (eq : r.types = D) :
    HEq (r.runtimeAt eq s c) (r.runtime s c) := by cases eq; rfl

public theorem iteration
    (test : Compound.Agree e x.kernel.stop y.kernel.stop)
    (step : Compound.Agree e x.kernel.next y.kernel.next) :
    HEq (l.runtime _ x.sym) (r.runtime _ y.sym) := by
  let _ := l.types
  refine HEq.trans ?_ (valueAt y.sym e.symm)
  apply heq_of_eq
  funext δ
  apply outcomes l.runtime (r.runtimeAt e.symm) δ x.kernel y.kernel (x.equation δ) (implements y e.symm δ)
  intro dm f
  unfold Kernel.loop
  exact congrArg₂ Loop.mk (funext fun _ => test δ _) (funext fun _ => step δ _)

end Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
