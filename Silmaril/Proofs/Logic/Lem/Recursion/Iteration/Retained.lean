module

public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Proofs
open Core Elaboration
variable {u v : World} {n : Nat} {d a : Ty n}

variable {k : Kind}

private theorem mapped {D : TypeModel} {F G : Fragment} (M : Model G) (f : Hom F G) (δ : TyEnv n)
    (p : Kernel F d a) (z : Val δ (.arr d (k.type a))) :
    (p.map f).Implements M δ k z ↔ p.Implements (M.reduct f) δ k z := by
  cases k <;> unfold Kernel.Implements Kernel.bounded Kernel.loop Kernel.map <;> simp only [Term.eval_map]

theorem transport (e : Extension u v) {D : TypeModel} (hd : v.types = D)
    (c : u.frag.Const ⟨n, .arr d (k.type a)⟩) (p : Kernel u.frag d a)
    (ok : ∀ δ, @Kernel.Implements _ _ _ _ u.types u.runtime δ p k (u.runtime _ c δ)) (δ : TyEnv n) :
    (p.map e.hom).Implements (v.runtimeAt hd) δ k (v.runtimeAt hd _ (e.hom _ c) δ) := by
  have eq := e.types_eq.symm.trans hd
  cases eq
  let _ := u.types
  rw [mapped, e.runtime_reduct]
  exact (congrArg (Kernel.Implements u.runtime δ p k) (congrFun (congrFun (congrFun e.runtime_reduct _) c) δ)).mpr (ok δ)

theorem installed (p : Primitives u) (z : IterationProgram u p.frag k)
    (ok : z.Equation p.names p.reference) (δ : TyEnv z.arity) :
    letI := u.types
    (z.kernel.map Hom.left).Implements (u.runtime.sum p.implementation) δ k (p.implementation _ z.sym δ) := by
  let _ := u.types
  rw [mapped, p.correct]
  exact ok.2 δ

end Silmaril.Logic.Lem.Recursion.Iteration.Proofs
