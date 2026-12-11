module

public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Proofs
open Core Elaboration
variable {u v : World} {n : Nat} {d a : Ty n}

theorem transport (e : Extension u v) {D : TypeModel} (hd : v.types = D)
    (c : u.frag.Const ⟨n, .arr d (countdown a)⟩) (p : Kernel u.frag d a)
    (ok : ∀ δ, u.runtime _ c δ = @Kernel.bounded _ _ _ _ u.types u.runtime δ p) (δ : TyEnv n) :
    v.runtimeAt hd _ (e.hom _ c) δ = (p.map e.hom).bounded (v.runtimeAt hd) δ := by
  have eq := e.types_eq.symm.trans hd
  cases eq
  let _ := u.types
  have law := e.runtime_reduct
  refine (congrFun (congrFun (congrFun law _) c) δ).trans ((ok δ).trans ?_)
  unfold Kernel.bounded Kernel.loop Kernel.map
  simp only [Term.eval_map, law]
  rfl

end Silmaril.Logic.Lem.Recursion.Iteration.Proofs
