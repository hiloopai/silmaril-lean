module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

namespace Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
open Core Elaboration

public theorem value_map {F G : Fragment} {I : TypeModel} {k} (f : Hom F G)
    (M : Model G) (δ : TyEnv 1) (q : Program F k) :
    (q.map f).value M δ = q.value (M.reduct f) δ := by
  cases q with
  | «repeat» => rfl
  | generate p => exact congrArg (@generate (δ 0).carrier) (Term.eval_map f M δ p _)
  | square t =>
    have eq : predicate M δ (t.map f) = predicate (M.reduct f) δ t := by
      funext n; exact Term.eval_map _ _ _ _ _
    exact congrArg (@square (δ 0).carrier) eq

variable {w v : World} {k key} (x : Installed w key k)

public theorem transport (e : Extension w v) (δ : TyEnv 1) :
    letI := v.types
    v.runtime _ (e.hom _ x.sym) δ = (x.program.map e.hom).value v.runtime δ := by
  have law {D : TypeModel} (hd : w.types = D) :
      letI := D
      let N := v.runtimeAt (e.types_eq.trans hd)
      N _ (e.hom _ x.sym) δ = (x.program.map e.hom).value N δ := by
    cases hd
    let _ := w.types
    dsimp only
    rw [value_map, e.runtime_reduct, ← x.equation δ]
    exact congrFun (congrFun (congrFun e.runtime_reduct _) x.sym) δ
  exact law e.types_eq.symm

end Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
