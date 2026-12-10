module

public import Silmaril.Logic.Lem.Elaboration.Shape.Instance.Defs
import Silmaril.Logic.Lem.Inference.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Shape.Proofs
open Core Inference
variable {n m : Nat}

private theorem target_subst (ds : List (Ty n)) (expected : Option (Ty n))
    (b : Ty n) (h : ∀ t ∈ expected, b = t) (μ : Subst (@Head.arity n))
    (hb : μ m = Pattern.encode Pattern.rigid b) :
    (target m ds expected).subst μ = Pattern.encode Pattern.rigid (ds.foldr Ty.arr b) := by
  induction ds with
  | nil =>
    cases expected with
    | none => exact hb
    | some t => rw [h t rfl]; exact Pattern.subst_rigid t μ
  | cons a ds ih =>
    change (Pattern.arrow (Pattern.encode Pattern.rigid a) (target m ds expected)).subst μ = _
    simp only [List.foldr_cons, Pattern.encode, Pattern.arrow, Mono.subst]
    congr 1
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact Pattern.subst_rigid a μ
    · exact ih

theorem determined {f : Ty m} {ds : List (Ty n)} {h τ b μ}
    (ok : Fits f ds h τ b) (found : solve (equation f ds h) = some μ)
    (ground : ∀ i : Fin m, (μ i.val).vars = []) :
    τ = fun i => Pattern.decode Ty.param (fun _ => .bool) (μ i.val) := by
  let ν := fun x => Pattern.encode Pattern.rigid (if e : x < m then τ ⟨x, e⟩ else b)
  have hs : Solves ν (equation f ds h) := by
    simp only [Solves, equation, List.forall_mem_singleton]
    rw [subst_instantiate _ _ τ ν (by simp [ν]), target_subst ds h b ok.2 ν (by simp [ν]), ok.1]
  have sub := (solve_principal found).2 ν hs
  funext i
  have fixed : (μ i.val).subst ν = μ i.val :=
    ((μ i.val).subst_congr (τ := Mono.var) (by simp [ground i])).trans ((μ i.val).subst_id)
  have same := (congrFun sub i.val).symm.trans fixed
  simpa [ν, Pattern.decode_rigid, Ty.subst_id] using
    congrArg (Pattern.decode Ty.param (fun _ => .bool)) same

end Silmaril.Logic.Lem.Elaboration.Shape.Proofs
