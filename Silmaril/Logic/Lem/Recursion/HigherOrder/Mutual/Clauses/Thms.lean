module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Body
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Equations

/-! # First-match source equations and the three closed target interpretations -/

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Matrix
open Core Reconstruction.Expression
variable {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Source.Binding} {ps xs : List String}
  {S : Signature ps.length xs.length} {e : Exports ps S} {h : Header w s bs ps xs S e}
  {D : TypeModel} {O : @Pattern.Observations D} {M : Model w.frag} {R : Pattern.Resolver M ps.length}
  {X : Forms ps} (m : Matrix h R X) (δ : TyEnv ps.length) (f : Table S δ Id)

private theorem slot {n} (δ : TyEnv n) {u v : Pattern.Linker.Telescope n} (h : u = v) (ρ : Env δ v.2) (j : Fin u.1) :
    HEq ((cast (congrArg (fun ts => Env δ ts.2) h.symm) ρ) j) (ρ (j.cast (congrArg Sigma.fst h))) := by
  cases h; rfl

/-- Converting the simultaneous scope does not reorder peer values. -/
theorem peer {n} {S : Signature n xs.length} (δ : TyEnv n) (f : Table S δ Id) (j : Fin (peers xs S).val.length) :
    HEq ((peers xs S).property.env δ (env f) j)
      (env f (j.cast (congrArg Sigma.fst (peers xs S).property.types))) :=
  slot δ (peers xs S).property.types (env f) j

theorem lowers (i j) :
    ((m.arms i).sites (h.args.result i) j).Lowered w s.visible (m.emitted i j) :=
  (m.tree i j).lowers m.licensed (m.meets i j)

/-- The step returns the first matching RHS for any candidate functions. -/
theorem hit (i : Fin xs.length) (ys : Env δ (inputs h.args i)) {j σ}
    (ok : (m.arms i).Priority δ ((peers xs S).property.env δ (env f))
      (Pattern.Expression.pack δ (inputs h.args i) ys) j σ) :
    applyAt (h := h) i δ (env (step m.bodies M δ f) i) ys =
      m.rhs i δ j (Pattern.Source.toScope (Pattern.Linker.scope _).property δ σ) :=
  (Proofs.value m δ f i ys).trans ((m.arms i).select_eq ok _ _)

/-- The candidate peers need not themselves satisfy any equation. -/
theorem unfolds_iff (out : Table S δ Id) : m.Unfolds δ f out ↔ step m.bodies M δ f = out :=
  Proofs.unfolds_iff m δ f out

theorem equations_iff : m.Equations δ f ↔ step m.bodies M δ f = f :=
  m.unfolds_iff δ f f

theorem solves_iff (v : Model e.fragment) : m.Solves v ↔ Family.solutions e.instances m.bodies ⟨D,M⟩ v :=
  forall_congr' fun δ => m.equations_iff δ _

/-- No uniqueness assumption. This relation can have zero, one or many models. -/
theorem targets_iff (v : Model e.fragment) :
    ClosedTargets (Family.sides e.instances m.bodies) (M.sum v) ↔ m.Solves v :=
  (Family.targets_iff _ _ _).trans (m.solves_iff v).symm

/-- Both sides use the actual predecessor and peer symbols at the new signature. -/
@[expose] def sides {F : Fragment} (ι : Hom (w.frag.sum e.fragment) F) (i : Fin xs.length) :=
  let z := Family.sides e.instances m.bodies i
  (z.1.map ι, z.2.map ι)

theorem portable {F : Fragment} (ι : Hom (w.frag.sum e.fragment) F) (N : Model F)
    (old : (N.reduct ι).reduct Hom.left = M) :
    ClosedTargets (m.sides ι) N ↔ m.Solves ((N.reduct ι).reduct Hom.right) := by
  subst M
  rw [m.solves_iff, ← Family.targets_iff, closedTargets_iff, closedTargets_iff]
  simp only [sides, Term.value, Term.eval_map]

/-- For deterministic publication use an independently solved system.
Alternatively, existing local rank or finite-demand proofs can produce
a solution via `Family.ofInstances`. -/
@[expose] def solution (v : Model e.fragment) (ok : m.Solves v) (unique : ∀ u, m.Solves u → u = v) :
    Family.Solution e.instances m.bodies M :=
  ⟨v, fun u => (m.solves_iff u).symm.trans ⟨unique u, fun eq => eq.symm ▸ ok⟩⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Matrix
