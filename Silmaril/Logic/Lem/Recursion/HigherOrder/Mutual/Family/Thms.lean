module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Source
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Equations

/-! # Simultaneous source equations and conservative export at public schemes -/

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family
open Core

variable {D : TypeModel} {n k : Nat} {F G : Fragment} {S : Signature n k}
  (a : Instances G S) (u : Bodies F S)

theorem targets_iff (N : Model (F.sum G)) :
    ClosedTargets (sides a u) N ↔ solutions a u ⟨D, N.reduct Hom.left⟩ (N.reduct Hom.right) :=
  Proofs.targets_iff a u N

/-- Restoring the original uniform symbols gives exactly the original equations. -/
theorem uniform (old : Interpretation F) (v : @Model old.types S.fragment) :
    solutions (fun i => S.function i) u old v ↔ Mutual.solutions u old v :=
  letI := old.types
  (targets_iff _ _ (old.terms.sum v)).symm.trans (Mutual.targets_iff _ _)

theorem completes (M : Model F) (v : Model G) (ok : solutions a u ⟨D, M⟩ v)
    (δ : TyEnv n) (g : Group F S) (same : step u M δ = g.step (m := Id) M) :
    g.Completes M δ (table a v δ) :=
  Mutual.completes same (ok δ)

variable {a u}

theorem Solution.solves {M : Model F} (q : Solution a u M) : solutions a u ⟨D, M⟩ q.model :=
  (q.solves_iff _).mpr rfl

theorem Solution.unique_expansion (C : Development.Contract F) (old : Interpretation F) (ok : old ∈ C.admitted)
    (q : letI := old.types; Solution a u old.terms) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (solutions a u))).admitted, N.reduct Hom.left = old :=
  letI := old.types
  Development.primitives_unique C _ old ok ⟨q.model, q.solves, fun v h => (q.solves_iff v).mp h⟩

/-- If every family of local tables is representable, replace one
assignment at a time to recover pointwise uniqueness. -/
theorem Solution.pointwise {M : Model F} (q : Solution a u M) (onto : Function.Surjective (table (D := D) a))
    (δ : TyEnv n) (f : Table S δ Id) : step u M δ f = f ↔ f = table a q.model δ :=
  Proofs.pointwise q onto δ f

@[expose] def Solution.toInstance {M : Model F} (q : Solution a u M)
    (onto : Function.Surjective (table (D := D) a)) (δ : TyEnv n) : Mutual.Solution u M δ :=
  ⟨table a q.model δ, q.pointwise onto δ⟩

section
variable (a) {M : Model F} (all : ∀ δ, Mutual.Solution u M δ) (v : Model G)

/-- For arbitrary member wrappers, the public solutions are exactly
the preimages of the solved tables. -/
theorem tables_iff : solutions a u ⟨D, M⟩ v ↔ table a v = fun δ => (all δ).eval :=
  (forall_congr' fun δ => (all δ).solves_iff (table a v δ)).trans funext_iff.symm

/-- The wrappers must distinguish public models. Only the proposed
tables have to be realized. No common public arity or prefix is required. -/
@[expose] def ofTables (inj : Function.Injective (table (D := D) a))
    (agree : ∀ δ, table a v δ = (all δ).eval) : Solution a u M :=
  ⟨v, fun w => by rw [tables_iff a all w, ← funext agree]; exact inj.eq_iff⟩

end

variable {ps : List String} {T : Signature ps.length k} (e : Exports ps T)

/-- Every public assignment is reached, even for a monomorphic member. -/
theorem table_injective : Function.Injective (table (D := D) e.instances) :=
  Proofs.table_injective e

/-- The range consists exactly of families independent of unused parameters. -/
theorem realizes_iff (f : ∀ δ, Table T δ Id) : (∃ v, table e.instances v = f) ↔ e.Coherent f :=
  Proofs.realizes_iff e f

theorem shared_coherent (f : ∀ δ, Table T δ Id) : (Exports.shared ps T).Coherent f := by
  intro i δ η eq
  change δ = η at eq
  cases eq; rfl

/-- Reuse descent, curried ranks or bounded evaluation. The proposed
public model must realize the local solutions simultaneously. -/
@[expose] def ofInstances {b : Bodies F T} {M : Model F} (all : ∀ δ, Mutual.Solution b M δ)
    (v : Model e.fragment) (agree : ∀ δ, table e.instances v δ = (all δ).eval) : Solution e.instances b M :=
  ofTables e.instances all v (table_injective e) agree

/-- Given pointwise uniqueness, coherence is necessary and sufficient
even for existence of a single public model. -/
theorem exists_iff {b : Bodies F T} {M : Model F} (all : ∀ δ, Mutual.Solution b M δ) :
    (∃ v, solutions e.instances b ⟨D, M⟩ v) ↔ e.Coherent (fun δ => (all δ).eval) := by
  rw [← realizes_iff]
  exact exists_congr (tables_iff e.instances all)

variable {w : Elaboration.World} {s : Elaboration.Scope} {xs : List String}
  {R : Signature ps.length xs.length} {p : Exports ps R} (o : Origin w s ps xs R p)

/-- No uniqueness or global equation is needed on the domain of an
agreeing demand group. The choice of demand semantics is explicit. -/
theorem guarded_source (M : Model w.frag) (v : Model p.fragment) (δ : TyEnv ps.length)
    (g : Group w.frag R) (same : o.denote M δ = g.step (m := Id) M)
    (ok : g.Completes M δ (table p.instances v δ)) (x : Key R δ) (dom : (g.denote M δ x).Dom) :
    o.denote M δ (table p.instances v δ) x = table p.instances v δ x := by
  rw [same]; exact ok.guarded x dom

theorem targets_source_iff (N : Model (w.frag.sum p.fragment))
    (hd : (N.reduct Hom.left).reduct w.data = Data.model)
    (hl : (N.reduct Hom.left).reduct w.lists = Lists.model) :
    ClosedTargets (sides p.instances o.bodies) N ↔ ∀ δ, let f := table p.instances (N.reduct Hom.right) δ
      o.denote (N.reduct Hom.left) δ f = f := by
  rw [targets_iff]; unfold solutions
  exact forall_congr' fun δ => by rw [o.step_eq _ δ hd hl]

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family
