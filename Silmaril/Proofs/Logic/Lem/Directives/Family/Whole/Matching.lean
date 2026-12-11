module

public import Silmaril.Logic.Lem.Directives.Family.Whole.Defs
public import Silmaril.Logic.Lem.Directives.Family.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Family.Proofs
open Core Elaboration Reconstruction.Whole
open Reconstruction.Expression (ordinary noForms Installed)
open CrossTarget.Scheduled (Site sites codeSites)

variable {w v z : World} {ns : Namespace} {t : Surface.Target} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

theorem adapter_iff {s : Scope} {d : Surface.Decl} {p : Publication} {D r} (inc : Component (rules t) r D)
    (hr : w.rules = some r) (hd : w.types = D)
    (go : (ps : List String) → Recur w s.visible ps) (i : CheckedInstallation w s d p) :
    (adapter t D r inc).installStep w hr hd s d p go = some (.ok i) ↔
      Covered (contract t) i.extension s d p := by
  rw [Reconstruction.Whole.covered_iff]
  constructor
  · intro result
    cases ok : check w.lookup s.visible t d.span d.val with
    | error err => simp [adapter, ok] at result
    | ok q =>
      by_cases hp : p = {}
      · simp [adapter, ok, hp] at result
        obtain ⟨_, rfl⟩ := result
        exact ⟨installation hp rfl (by rw [ok]; rfl)⟩
      · simp [adapter, ok, hp, reject] at result
  · rintro ⟨x⟩
    obtain ⟨hp, step, ok⟩ := x.authorized
    cases res : check w.lookup s.visible t d.span d.val with
    | error err => rw [res] at ok; cases ok
    | ok q =>
      have pat : (d.val matches .directive (.patternMatch ..)) := by rw [q.source]
      simp [adapter, res, hp]
      obtain ⟨v, f, h⟩ := i
      change (⟨v, f⟩ : Σ z, Extension w z) = ⟨w, .id w⟩ at step
      cases step
      exact ⟨pat, rfl⟩

private theorem noExpression (pol : w.rules = some (rules t))
    {q n} {qs : Fin n → Reconstruction.Expression.Site ps} (op : Installed w ns ps q qs) : False := by
  cases op with
  | atom u f _ _ h r | step u f _ _ _ h r =>
    cases Option.some.inj (h.symm.trans (f.rules_eq.symm.trans pol))
    exact r

private theorem ordinaryTree (pol : w.rules = some (rules t)) (b : Elaboration.Checked w ns ps ls Γ e a) :
    ∃ x : Reconstruction.Expression.Tree w.lookup ns ps (ordinary ps) ls Γ e a,
      (x.emit noForms).erase = b.term.erase ∧ x.Meets noForms (fun _ _ => True) := by
  obtain ⟨u, valid, eq⟩ := Reconstruction.Expression.checked_tree b
  let f : Reconstruction.Expression.Forms.Map (Installed w ns ps) (ordinary ps) :=
    fun op => (noExpression pol op).elim
  have c : @Eq (Reconstruction.Expression.Handler (Installed w ns ps) (Reconstruction.Expression.Site.Code w.frag))
      (Reconstruction.Expression.Handler.pull f noForms) Installed.code := by
    funext _ _ _ op
    exact (noExpression pol op).elim
  have h : @Eq (Reconstruction.Expression.Condition (Installed w ns ps) w.frag)
      (@Reconstruction.Expression.Condition.pull ps (Installed w ns ps) (ordinary ps) w.frag @f (fun _ _ => True)) Installed.matches := by
    funext _ _ _ op
    exact (noExpression pol op).elim
  refine ⟨u.mapForms f, ?_, ?_⟩
  · erw [u.emit_mapForms, c, eq]
  · erw [u.meets_mapForms, c, h]
    exact valid

private theorem code {js : List Job} (x : Code w js v) (tail : Extension v z) (pol : w.rules = some (rules t)) :
    Ready (alignment t) (Reconstruction.eraseCode x) ↔ ∀ a ∈ codeSites tail x, ∃ i : AtSite t a, law t i := by
  induction x with
  | done _ => exact ⟨fun _ _ h => (nomatch h), fun _ i => i.elim0⟩
  | defn sig b _ _ _ ih =>
    refine ⟨fun h => (ih tail pol).mp (fun i => h i.succ), fun ok => Fin.cases ?_ ((ih tail pol).mpr ok)⟩
    obtain ⟨u, h⟩ := ordinaryTree pol b
    exact ⟨.up u, h⟩
  | claim b _ ih =>
    refine ⟨fun h => (ih tail pol).mp (fun i => h i.succ), fun ok => Fin.cases ?_ ((ih tail pol).mpr ok)⟩
    cases b with
    | concrete b | schema _ _ _ _ b =>
      obtain ⟨u, h⟩ := ordinaryTree pol b
      exact ⟨.up u, h⟩
  | install i _ _ ih =>
    rw [codeSites, List.forall_mem_cons, ← ih tail (i.extension.rules_eq.trans pol)]
    exact ⟨fun h => ⟨h 0, fun j => h j.succ⟩, fun h => Fin.cases h.1 h.2⟩

variable {reg out : Registry} {fs : List Surface.File}

private theorem chain (x : Files t reg w fs out v) (pol : w.rules = some (rules t)) :
    ChainReady (alignment t) (Reconstruction.eraseFiles x) ↔ ∀ a ∈ sites x, ∃ i : AtSite t a, law t i := by
  induction x with
  | nil => simp [ChainReady, sites, Reconstruction.eraseFiles]
  | cons a tail ih =>
    rw [sites, List.forall_mem_append]
    exact and_congr (code a.code tail.extension pol) (ih (a.code.extension.rules_eq.trans pol))

theorem ready_iff (b : Build t reg w fs) (pol : w.rules = some (rules t)) :
    ChainReady (alignment t) (Reconstruction.eraseBuild b).chain ↔
      ∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) → ∃ i : AtSite t a, law t i := by
  refine (chain b.files pol).trans ⟨fun ok a mem _ => ok a mem, fun ok a mem => ?_⟩
  obtain ⟨q⟩ := (installed a (a.through.rules_eq.symm.trans (b.files.extension.rules_eq.trans pol))).1
  exact ok a mem (by rw [q.source])

end Silmaril.Logic.Lem.Directives.Family.Proofs
