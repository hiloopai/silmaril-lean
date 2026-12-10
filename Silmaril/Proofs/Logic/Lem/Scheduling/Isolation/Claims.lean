module

public import Silmaril.Logic.Lem.Scheduling.Isolation.Defs
import Silmaril.Proofs.Logic.Lem.Scheduling.Isolation.Scopes

public section
namespace Silmaril.Logic.Lem.Inference.Proofs.Isolation
open Core
variable {F G : Fragment} {n d : Nat} {a : Ty n} {Γ : Ctx n d}
theorem forget_map (f : Hom F G) (t : Core.Linked F n d) :
    forget (t.map f) = (forget t).map f := by
  induction t <;> simp_all [forget, Core.Linked.map, Expr.map, Ref.map]

theorem recover_map (f : Hom F G) {e : Expr F d} {u : Core.Term G Γ a}
    (h : forget u.erase = e.map f) :
    ∃ t : Core.Term F Γ a, forget t.erase = e ∧ t.map f = u := by
  induction u with
  | var i =>
    cases e <;> cases h
    exact ⟨.var i, rfl, rfl⟩
  | bool b =>
    cases e <;> cases h
    exact ⟨.bool b, rfl, rfl⟩
  | global r =>
    obtain ⟨s, c, σ⟩ := r
    cases e <;> simp only [Core.Term.erase, forget, Expr.map, reduceCtorEq, Expr.global.injEq] at h
    rename_i _ sym
    cases h.1
    have hc := eq_of_heq h.2
    subst c
    exact ⟨.global ⟨_, sym, σ⟩, rfl, rfl⟩
  | lam u ih =>
    cases e <;> simp only [Core.Term.erase, forget, Expr.map, reduceCtorEq, Expr.lam.injEq] at h
    obtain ⟨t, ht, rfl⟩ := ih h
    exact ⟨.lam t, congrArg Expr.lam ht, rfl⟩
  | app u v ih ik =>
    cases e <;> simp only [Core.Term.erase, forget, Expr.map, reduceCtorEq, Expr.app.injEq] at h
    obtain ⟨g, hg, rfl⟩ := ih h.1
    obtain ⟨x, hx, rfl⟩ := ik h.2
    exact ⟨.app g x, congrArg₂ Expr.app hg hx, rfl⟩

theorem check_map (f : Hom F G) {e : Expr F d} {t : Core.Term F Γ a}
    (h : check Γ e a = some t) : check Γ (e.map f) a = some (t.map f) := by
  obtain ⟨ht, unique⟩ := (check_eq_some_iff t).mp h
  refine (check_eq_some_iff _).mpr ⟨by rw [Core.Term.erase_map, forget_map, ht], ?_⟩
  intro v w hv hw
  obtain ⟨t₁, h₁, rfl⟩ := recover_map f hv
  obtain ⟨t₂, h₂, rfl⟩ := recover_map f hw
  rw [unique t₁ t₂ h₁ h₂]

theorem check_map_eq (f : Hom F G) (inj : ∀ s, Function.Injective (f s)) (e : Expr F d) :
    check Γ (e.map f) a = (check Γ e a).map (Core.Term.map f) := by
  cases ok : check Γ e a with
  | some t => exact check_map f ok
  | none =>
    cases eq : check Γ (e.map f) a with
    | none => rfl
    | some u =>
      obtain ⟨hu, unique⟩ := (check_eq_some_iff u).mp eq
      obtain ⟨t, ht, _⟩ := recover_map f hu
      have unamb : Unambiguous Γ e a := by
        intro l r hl hr
        apply Core.Term.map_injective f inj
        apply unique <;> simp only [Core.Term.erase_map, forget_map, hl, hr]
      cases ok.symm.trans ((check_eq_some_iff t).mpr ⟨ht, unamb⟩)

end Silmaril.Logic.Lem.Inference.Proofs.Isolation

namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation.Proofs
section
open Core
variable {w v : World} {ns : Namespace} {ls : List String} {src : Surface.ExprNode}
  {u : Inference.Expr w.frag ls.length}

theorem resolve_scope (i : ScopeMap w v)
    {e} (h : Resolved w ns ls src e) : Resolved v ns ls src (e.map i.hom) := by
  have data (s) (c) : i.hom s (w.data s c) = v.data s c := congrFun (congrFun i.data s) c
  have lists (s) (c) : i.hom s (w.lists s c) = v.lists s c := congrFun (congrFun i.lists s) c
  induction h with
  | var p q => exact .var p q
  | global c p k eq => exact .global _ p k (i.names _ _ eq)
  | bool => exact .bool
  | paren _ ih => exact .paren ih
  | block _ ih => exact .block ih
  | app _ _ hf ha => exact .app hf ha
  | binop _ ih => exact .binop ih
  | cons _ ih => exact .cons ih
  | lam d s c _ ih => exact .lam d s c ih
  | letIn b c _ _ hr he => exact .letIn b c hr he
  | ite _ _ _ hc ht hf =>
    simp only [Inference.Expr.map]; rw [data _ Data.Sym.cond]
    exact .ite hc ht hf
  | pair _ _ hl hr =>
    simp only [Inference.Expr.map]; rw [data _ Data.Sym.pair]
    exact .pair hl hr
  | tuple _ _ hl hr =>
    simp only [Inference.Expr.map]; rw [data _ Data.Sym.pair]
    exact .tuple hl hr
  | nil =>
    simp only [Inference.Expr.map]; rw [lists _ Lists.Sym.nil]
    exact .nil
  | list _ _ hh ht =>
    simp only [Inference.Expr.map]; rw [lists _ Lists.Sym.cons]
    exact .list hh ht

theorem map_expr {S T : Lem.Development.Signature} (i : Lem.Development.Embedding S T)
    {e} (h : Resolved S.world ns ls src e) : Resolved T.world ns ls src (e.map i.hom) :=
  resolve_scope (.ofEmbedding i) h

theorem resolve_map (i : Extension w v) (h : Resolved w ns ls src u) :
    Resolved v ns ls src (u.map i.hom) := by
  rw [← Lem.Development.inclusion_hom Lem.Development.pinned i (Lem.Development.fixed w)]
  exact map_expr (Lem.Development.inclusion Lem.Development.pinned i (Lem.Development.fixed w)) h

variable {n : Nat} {Γ : Ctx n ls.length} {a : Ty n}

/-- Rigid checking of an earlier resolved tree commutes with reallocation.
The resolution in the new world may be independently obtained. -/
theorem check_extension (i : Extension w v) (h : Resolved w ns ls src u)
    {u'} (k : Resolved v ns ls src u') :
    Inference.check Γ u' a = (Inference.check Γ u a).map (Term.map i.hom) := by
  rw [k.unique (resolve_map i h)]
  exact Inference.Proofs.Isolation.check_map_eq i.hom i.injective u

variable {t : ClosedBool w.frag} {z : Inference.Expr w.frag 0}

theorem scope_term (i : ScopeMap w v) (c : Claim v)
    (h : Resolved w c.scope [] c.source.val z)
    (ok : Inference.check Fin.elim0 z .bool = some t)
    (ordinary : Ordinary c) :
    c.term = t.map i.hom := by
  have moved := resolve_scope i h
  have check := Inference.Proofs.Isolation.check_map i.hom ok
  refine ((Resolved.check_iff_unique (ps := []) moved (t.map i.hom)).mp check c.term).mp ?_
  rcases ordinary with stock | admitted
  · rw [((moved.lowers_iff stock).mp c.lowers).2]
    exact moved
  · exact admitted

theorem claim_term (i : Extension w v) (c : Claim v)
    (h : Resolved w c.scope [] c.source.val z)
    (ok : Inference.check Fin.elim0 z .bool = some t)
    (ordinary : Ordinary c) :
    c.term = t.map i.hom := by
  rw [← Lem.Development.inclusion_hom Lem.Development.pinned i (Lem.Development.fixed w)]
  exact scope_term (.ofEmbedding (Lem.Development.inclusion Lem.Development.pinned i
    (Lem.Development.fixed w))) c h ok ordinary

theorem claim_run (i : Extension w v) (c : Claim v)
    (h : Resolved w c.scope [] c.source.val z)
    (ok : Inference.check Fin.elim0 z .bool = some t)
    (ordinary : Ordinary c) :
    c.run = @Term.value _ w.types _ _ w.runtime t Fin.elim0 := by
  rw [c.run_at i.types_eq, claim_term i c h ok ordinary]
  simp only [Term.value, Term.eval_map, Extension.runtime_reduct]
  rfl

variable {v' : World}

theorem claim_same (i : Extension w v) (j : Extension w v') (c : Claim v) (c' : Claim v')
    (same : c.job = c'.job)
    {e : Inference.Expr w.frag 0} {b : ClosedBool w.frag}
    (h : Resolved w c.scope [] c.source.val e)
    (ok : Inference.check Fin.elim0 e .bool = some b)
    (p : Ordinary c)
    (q : Ordinary c') :
    c.run = c'.run := by
  obtain ⟨_, scope, _, source⟩ := Job.claim.inj same
  rw [claim_run i c h ok p, claim_run j c' (by rw [← scope, ← source]; exact h) ok q]

end

open Surface (File)
variable {t : Surface.Target} {reg : Registry} {fs gs : List File} {w v : World}
    {b : Build t reg w fs} {c : Build t reg w gs} {k : Key}
theorem determined_global {ns : Namespace} {p : Surface.Path} {x kind l} (h : ns.Resolves (components p) x)
    {c : w.frag.Const ⟨0, .bool⟩} (hc : w.lookup x = some ⟨_, c⟩) :
    Determined w (.claim k ns kind ⟨l, .ident p⟩) := by
  let b : ClosedBool w.frag := Core.Term.global ⟨⟨0, .bool⟩, c, Fin.elim0⟩
  have unique (z : ClosedBool w.frag) (hz : Inference.forget z.erase = .global c) : z = b := by
    apply Core.Term.erase_injective
    generalize he : z.erase = e at hz ⊢
    cases e <;> simp only [Inference.forget, reduceCtorEq] at hz
    rename_i r
    obtain ⟨s, y, args⟩ := r
    cases hz
    have eq : args = Fin.elim0 := by funext i; exact i.elim0
    rw [eq]; rfl
  exact ⟨.global c, b, .global c rfl h hc, (Inference.check_eq_some_iff b).mpr
    ⟨rfl, fun a b ha hb => (unique a ha).trans (unique b hb).symm⟩⟩

private theorem claim_mem (h : Shallow.NamedClaim b k) :
    Job.claim k h.claim.scope h.claim.kind h.claim.source ∈ b.files.jobs := by
  have mem := List.mem_of_find?_eq_some h.found
  have hc : h.claim.job ∈ b.obligations.map Obligation.job :=
    List.mem_map.mpr ⟨h.claim.obligation, b.obligation_mem mem, rfl⟩
  rw [b.obligations_eq] at hc
  simpa [Claim.job, h.key_eq] using (List.mem_filter.mp hc).1

theorem unique_of_single {jobs : List Job} {k} {j} (one : claimJobs jobs k = [j]) : UniqueJob jobs k := by
  have onlyKey {ns kind e} (h : Job.claim k ns kind e ∈ jobs) : Job.claim k ns kind e = j := by
    have mem : Job.claim k ns kind e ∈ claimJobs jobs k := List.mem_filter.mpr ⟨h, by simp⟩
    simpa only [one, List.mem_singleton] using mem
  exact fun _ _ _ _ _ _ h h' => (onlyKey h).trans (onlyKey h').symm

theorem named_job_eq (perm : b.files.jobs.Perm c.files.jobs) (un : UniqueJob b.files.jobs k)
    (h : Shallow.NamedClaim b k) (g : Shallow.NamedClaim c k) : h.claim.job = g.claim.job := by
  have same := un _ _ _ _ _ _ (claim_mem h) (perm.mem_iff.mpr (claim_mem g))
  simpa only [Claim.job, h.key_eq, g.key_eq] using same

theorem named_run (i : Extension v b.world) (j : Extension v c.world)
    (perm : b.files.jobs.Perm c.files.jobs) (un : UniqueJob b.files.jobs k)
    (h : Shallow.NamedClaim b k) (g : Shallow.NamedClaim c k)
    (det : Determined v h.claim.job) (p : Ordinary h.claim) (q : Ordinary g.claim) :
    h.claim.run = g.claim.run := by
  have jobs := named_job_eq perm un h g
  obtain ⟨_, _, e, d⟩ := det
  exact claim_same i j h.claim g.claim jobs e d p q

variable {r : Rules} {D : Core.TypeModel} {hooks : Hooks (some r) D} {prev xs ys : List File}
    {a : DevelopmentWith r D prev} {l : DevelopmentWith r D (prev ++ xs)}
    {q : DevelopmentWith r D (prev ++ ys)}

theorem after_run (ind : Independent xs) (perm : xs.Perm ys)
    (ok : linkAfter hooks a xs = .ok l) (ok' : linkAfter hooks a ys = .ok q)
    (un : UniqueJob l.files.jobs k) (h : Shallow.NamedClaim l k) (g : Shallow.NamedClaim q k)
    (det : Determined a.world h.claim.job) (p₁ : Ordinary h.claim) (p₂ : Ordinary g.claim) :
    h.claim.run = g.claim.run := by
  have order := after_jobs_perm ind perm ok ok'
  obtain ⟨left, rfl, _⟩ := after_ok ok
  obtain ⟨right, rfl, _⟩ := after_ok ok'
  exact named_run (b := a.append left) (c := a.append right) left.files.extension right.files.extension
    order un h g det p₁ p₂

end Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation.Proofs
