module

public import Silmaril.Logic.Lem.Scheduling.Isolation.Defs
import Silmaril.Proofs.Logic.Lem.Scheduling.Isolation.Scopes
import Silmaril.Proofs.Logic.Lem.Scheduling.Isolation.Claims

/-! # Reordering independent files over common imports -/

public section
namespace Silmaril.Logic.Lem
open Core
namespace Inference
variable {F G : Fragment} {n d : Nat} {a : Ty n} {Γ : Ctx n d}

theorem forget_map (f : Hom F G) (t : Core.Linked F n d) :
    forget (t.map f) = (forget t).map f :=
  Proofs.Isolation.forget_map f t

/-- Any typing after renaming reconstructs a typing of the original implicit tree. -/
theorem recover_map (f : Hom F G) {e : Expr F d} {u : Core.Term G Γ a}
    (h : forget u.erase = e.map f) :
    ∃ t : Core.Term F Γ a, forget t.erase = e ∧ t.map f = u :=
  Proofs.Isolation.recover_map f h

/-- Successful rigid inference is preserved by every scheme-preserving map. -/
theorem check_map (f : Hom F G) {e : Expr F d} {t : Core.Term F Γ a}
    (h : check Γ e a = some t) : check Γ (e.map f) a = some (t.map f) :=
  Proofs.Isolation.check_map f h

/-- Under injection this also reflects failure, including ambiguous reconstruction. -/
theorem check_map_eq (f : Hom F G) (inj : ∀ s, Function.Injective (f s)) (e : Expr F d) :
    check Γ (e.map f) a = (check Γ e a).map (Core.Term.map f) :=
  Proofs.Isolation.check_map_eq f inj e

end Inference

namespace Elaboration
open Scheduling.Isolation
variable {w v : World} {ns : Namespace} {ls : List String} {src : Surface.ExprNode}
  {u : Inference.Expr w.frag ls.length} {n : Nat} {Γ : Ctx n ls.length} {a : Ty n}

/-- Source resolution at a fixed namespace respects embeddings of linked developments. -/
theorem Resolved.embedding {S T : Lem.Development.Signature} (i : Lem.Development.Embedding S T)
    {e} (h : Resolved S.world ns ls src e) : Resolved T.world ns ls src (e.map i.hom) :=
  Scheduling.Isolation.Proofs.map_expr i h

theorem Resolved.map (i : Extension w v) (h : Resolved w ns ls src u) :
    Resolved v ns ls src (u.map i.hom) :=
  Scheduling.Isolation.Proofs.resolve_map i h

/-- Compares independent resolutions of the same source, including under binders. -/
theorem Resolved.check_extension (i : Extension w v) (h : Resolved w ns ls src u)
    {u'} (k : Resolved v ns ls src u') :
    Inference.check Γ u' a = (Inference.check Γ u a).map (Term.map i.hom) :=
  Scheduling.Isolation.Proofs.check_extension i h k

namespace Scheduling.Isolation

/-- Ordinary resolution uses only canonical names and the two intrinsic libraries. -/
theorem ScopeMap.resolve (i : ScopeMap w v) (h : Resolved w ns ls src u) :
    Resolved v ns ls src (u.map i.hom) :=
  Proofs.resolve_scope i h

theorem ScopeMap.claim_term (i : ScopeMap w v) (c : Claim v)
    {z : Inference.Expr w.frag 0} {t : ClosedBool w.frag}
    (h : Resolved w c.scope [] c.source.val z)
    (ok : Inference.check Fin.elim0 z .bool = some t) (ordinary : Ordinary c) :
    c.term = t.map i.hom :=
  Proofs.scope_term i c h ok ordinary

theorem unique_of_single {jobs : List Job} {k j} (one : claimJobs jobs k = [j]) : UniqueJob jobs k :=
  Proofs.unique_of_single one

section
variable {t : Surface.Target} {reg out : Registry} {fs gs : List Surface.File}
  {f : Surface.File} {name : String} {w u v v' : World} {hooks : Hooks w.rules w.types} {n m : Nat}

/-- Recover the same source and scope from unambiguous lookups in either order. -/
theorem named_job_eq {b : Build t reg w fs} {c : Build t reg w gs} {k}
    (perm : b.files.jobs.Perm c.files.jobs) (un : UniqueJob b.files.jobs k)
    (h : Shallow.NamedClaim b k) (g : Shallow.NamedClaim c k) : h.claim.job = g.claim.job :=
  Proofs.named_job_eq perm un h g

/-- In particular every development from the empty registry has this invariant. -/
theorem closed_files {out fs} (h : reg.Closed) (a : Files t reg w fs out v) : out.Closed :=
  Proofs.closed_files h a

/-- Exact initial scope, including built-ins and the order of visible imports. -/
theorem hidden_scope (h : reg.Closed) (chain : Files t reg w fs out v)
    (hidden : Hidden fs f) :
    fileScope out v f name = fileScope reg w f name :=
  Proofs.hidden_scope h chain hidden

/-- A hidden prefix cannot impose a variable-name restriction. -/
theorem hidden_nameRules (h : reg.Closed) (chain : Files t reg w fs out v)
    (hidden : Hidden fs f) (jobs : List Job) :
    nameRules out f jobs = nameRules reg f jobs :=
  Proofs.hidden_nameRules h chain hidden jobs

/-- The executable layout yields the same scope and jobs or the same diagnostic. -/
theorem hidden_layout (h : reg.Closed) (chain : Files t reg w fs out v)
    (hidden : Hidden fs f)
    (hooks : Hooks w.rules w.types) (n : Nat) :
    (layoutWith (hooks.forward chain.extension).plan t (origin f) n (fileScope out v f name) f.decls).map
      Subtype.val = (layoutWith hooks.plan t (origin f) n (fileScope reg w f name) f.decls).map Subtype.val :=
  Proofs.hidden_layout h chain hidden hooks n

/-- Apply isolation at actual successful file checks. Global allocations may differ. -/
theorem same_layout (chain : Files t reg w fs out u) (cl : reg.Closed)
    (hidden : Hidden fs f)
    {r r'} {a : TypedFile t reg w f v} {b : TypedFile t out u f v'}
    (ok : elaborateFileWith t reg w hooks f r = .ok ⟨v, a⟩)
    (ok' : elaborateFileWith t out u (hooks.forward chain.extension) f r' = .ok ⟨v', b⟩) :
    a.finalScope = b.finalScope ∧ a.jobs = b.jobs :=
  Proofs.same_layout chain cl hidden ok ok'

/-- Under a common policy, even different schedules give the same multiset of jobs. -/
theorem jobs_perm (cl : reg.Closed) (ind : Independent fs) (perm : fs.Perm gs)
    {b : Build t reg w fs} {c : Build t reg w gs}
    (ok : buildWith t reg w hooks n fs = .ok b) (ok' : buildWith t reg w hooks m gs = .ok c) :
    b.files.jobs.Perm c.files.jobs :=
  Proofs.jobs_perm cl ind perm ok ok'

end

variable {w v v' : World} {t : ClosedBool w.frag} {z : Inference.Expr w.frag 0}

/-- Compare independently checked bodies through the actual embedding of globals. -/
theorem claim_term (i : Extension w v) (c : Claim v)
    (h : Resolved w c.scope [] c.source.val z)
    (ok : Inference.check Fin.elim0 z .bool = some t)
    (ordinary : Ordinary c) :
    c.term = t.map i.hom :=
  Proofs.claim_term i c h ok ordinary

theorem claim_run (i : Extension w v) (c : Claim v)
    (h : Resolved w c.scope [] c.source.val z)
    (ok : Inference.check Fin.elim0 z .bool = some t)
    (ordinary : Ordinary c) :
    c.run = @Term.value _ w.types _ _ w.runtime t Fin.elim0 :=
  Proofs.claim_run i c h ok ordinary

/-- Two allocations over a common predecessor give the same Boolean result. -/
theorem claim_same (i : Extension w v) (j : Extension w v') (c : Claim v) (c' : Claim v')
    (same : c.job = c'.job)
    {e : Inference.Expr w.frag 0} {b : ClosedBool w.frag}
    (h : Resolved w c.scope [] c.source.val e)
    (ok : Inference.check Fin.elim0 e .bool = some b)
    (p : Ordinary c)
    (q : Ordinary c') :
    c.run = c'.run :=
  Proofs.claim_same i j c c' same h ok p q

/-- A uniquely named monomorphic Boolean already present before the new files. -/
theorem Determined.global {ns : Namespace} {p : Surface.Path} {k x : Key} {kind l} (h : ns.Resolves (components p) x)
    {c : w.frag.Const ⟨0, .bool⟩} (hc : w.lookup x = some ⟨_, c⟩) :
    Determined w (.claim k ns kind ⟨l, .ident p⟩) :=
  Proofs.determined_global h hc

variable {r : Rules} {D : Core.TypeModel} {hooks : Hooks (some r) D} {prev xs ys : List Surface.File}
    {a : DevelopmentWith r D prev} {b : DevelopmentWith r D (prev ++ xs)}
    {c : DevelopmentWith r D (prev ++ ys)} {k : Key}

/-- The old prefix is retained. The appended independent files may share any of its exports. -/
theorem after_jobs_perm (ind : Independent xs) (perm : xs.Perm ys)
    (ok : linkAfter hooks a xs = .ok b) (ok' : linkAfter hooks a ys = .ok c) :
    b.files.jobs.Perm c.files.jobs :=
  Proofs.after_jobs_perm ind perm ok ok'

/-- Includes polymorphic obligations. The conclusion concerns their source jobs. -/
theorem after_obligations_perm (ind : Independent xs) (perm : xs.Perm ys)
    (ok : linkAfter hooks a xs = .ok b) (ok' : linkAfter hooks a ys = .ok c) :
    (b.obligations.map Obligation.job).Perm (c.obligations.map Obligation.job) := by
  rw [b.obligations_eq, c.obligations_eq]
  exact (after_jobs_perm ind perm ok ok').filter _

/-- Concrete lookup agrees at a unique key when both claims are ordinary and the
recorded job resolves and checks against the imports alone. -/
theorem after_run (ind : Independent xs) (perm : xs.Perm ys)
    (ok : linkAfter hooks a xs = .ok b) (ok' : linkAfter hooks a ys = .ok c)
    (un : UniqueJob b.files.jobs k) (h : Shallow.NamedClaim b k) (g : Shallow.NamedClaim c k)
    (det : Determined a.world h.claim.job) (p₁ : Ordinary h.claim) (p₂ : Ordinary g.claim) :
    h.claim.run = g.claim.run :=
  Proofs.after_run ind perm ok ok' un h g det p₁ p₂

end Scheduling.Isolation
end Elaboration
end Silmaril.Logic.Lem
