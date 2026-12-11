module

public import Silmaril.Logic.Lem.Standard.Denotation.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Sites
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
public import Silmaril.Logic.Lem.Development.Coverage.Thms
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Sites
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Admission
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Qualified

/-! # Source equations in all admitted models of a Lem link -/

public section
namespace Silmaril.Logic.Lem.Standard.Denotation
open Core Elaboration Development CrossTarget.Scheduled

variable {w u z : World} {t : Surface.Target} {reg : Registry} {fs : List Surface.File}
  {k : Key} {s : Scheme}

/-- Each actual installation job occurs at an active site of the input. -/
theorem installation (b : Build t reg w fs) {ns decl pub} (job : Job.install ns decl pub ∈ b.files.jobs) :
    InSources fs ns.path decl.val ∧ active t decl.val ∧
    ∃ a ∈ sites b.files, a.job = Job.install ns decl pub :=
  ⟨(b.install_origin job).1, (b.install_origin job).2.1, Proofs.job_site b.files job⟩

theorem site_cut (b : Build t reg w fs) {a} (h : a ∈ sites b.files) :
    ∃ pre, Cut b.files.extension pre a.through := Proofs.site_cut _ h

theorem introduction (e : Extension w z) {c : z.frag.Const s}
    (fresh : w.lookup k = none) (found : z.lookup k = some ⟨s, c⟩) : Introduction e k s c :=
  Proofs.introduction e fresh found

/-- Every public callable has an introduction *inside this job* and
survives under its canonical key. This includes multi-symbol jobs. -/
theorem published (a : Site z) {x} (hx : x ∈ a.pub.values) :
    ∃ (s : Scheme) (c : a.after.frag.Const s), Introduction a.install.extension (a.scope.key x) s c ∧
      z.lookup (a.scope.key x) = some ⟨s, a.suffix.hom s c⟩ := Proofs.published a hx

/-- Cut within the actual job and then lift to the full link. -/
theorem Cut.inside {v} {e : Extension w z} {a : Site z} {l : Extension w a.before}
    (h : Cut e l a.through) {f : Extension a.before u} {step : Extension u v} {r : Extension v a.after}
    (j : Cut a.install.extension f (step.comp r)) : Cut e (l.comp f) (step.comp (r.comp a.suffix)) :=
  ⟨h.hom.trans (congrArg (fun g => l.hom.comp (g.comp a.suffix.hom)) j.hom),
   fun P C => (h.contract P C).trans (congrArg (follow P a.suffix) (j.contract P (follow P l C)))⟩

/-- A definitional step computes its checked body in the preceding
reduct at every assignment, even when several adapters run in one job. -/
theorem Cut.defined (P : InstallPolicy) (C : Contract w.frag)
    {e : Extension w z} {pre : Extension w u} {b : Body u.frag s} {fresh : u.lookup k = none}
    {g : Option (Shape.Scheme s)} {post : Extension (u.extend k s b g) z}
    (cut : Cut e pre ((Extension.add u k s b fresh g).comp post))
    {N : Interpretation z.frag} (h : N ∈ (follow P e C).admitted) :
    letI := N.types
    N.terms _ (post.hom s (.inr .fresh)) = b.value (N.terms.reduct (Hom.left.comp post.hom)) :=
  Proofs.defined P C cut h

/-- A necessary and sufficient *local* supply law for a primitive batch.
Use an independently specified relation on old and fresh tables. A suffix
may reject some tables, so the exact converse tests only survivable joins. -/
theorem Cut.primitive_iff (P : InstallPolicy) (C : Contract w.frag)
    {e : Extension w z} {pre : Extension w u} {p : Primitives u} {ok : u.rules.isSome}
    {post : Extension (u.install p) z}
    (cut : Cut e pre ((Extension.install u p ok).comp post)) (R : PrimitiveRelation u.frag p.frag) :
    (∀ N ∈ (follow P e C).admitted,
      R (N.reduct (Hom.left.comp post.hom)) (N.reduct (Hom.right.comp post.hom)).terms) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P p).admitted →
      join M a ∈ canExtend P post Set.univ → R M a :=
  Proofs.primitive_iff P C cut R

/-- The equation of an original saved *definition* follows from its
introduction, even inside an installer. This does not apply to inlineAt. -/
theorem stored (P : InstallPolicy) (e : Extension w z) (C : Contract w.frag)
    {c : z.frag.Const s} {b : Body z.frag s} (old : w.lookup k = none)
    (key : z.lookup k = some ⟨s, c⟩) (saved : Stored z k b)
    {N : Interpretation z.frag} (h : N ∈ (follow P e C).admitted) :
    letI := N.types
    N.terms s c = b.value N.terms := Proofs.stored P e C old key saved h

/-- Foreign operations installed by a definitional wrapper. Certify its
syntax against the catalogue template. Only the inclusion of the
catalogue's primitive basis is a semantic premise. -/
theorem template (P : InstallPolicy) (e : Extension w z) (C : Contract w.frag)
    {c : z.frag.Const s} (old : w.lookup k = none) (key : z.lookup k = some ⟨s, c⟩)
    {F : Fragment} (b : Body F s) (f : Hom F w.frag) (syntaxEq : Stored z k (b.map (f.comp e.hom)))
    {N : Interpretation z.frag} (h : N ∈ (follow P e C).admitted)
    (M : @Model N.types F) (basis : ((N.reduct e.hom).reduct f).terms = M) :
    letI := N.types
    N.terms s c = b.value M := by
  let _ := N.types
  rw [stored P e C old key syntaxEq h, ← basis]
  exact funext fun δ => Term.eval_map (f.comp e.hom) _ δ b _

theorem data_iff (e : Extension w z) (N : Interpretation z.frag) :
    HasData w (N.reduct e.hom) ↔ HasData z N := Proofs.data_iff e N

variable {ss : Sources} {d : CrossTarget.Spine t ss} {a : Origin d k}

/-- One reading of the actual qualified job works in *every* admitted
expansion of *every* input contract preserving ordinary data operations. -/
theorem qualified (o : Original a) :
    ∃ r : RHS o.source o.body.mixed,
      ∀ (P : InstallPolicy) C (N : (linked d.development P C).Model),
        HasData d.world N.val → r.Agrees N.val := Proofs.qualified o

/-- Exactly the admitted inputs that can finish the actual files have
an expansion satisfying the source equations of *all* verified
qualified jobs simultaneously. Use `Development.surjective` for a
sufficient stepwise coverage check. -/
theorem expand (d : CrossTarget.Spine t ss) (P : InstallPolicy) (C : Contract (World.start d.policy d.types).frag)
    (M : (Development.Signature.mk _ C).Model) (data : HasData (World.start d.policy d.types) M.val) :
    M.val ∈ canExtend P d.development.files.extension Set.univ ↔
      ∃ N : (linked d.development P C).Model, N.val.reduct d.development.files.extension.hom = M.val ∧
        ∀ k (a : Origin d k) (o : Original a), ∃ r : RHS o.source o.body.mixed, r.Agrees N.val :=
  Proofs.expand d P C M data

/-- Specialize at arbitrary types and apply the exported symbol to
dictionary expressions from the open calling environment. -/
theorem RHS.Agrees.apply {x : Input a} {m : Bool} {r : RHS x m} {N : Interpretation d.world.frag}
    (h : r.Agrees N) {n l} {Γ : Ctx n l} (σ : Fin a.q.plain.arity → Ty n)
    (ds : ∀ i, Term d.world.frag Γ (a.q.domains σ i)) (δ : TyEnv n) (ρ : @Env _ _ N.types δ Γ)
    (v : @Val _ N.types δ (a.q.plain.body.subst σ)) :
    letI := N.types
    r.denotes (N.terms.reduct a.site.through.hom) (fun i => (σ i).denote δ)
      (arguments a.q σ δ (fun i => (ds i).eval N.terms δ ρ)) (atScheme a.q.plain.body σ δ v) ↔
    v = (a.q.apply a.final σ ds).eval N.terms δ ρ := by
  let _ := N.types
  erw [h, Classes.Qualified.eval_invoke, ← Proofs.invoke]
  exact cast_inj _

end Silmaril.Logic.Lem.Standard.Denotation
