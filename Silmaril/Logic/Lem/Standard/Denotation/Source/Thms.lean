module

public import Silmaril.Logic.Lem.Standard.Denotation.Source.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Source
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Equations
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Qualified

/-! # Replacing compiled history equations by original source clauses -/

public section
namespace Silmaril.Logic.Lem.Standard.Denotation
open Core Elaboration CrossTarget.Scheduled Reconstruction.Expression

variable {t : Surface.Target} {ss : Sources} {d : CrossTarget.Spine t ss} {k : Key} {a : Origin d k}

/-- Every ordinary job admits the syntactic part of `Clause.ordinary`.
The tree and lexical imports do not depend on the candidate model. -/
theorem ordinary_tree {ns spec rhs} (job : Job.definition k ns spec rhs ∈ d.jobs) :
    ∃ (w : World) (sig : Elaboration.Signature) (b : Checked w ns sig.params [] Fin.elim0 rhs.val sig.result)
      (_ : Elaboration.Admitted w ns rhs.val spec sig b.term) (_ : w.lookup k = none)
      (_ : Extension (w.extend k sig.scheme b.term (Shape.exportKey w ns spec rhs sig)) d.world)
      (tree : Derivation w ns sig.params [] Fin.elim0 rhs.val sig.result),
      tree.Valid ∧ tree.emit Installed.code = b.term := Proofs.ordinary d job

/-- A successful direct recheck supplies the independent class reading. -/
theorem direct_clause (o : Original a) (m : o.body.mixed = false) :
    ∃ r : Clause d k, ∃ src : RHS o.source false, ∀ N : Interpretation d.world.frag,
      (r.laws N ↔ HasData d.world N) ∧ (r.holds N ↔ src.Agrees N) := Proofs.direct o m

/-- Recover the original mixed tree, with exact child syntax at every
step, before supplying any semantic clauses or model. -/
theorem mixed_tree (o : Original a) (m : o.body.mixed = true) :
    ∃ tree : Mixed o.source (Installed a.site.before a.site.scope.visible o.source.params),
      tree.meets Installed.code Installed.matches ∧
      Classes.abstractArgs (a.q.domains Ty.param) (tree.emit Installed.code) = o.body.term :=
  Proofs.mixed o m

/-- A vocabulary of independent source operations can also certify
the same installation by checking syntax at the original boundary. -/
theorem mixed_saved (o : Original a) {X : Forms o.source.params} (tree : Mixed o.source X)
    {code : Handler X (Reconstruction.Expression.Site.Code a.site.before.frag)}
    (eq : Classes.abstractArgs (a.q.domains Ty.param) (tree.emit code) = o.body.term) :
    Stored a.site.after k (s := a.q.lower)
      ((Classes.abstractArgs (a.q.domains Ty.param) (tree.emit code)).map a.site.install.extension.hom) :=
  eq.symm ▸ o.stored

/-- A clause holds in every admitted final model that realizes the
primitive operations used to interpret its source. -/
theorem Clause.admitted (r : Clause d k) (P : Development.InstallPolicy) C
    (N : (Development.linked d.development P C).Model) (laws : r.laws N.val) : r.holds N.val :=
  Proofs.admitted d P C N.val N.property r laws

/-- Apply a qualified symbol to open, arbitrarily specialized dictionary
terms. The independently interpreted mixed tree sees the original locals. -/
theorem mixed_apply {x : Input a} {X : Forms x.params} {tree : Mixed x X} {code μ saved}
    {N : Interpretation d.world.frag} (h : (Clause.mixed x tree code μ saved).holds N)
    {n l} {Γ : Ctx n l} (σ : Fin a.q.plain.arity → Ty n)
    (ds : ∀ i, Term d.world.frag Γ (a.q.domains σ i)) (δ : TyEnv n) (ρ : @Env _ _ N.types δ Γ) :
    letI := N.types
    atScheme a.q.plain.body σ δ ((a.q.apply a.final σ ds).eval N.terms δ ρ) =
      tree.denote μ (N.reduct a.site.through.hom) (fun i => (σ i).denote δ)
        (Indreln.Binders.extend (fun i => i.elim0) (arguments a.q σ δ (fun i => (ds i).eval N.terms δ ρ))) := by
  let _ := N.types
  erw [Classes.Qualified.eval_invoke, Proofs.invoke]
  exact h _ _

open Development.Target VerifiedTargets
universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}

/-- An exact admission criterion using original source equations at
any chosen keys. Uncovered history rows and *all* input checks remain
mandatory. No assumption says the model obeys the history equations. -/
theorem admitted_iff (E : EquationCompiler c) (d : CrossTarget.Spine t ss)
    (P : Development.InstallPolicy) (C : Development.Contract (World.start d.policy d.types).frag)
    (use : ∀ k, Option (Clause d k)) (N : B.Mod (c.sig d.world.frag))
    (laws : ∀ k r, use k = some r → r.laws (c.mod _ N)) :
    let e := d.development.files.extension
    let M := c.mod d.world.frag N
    M ∈ (Development.linked d.development P C).contract.admitted ↔
      permitted P e C (M.reduct (includeImports e)) ∧
      (∀ k r, use k = some r → r.holds M) ∧
      (∀ entry ∈ E.equations e, use entry.1 = none → (B.I.obj (c.sig d.world.frag)).Sat N entry.2) :=
  Proofs.admission E d P C use N laws

end Silmaril.Logic.Lem.Standard.Denotation
