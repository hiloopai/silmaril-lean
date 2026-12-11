module

public import Silmaril.Logic.Lem.Standard.Denotation.Source.Read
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

/-- Track the chosen component through any history, including when
several copies of the scalar basis have identical reference values. -/
theorem libraryHereWith_along (p : Prepared t) {r : Rules} (inc : Component p.rules r p.types)
    {w v : World} (hr : w.rules = some r) (hd : w.types = p.types) (e : Extension w v) :
    letI := Library.Scalar.types p.types
    (libraryHereWith p inc (e.rules_eq.trans hr) (e.types_eq.trans hd)).hom =
      (libraryHereWith p inc hr hd).hom.comp e.hom :=
  Proofs.libraryHereWith_along p inc hr hd e

/-- The scalar inclusion used in an intermediate world refers to the
original input symbols, even after a carrier transport. -/
theorem libraryAlong_hom (p : Prepared t) {w : World} (e : Extension (World.start p.rules p.types) w) :
    letI := Library.Scalar.types p.types
    (libraryHere p e.rules_eq e.types_eq).hom = (libraryImports p).comp e.hom :=
  libraryHereWith_along p (.refl _) rfl rfl e

/-- The chosen component has the full standard table in the runtime
of any preceding world with these rules and carriers. -/
theorem libraryHereWith_basis (p : Prepared t) {r : Rules} (inc : Component p.rules r p.types)
    {w : World} (hr : w.rules = some r) (hd : w.types = p.types) :
    letI := Library.Scalar.types p.types
    (Development.runtime w).reduct (libraryHereWith p inc hr hd).hom = ⟨_, Library.Adapter.model p.types⟩ :=
  Proofs.libraryHereWith_basis p inc hr hd

/-- In the designated input, the scalar and Boolean primitives have
the prescribed interpretation. Other inputs must establish this law
or supply narrower operation-specific justifications. -/
theorem library_basis (p : Prepared t) :
    (Development.runtime (World.start p.rules p.types)).reduct (libraryImports p) =
      ⟨_, Library.Adapter.model p.types⟩ := libraryHereWith_basis p (.refl _) rfl rfl

/-- A standard library table suffices for every certified wrapper
over that inclusion. -/
theorem Catalogue.basis_law (p : Catalogue d k) (N : Interpretation d.world.frag)
    {base : TypeModel} (h : p.basis N base) : (Clause.catalogue p).laws N :=
  Proofs.basis_law p N h

/-- In an admitted model, the exported symbol realizes the catalogue
operation exactly when its individual incoming slot does. -/
theorem Catalogue.holds_iff (p : Catalogue d k) (P : Development.InstallPolicy) C
    (N : (Development.linked d.development P C).Model) :
    (Clause.catalogue p).holds N.val ↔ (Clause.catalogue p).laws N.val :=
  Proofs.catalogue_iff p N.val (fun _ _ _ key saved =>
    stored P d.development.files.extension C rfl key saved N.property)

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

/-- The qualified references need only standard data. Supply realization
laws for the other forms at the actual preceding interpretation. -/
theorem mixed_laws {x : Input a} {X : Forms x.params} (μ : Meaning a.site.before X)
    (tree : Mixed x (X.sum (Calls x)))
    {code : Handler X (Reconstruction.Expression.Site.Code a.site.before.frag)}
    {ok : Condition X a.site.before.frag}
    (used : tree.meets (code.sum (Calls.code x)) (ok.sum (Calls.ready x)))
    (N : Interpretation d.world.frag) (data : HasData d.world N)
    (lists : (N.reduct d.world.lists).terms = @Lists.model N.types)
    (forms : ∀ δ, letI := N.types
      Realizes (N.reduct a.site.through.hom).terms δ code ok (μ (N.reduct a.site.through.hom) δ)) :
    tree.laws (code.sum (Calls.code x)) (withCalls x μ) (N.reduct a.site.through.hom) :=
  Proofs.mixed_laws μ tree used N data lists forms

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

/-- In an admitted target model, validating a proposed result of a
mixed call is equivalent to comparing it with the original source
tree under every open valuation. -/
theorem mixed_equation_iff (E : EquationCompiler c) {x : Input a} {X : Forms x.params}
    {tree : Mixed x X} {code μ saved} (P : Development.InstallPolicy) C (N : B.Mod (c.sig d.world.frag))
    (h : c.mod _ N ∈ (Development.linked d.development P C).contract.admitted)
    (laws : (Clause.mixed x tree code μ saved).laws (c.mod _ N))
    {n l} {Γ : Ctx n l} (σ : Fin a.q.plain.arity → Ty n)
    (ds : ∀ i, Term d.world.frag Γ (a.q.domains σ i)) (v : Term d.world.frag Γ (a.q.plain.body.subst σ)) :
    let M : Interpretation d.world.frag := c.mod _ N
    letI := M.types
    (B.I.obj (c.sig d.world.frag)).Sat N (E.emit (a.q.apply a.final σ ds) v) ↔
      ∀ δ ρ, tree.denote μ (M.reduct a.site.through.hom) (fun i => (σ i).denote δ)
        (Indreln.Binders.extend (fun i => i.elim0) (arguments a.q σ δ (fun i => (ds i).eval M.terms δ ρ))) =
        atScheme a.q.plain.body σ δ (v.eval M.terms δ ρ) := by
  have hc := (Clause.mixed x tree code μ saved).admitted P C ⟨_, h⟩ laws
  refine ((E.sat N _ _).trans (ToHOL.equation_holds_iff _ _ _)).trans (forall_congr' fun δ => forall_congr' fun ρ => ?_)
  erw [← mixed_apply hc σ ds δ ρ]; exact (cast_inj _).symm

/-- An exact admission criterion using original source equations at
any chosen keys. Uncovered history rows and *all* input checks remain
mandatory. No assumption says the model obeys the history equations. -/
theorem admitted_iff (E : EquationCompiler c) (d : CrossTarget.Spine t ss)
    (P : Development.InstallPolicy) (C : Development.Contract (World.start d.policy d.types).frag)
    (rows : List (Σ k, Clause d k)) (N : B.Mod (c.sig d.world.frag))
    (laws : ∀ r ∈ rows, r.2.laws (c.mod _ N)) :
    let e := d.development.files.extension
    let M := c.mod d.world.frag N
    M ∈ (Development.linked d.development P C).contract.admitted ↔
      permitted P e C (M.reduct (includeImports e)) ∧
      (∀ r ∈ rows, r.2.holds M) ∧
      (∀ entry ∈ E.equations e, entry.1 ∉ rows.map Sigma.fst → (B.I.obj (c.sig d.world.frag)).Sat N entry.2) :=
  Proofs.admission E d P C rows N laws

/-- With a source clause at every definition key, *no compiled
definition equation* remains to be assumed. -/
theorem complete_iff (E : EquationCompiler c) (d : CrossTarget.Spine t ss)
    (P : Development.InstallPolicy) (C : Development.Contract (World.start d.policy d.types).frag)
    (rows : List (Σ k, Clause d k))
    (cover : (E.equations d.development.files.extension).map Prod.fst ⊆ rows.map Sigma.fst)
    (N : B.Mod (c.sig d.world.frag)) (laws : ∀ r ∈ rows, r.2.laws (c.mod _ N)) :
    let e := d.development.files.extension
    let M := c.mod d.world.frag N
    M ∈ (Development.linked d.development P C).contract.admitted ↔
      permitted P e C (M.reduct (includeImports e)) ∧ ∀ r ∈ rows, r.2.holds M :=
  (admitted_iff E d P C rows N laws).trans ⟨fun h => ⟨h.1, h.2.1⟩,
    fun h => ⟨h.1, h.2, fun _ hr missing => (missing (cover (List.mem_map_of_mem hr))).elim⟩⟩

/-- Fix all primitive inputs, including the fresh tables of the
installers. Check the policies and local form laws there. Every
selected source clause then holds in the unique admitted expansion. -/
theorem unique_expansion_iff (d : CrossTarget.Spine t ss)
    (P : Development.InstallPolicy) (C : Development.Contract (World.start d.policy d.types).frag)
    (rows : List (Σ k, Clause d k)) (I : Interpretation (Imports d.development.files.extension)) :
    let e := d.development.files.extension
    (∃! N : (Development.linked d.development P C).Model,
      N.val.reduct (includeImports e) = I ∧ ∀ r ∈ rows, r.2.laws N.val ∧ r.2.holds N.val) ↔
      permitted P e C I ∧ ∀ r ∈ rows, r.2.laws (restore e I) :=
  Proofs.unique_expansion_iff d P C rows I

/-- Fix one admitted input. A joint, locally lawful expansion exists
exactly when one coherent target model above it passes the input checks
and satisfies all the covering source equations with their local laws. -/
theorem source_expansion_iff (E : EquationCompiler c) (d : CrossTarget.Spine t ss) (cover : c.ModelExpansive)
    (P : Development.InstallPolicy) (C : Development.Contract (World.start d.policy d.types).frag)
    (rows : List (Σ k, Clause d k))
    (keys : (E.equations d.development.files.extension).map Prod.fst ⊆ rows.map Sigma.fst)
    (M : (Development.Signature.mk _ C).Model) :
    let e := d.development.files.extension
    M.val ∈ Development.canExtend P e {N | ∀ r ∈ rows, r.2.laws N} ↔
      ∃ X : B.Mod (c.sig d.world.frag),
        let N : Interpretation d.world.frag := c.mod _ X
        N.reduct e.hom = M.val ∧ permitted P e C (N.reduct (includeImports e)) ∧
          ∀ r ∈ rows, r.2.laws N ∧ r.2.holds N :=
  Proofs.source_expansion E d cover P C rows keys M

end Silmaril.Logic.Lem.Standard.Denotation
