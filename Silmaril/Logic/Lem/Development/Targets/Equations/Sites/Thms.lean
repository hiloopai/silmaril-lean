module

public import Silmaril.Logic.Lem.Development.Targets.Equations.Sites.Defs
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Recursive
import Silmaril.Proofs.Logic.Lem.Development.Targets.Equations.Sites.Admission

/-! # Source obligations of checked installations in one coherent target model -/

public section
namespace Silmaril.Logic.Lem.Development.Target
open Core
open Elaboration (World Primitives Extension Key)
open Standard.Denotation (Cut HasData RHS arguments atScheme)
open Standard.VerifiedTargets (includeImports)
open CrossTarget.Scheduled (Origin Original)
open Silmaril.Inst (Comorphism)

universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
  (E : EquationCompiler c) (cover : c.ModelExpansive)
  {w u z : World} (P : InstallPolicy) (C : Contract w.frag)
  {e : Extension w z} {pre : Extension w u} {p : Primitives u} {enabled : u.rules.isSome}
  {post : Extension (u.install p) z} (cut : Cut e pre ((Extension.install u p enabled).comp post))

include cover in
/-- Validate a declaration referring to existing symbols, even when it
adds no primitives. Test exactly the preceding models that survive the suffix. -/
theorem EquationCompiler.site_iff {rest : Extension u z} (h : Cut e pre rest)
    (R : Interpretation u.frag → Prop) :
    (∀ X : B.Mod (c.sig z.frag), E.Solves e X →
      permitted P e C ((c.mod _ X).reduct (includeImports e)) → R ((c.mod _ X).reduct rest.hom)) ↔
      ∀ M ∈ (reachable P rest (follow P pre C)).admitted, R M :=
  Proofs.site_iff E cover P C h R

include cover cut in
/-- A supply condition holds throughout the target room exactly when
it holds at each prefix model and fresh table that can finish the link. -/
theorem EquationCompiler.primitive_iff (R : PrimitiveRelation u.frag p.frag) :
    (∀ X : B.Mod (c.sig z.frag), E.Solves e X →
      permitted P e C ((c.mod _ X).reduct (includeImports e)) →
      R ((c.mod _ X).reduct (Hom.left.comp post.hom)) ((c.mod _ X).reduct (Hom.right.comp post.hom)).terms) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P p).admitted →
      join M a ∈ canExtend P post Set.univ → R M a :=
  Proofs.primitive_iff E cover P C cut R

include cover cut in
/-- The same local test for an open equation compiled directly into
the final signature. Only the primitive batch and its predecessors occur in the operands. -/
theorem EquationCompiler.primitive_equation_iff {n l} {Γ : Ctx n l} {A} (x y : Term (u.install p).frag Γ A) :
    (∀ X : B.Mod (c.sig z.frag), E.Solves e X →
      permitted P e C ((c.mod _ X).reduct (includeImports e)) →
      (B.I.obj (c.sig z.frag)).Sat X (E.emit (x.map post.hom) (y.map post.hom))) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P p).admitted →
      join M a ∈ canExtend P post Set.univ →
      letI := M.types
      ∀ δ ρ, x.eval (join M a).terms δ ρ = y.eval (join M a).terms δ ρ :=
  Proofs.primitive_equation_iff E cover P C cut x y

/-- The auxiliary slots of a recursive group can use the actual data and list imports. -/
theorem Compilation.basis_iff (M : Interpretation w.frag) :
    letI := M.types
    (M.reduct (Compilation.basis w)).terms = Recursion.builtinModel ↔
      HasData w M ∧ M.terms.reduct w.lists = Lists.model :=
  Proofs.basis_iff M

/-- All typed clause equations hold in this model exactly when its group reduct
solves the recursive equations. This test alone says nothing about termination. -/
theorem EquationCompiler.clauses_iff {n k} {S : Recursion.Signature n k} {F G}
    (g : Recursion.Group F S) (f : Hom (F.sum S.fragment) G) (lib : Hom Recursion.builtins G)
    (X : B.Mod (c.sig G)) (std : ((c.mod G X).reduct lib).terms = @Recursion.builtinModel (c.mod G X).types) :
    (∀ row ∈ Compilation.clausesInto E.emit g f lib, (B.I.obj (c.sig G)).Sat X row.2) ↔
      g.Valid ((c.mod G X).reduct f).terms :=
  Proofs.clauses_iff E g f lib X std

include cover in
/-- For a checked group installed at this cut, validity of the compiled clauses
is equivalent to recomputing the fresh table on each surviving input. -/
theorem EquationCompiler.recursive_iff {ns bs ps} (q : Recursion.Source.Accepted u ns bs ps)
    {post : Extension q.world z} (cut : Cut e pre ((Extension.install u q.primitives enabled).comp post))
    (basis : ∀ M ∈ C.admitted, HasData w M ∧ (M.reduct w.lists).terms = @Lists.model M.types) :
    (∀ X : B.Mod (c.sig z.frag), E.Solves e X →
      permitted P e C ((c.mod _ X).reduct (includeImports e)) →
      ∀ row ∈ Compilation.clausesInto E.emit q.group post.hom ((Compilation.basis w).comp e.hom),
        (B.I.obj (c.sig z.frag)).Sat X row.2) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P q.primitives).admitted →
      join M a ∈ canExtend P post Set.univ →
      (letI := M.types; a = q.header.sig.model (q.eval M.terms)) :=
  Proofs.recursive_iff E cover P C q cut basis

/-- At the designated imports of an adapted build, the accepted group and
its actual continuation supply the required interpretation of the clauses. -/
theorem EquationCompiler.runtime_clauses {t reg fs ns bs ps} (b : Elaboration.Build t reg w fs)
    (hw : w.rules.isSome) (q : Recursion.Source.Accepted u ns bs ps) (post : Extension q.world b.world)
    (X : B.Mod (c.sig b.world.frag)) (hs : E.Solves b.files.extension X)
    (hi : (c.mod _ X).reduct (includeImports b.files.extension) =
      (runtime b.world).reduct (includeImports b.files.extension)) :
    ∀ row ∈ Compilation.clausesInto E.emit q.group post.hom ((Compilation.basis w).comp b.files.extension.hom),
      (B.I.obj (c.sig b.world.frag)).Sat X row.2 :=
  Proofs.runtime_clauses E b hw q post X hs hi

variable {t : Surface.Target} {ss : Elaboration.Sources} {d : CrossTarget.Spine t ss}
  {k : Key} {a : Origin d k}

include cover in
/-- An admitted starting model with standard data can finish the build iff
one target model realizes it and all checked qualified jobs simultaneously. -/
theorem EquationCompiler.qualified_expansion_iff (d : CrossTarget.Spine t ss)
    (C : Contract (World.start d.policy d.types).frag) (M : (Signature.mk _ C).Model)
    (data : HasData (World.start d.policy d.types) M.val) :
    let e := d.development.files.extension
    M.val ∈ canExtend P e Set.univ ↔
      ∃ X : B.Mod (c.sig d.world.frag), E.Solves e X ∧
        permitted P e C ((c.mod _ X).reduct (includeImports e)) ∧
        (c.mod _ X).reduct e.hom = M.val ∧
        ∀ k (a : Origin d k) (o : Original a), ∃ r : RHS o.source o.body.mixed, r.Agrees (c.mod _ X) :=
  Proofs.qualified_expansion_iff E cover P d C M data

include cover in
/-- One coherent model of a linked development validates all ordinary equations,
reads each claim at its original site, and realizes the verified qualified jobs
and the clauses of every accepted group with a continuation to this link. -/
theorem EquationCompiler.linked_runtime (d : CrossTarget.Spine t ss) :
    let b := d.development
    let e := b.files.extension
    let w := World.start d.policy d.types
    ∃ X : B.Mod (c.sig d.world.frag),
      E.Solves e X ∧
      (c.mod _ X).reduct (includeImports e) = (runtime d.world).reduct (includeImports e) ∧
      (∀ q ∈ b.obligations, (B.I.obj _).Sat X (c.sen _ q.sentence) ↔ q.body.sentence.holds (runtime q.origin)) ∧
      (∀ k (a : Origin d k) (o : Original a), ∃ r : RHS o.source o.body.mixed, r.Agrees (c.mod _ X)) ∧
      ∀ u ns bs {ps} (q : Recursion.Source.Accepted u ns bs ps) (post : Extension q.world d.world),
        ∀ row ∈ Compilation.clausesInto E.emit q.group post.hom ((Compilation.basis w).comp e.hom),
          (B.I.obj _).Sat X row.2 :=
  Proofs.linked_runtime E cover d

/-- Fix one reading of the lexical declaration before choosing a compiler, model,
type substitution, dictionary expressions or candidate result. Target equality
is equivalent to that result denoting the source at every assignment and valuation. -/
theorem qualified_equation_iff (o : Original a) :
    ∃ r : RHS o.source o.body.mixed,
    ∀ {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
      (E : EquationCompiler c) (P : InstallPolicy) C (X : B.Mod (c.sig d.world.frag)),
      let M := c.mod d.world.frag X
      let e := d.development.files.extension
      E.Solves e X → permitted P e C (M.reduct (includeImports e)) → HasData _ (M.reduct e.hom) →
      ∀ {n l} {Γ : Ctx n l} (σ : Fin a.q.plain.arity → Ty n)
        (ds : ∀ i, Term d.world.frag Γ (a.q.domains σ i)) (v : Term d.world.frag Γ (a.q.plain.body.subst σ)),
        letI := M.types
        (B.I.obj (c.sig d.world.frag)).Sat X (E.emit (a.q.apply a.final σ ds) v) ↔
          ∀ δ ρ, r.denotes (M.terms.reduct a.site.through.hom) (fun i => (σ i).denote δ)
            (arguments a.q σ δ (fun i => (ds i).eval M.terms δ ρ))
            (atScheme a.q.plain.body σ δ (v.eval M.terms δ ρ)) :=
  Proofs.qualified_equation_iff o

end Silmaril.Logic.Lem.Development.Target
