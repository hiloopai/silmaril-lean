module

public import Silmaril.Logic.Lem.Development.Targets.Equations.Defs
import Silmaril.Proofs.Logic.Lem.Development.Targets.Equations.Admission
import Silmaril.Proofs.Logic.Lem.Development.Targets.Equations.Jobs

/-! # Admission and consequence from target equations and primitive inputs -/

public section
namespace Silmaril.Logic.Lem.Development.Target
open Core Standard.VerifiedTargets
open Elaboration (Build Extension Key World)
open Silmaril.Inst (Comorphism)

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Comorphism Core.institution B}
  (E : EquationCompiler c) {w z : World}

theorem goals_jobs {t reg fs} (b : Build t reg w fs) :
    (goals c b).map Prod.fst = b.files.jobs.filter Elaboration.Job.isClaim := by
  rw [goals, List.map_map]
  exact b.obligations_eq

/-- Truth at the declaration's frozen scope, also for open schemas. -/
theorem goal_iff (q : Elaboration.Obligation z) (N : B.Mod (c.sig z.frag)) :
    (B.I.obj (c.sig z.frag)).Sat N (c.sen _ q.sentence) ↔
      q.body.sentence.holds ((c.mod _ N).reduct q.extension.hom) :=
  ((c.ρ.app _).sat N _).trans (q.body.sentence.holds_map _ _)

/-- All other obligations are checked on the unique reconstruction of the input. -/
theorem permitted_iff (P : InstallPolicy) (e : Extension w z) (C : Contract w.frag)
    (I : Interpretation (Imports e)) :
    permitted P e C I ↔ restore e I ∈ (follow P e C).admitted :=
  Proofs.permitted_iff P e C I

namespace EquationCompiler
variable (P : InstallPolicy) (e : Extension w z) (C : Contract w.frag) (N : B.Mod (c.sig z.frag))

/-- Each ordinary definition job has its original checked body, exported
symbol and defining equation in the output. Installers can emit more rows. -/
theorem definition_mem {t reg fs} (a : Build t reg w fs) {k ns spec rhs}
    (h : Elaboration.Job.definition k ns spec rhs ∈ a.files.jobs) :
    ∃ (u : World) (sig : Elaboration.Signature)
      (b : Elaboration.Checked u ns sig.params [] Fin.elim0 rhs.val sig.result)
      (tail : Extension (u.extend k sig.scheme b.term (Elaboration.Shape.exportKey u ns spec rhs sig)) a.world),
      u.lookup k = none ∧ Elaboration.Admitted u ns rhs.val spec sig b.term ∧
      a.world.lookup k = some ⟨sig.scheme, tail.hom _ (.inr .fresh)⟩ ∧
      (k, E.emit ((Indreln.Binders.global (F := u.frag.sum (Elaboration.single sig.scheme))
        (Sum.inr Elaboration.Single.fresh)).map tail.hom)
        ((b.term.map Hom.left).map tail.hom)) ∈ E.equations a.files.extension :=
  Proofs.definition_mem E a.files h

/-- All ordinary equations, including every phantom type assignment,
determine the entire source reduct from its primitive inputs. -/
theorem solves_iff :
    E.Solves e N ↔ restore e ((c.mod z.frag N).reduct (includeImports e)) = c.mod z.frag N :=
  Proofs.solves_iff E e N

/-- Check an additional open equation on the primitive inputs. Quantify
over every pointed type assignment and every local, including dictionaries. -/
theorem residual_equation_iff (hs : E.Solves e N) {n d} {Γ : Ctx n d} {a}
    (x y : Term z.frag Γ a) :
    let I := (c.mod z.frag N).reduct (includeImports e)
    letI := I.types
    (B.I.obj (c.sig z.frag)).Sat N (E.emit x y) ↔
      ∀ δ ρ, (residual e x).eval I.terms δ ρ = (residual e y).eval I.terms δ ρ :=
  Proofs.residual_equation_iff E e N hs x y

/-- Compiling a prefix directly into a larger signature or testing
its standalone equations on the target reduct gives the same result. -/
theorem reduct_iff {G} (f : Hom z.frag G) (X : B.Mod (c.sig G)) :
    E.Solves e ((B.I.map (c.Φ.map f)).mod.obj X) ↔
      ∀ row ∈ E.equationsInto e f, (B.I.obj (c.sig G)).Sat X row.2 :=
  Proofs.reduct_iff E e f X

/-- Verify separately compiled batches against one target model through
the actual continuation morphism. -/
theorem solves_append {t reg fs gs} (a : Build t reg w fs) (b : Build t a.exports a.world gs)
    (X : B.Mod (c.sig b.world.frag)) :
    E.Solves (a.append b).files.extension X ↔
      E.Solves a.files.extension ((B.I.map (c.Φ.map b.files.extension.hom)).mod.obj X) ∧
        E.Solves b.files.extension X :=
  Proofs.solves_append E a b X

/-- Exact membership in the development target room, starting from
an ambient target model. A policy can depend on earlier definitions. -/
theorem admitted_iff :
    c.mod z.frag N ∈ (follow P e C).admitted ↔
      E.Solves e N ∧ permitted P e C ((c.mod z.frag N).reduct (includeImports e)) :=
  Proofs.admitted_iff E P e C N

/-- With no installations, test only the initial imports. -/
theorem no_install_iff (ok : installs e = false) :
    c.mod z.frag N ∈ (follow P e C).admitted ↔
      E.Solves e N ∧ (c.mod z.frag N).reduct e.hom ∈ C.admitted :=
  (Proofs.follow_iff E P e C N).trans
    ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, Proofs.no_install P e ok _, h.1⟩⟩

/-- Compare with any admitted interpretation using only the primitive
table (including its carriers) and the generated equations. -/
theorem pins_iff (M : Interpretation z.frag) (hm : M ∈ (follow P e C).admitted) :
    c.mod z.frag N = M ↔
      E.Solves e N ∧ (c.mod z.frag N).reduct (includeImports e) = M.reduct (includeImports e) :=
  Proofs.pins_iff E P e C N M hm

include E in
/-- Existence of a joint admissible expansion of a given input table. -/
theorem expands_iff (cover : c.ModelExpansive) (I : Interpretation (Imports e)) :
    (∃ N : Model c ⟨z, follow P e C⟩, (read c N).val.reduct (includeImports e) = I) ↔
      permitted P e C I :=
  Proofs.expands_iff E P e C cover I

/-- Exact input test for the hypothesis of `Target.borrow`. Extra target
facts must hold together, even when their symbols overlap. -/
theorem cover_inputs_iff (ps : Set (Sentence z.frag)) (A : Set (B.Sen (c.sig z.frag))) :
    (∀ M : (Signature.mk z (follow P e C)).Model, (∀ p ∈ ps, p.holds M.val) →
      ∃ X ∈ (B.I.obj (c.sig z.frag)).modelsOf A, c.mod _ X = M.val) ↔
    ∀ I : Interpretation (Imports e), permitted P e C I → (∀ p ∈ ps, (reduce e p).holds I) →
      ∃ X ∈ (B.I.obj (c.sig z.frag)).modelsOf A,
        E.Solves e X ∧ (c.mod _ X).reduct (includeImports e) = I :=
  Proofs.cover_inputs_iff E P e C ps A

/-- The same target model must solve the history and satisfy every
translated premise. The sentences may have unrelated contexts. -/
theorem entails_iff (cover : c.ModelExpansive) {t reg fs} (b : Build t reg w fs)
    (ps : Set (Sentence b.world.frag)) (q : Sentence b.world.frag) :
    (Development.plain.room (linked b P C)).Entails ps q ↔
      ∀ N : B.Mod (c.sig b.world.frag),
        E.Solves b.files.extension N →
        permitted P b.files.extension C ((c.mod _ N).reduct (includeImports b.files.extension)) →
        (∀ p ∈ ps, (B.I.obj (c.sig b.world.frag)).Sat N (c.sen _ p)) →
        (B.I.obj (c.sig b.world.frag)).Sat N (c.sen _ q) :=
  Proofs.entails_iff E P C cover b ps q

section Runtime
variable {t reg fs} (b : Build t reg w fs)

/-- Agreement with the designated runtime reduces to its primitive inputs and the equations.
No agreement of ordinary definitions is needed as a hypothesis. -/
theorem runtime_iff (X : B.Mod (c.sig b.world.frag)) :
    c.mod b.world.frag X = runtime b.world ↔
      E.Solves b.files.extension X ∧
        (c.mod _ X).reduct (includeImports b.files.extension) =
          (runtime b.world).reduct (includeImports b.files.extension) :=
  Proofs.runtime_iff E b X

/-- Existence does not require any source assertion to be true. -/
theorem runtime_exists (cover : c.ModelExpansive) :
    ∃ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X ∧
      (c.mod _ X).reduct (includeImports b.files.extension) =
        (runtime b.world).reduct (includeImports b.files.extension) :=
  (cover _ (runtime b.world)).elim fun X hx => ⟨X, (E.runtime_iff b X).mp hx⟩

/-- Test all claims in any target model that realizes the inputs and equations. -/
theorem runtime_goals_at (X : B.Mod (c.sig b.world.frag)) (hs : E.Solves b.files.extension X)
    (hi : (c.mod _ X).reduct (includeImports b.files.extension) =
      (runtime b.world).reduct (includeImports b.files.extension)) :
    (∀ row ∈ goals c b, (B.I.obj (c.sig b.world.frag)).Sat X row.2) ↔
      ∀ q ∈ b.obligations, q.body.sentence.holds (runtime q.origin) :=
  Proofs.runtime_goals_at E b X hs hi

/-- All selected obligations hold at their declaration sites exactly when
one coherent realization of the primitive table and equations satisfies
the entire goal list. This includes universally quantified schemas. -/
theorem runtime_goals_iff (cover : c.ModelExpansive) :
    (∀ q ∈ b.obligations, q.body.sentence.holds (runtime q.origin)) ↔
      ∃ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X ∧
        (c.mod _ X).reduct (includeImports b.files.extension) =
          (runtime b.world).reduct (includeImports b.files.extension) ∧
        ∀ row ∈ goals c b, (B.I.obj (c.sig b.world.frag)).Sat X row.2 :=
  Proofs.runtime_goals_iff E b cover

end Runtime
end EquationCompiler
end Silmaril.Logic.Lem.Development.Target
