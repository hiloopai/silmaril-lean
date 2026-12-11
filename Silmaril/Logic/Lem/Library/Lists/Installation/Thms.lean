module

public import Silmaril.Logic.Lem.Library.Lists.Installation.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Installation.Value

/-! # Exact primitive-input condition for the imported list constructor -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Installation
open Core Elaboration Recursion.Spine Development CrossTarget.Scheduled
open Standard.Denotation.Whole (input_iff site_admitted)
variable {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}

/-- This wrapper adds no primitive table and every incoming model expands uniquely. -/
theorem Binding.bijective (h : Binding f s d pub) (I : InstallPolicy) (C : Development.Contract w.frag) :
    Function.Bijective (inclusion I f C).reduct :=
  no_install_bijective I f C (by cases h.2; rfl)

theorem valid (x : Reconstruction.Whole.Installation contract f s d pub) : law x :=
  fun I => (input_iff x).mpr (Proofs.agrees x.authorized I)

@[expose] def reader {r : Option Rules} {D : TypeModel} : Reconstruction.Whole.InstallReaderAt law r D :=
  fun {_ s d pub} _ _ i =>
    (check? i.extension s pub d).map fun ⟨h⟩ => ⟨h.installation, valid h.installation⟩

/-- The full list basis need not be standard. The equivalence detects
an incorrect cons interpretation at any pointed type. -/
theorem Agrees.constructor_iff {N : Interpretation v.frag} (ok : Agrees f N) :
    (∃ c, v.lookup Cons.key = some ⟨Cons.scheme, c⟩ ∧ @Ordered.Constructor _ N.types c N.terms) ↔
      @Ordered.Constructor _ N.types (w.lists _ .cons) (N.reduct f.hom).terms :=
  Proofs.constructor_iff f N ok

variable {t : Surface.Target} {reg : Registry} {fs : List Surface.File}
  (b : Build t reg w fs) {z : CrossTarget.Scheduled.Site b.world}

theorem linked (mem : z ∈ sites b.files) (a : Binding z.install.extension z.scope z.decl z.pub)
    (I : InstallPolicy) (C : Development.Contract w.frag) {N : Interpretation b.world.frag}
    (ok : N ∈ (follow I b.files.extension C).admitted) : Agrees z.through N := by
  obtain ⟨c, hit, eq⟩ := site_admitted z mem a.installation (valid a.installation I) C ⟨N, ok⟩
  exact ⟨z.suffix.hom _ c, z.suffix.lookup hit, eq⟩

/-- In the designated runtime the initial list basis is the standard
one, and every lexical extension preserves it. -/
theorem designated (mem : z ∈ sites b.files) (a : Binding z.install.extension z.scope z.decl z.pub)
    (on : w.rules.isSome) :
    ∃ c, b.world.lookup Cons.key = some ⟨Cons.scheme, c⟩ ∧
      @Ordered.Constructor _ b.world.types c b.world.runtime := by
  have agree := linked b mem a pinned (fixed w) ((runtime_admitted _ _).mpr ⟨rfl, fun _ h => h.elim⟩)
  exact agree.constructor_iff.mpr (Proofs.incoming b z on)

universe u v

open Development.Target Standard.VerifiedTargets in
/-- Any target model solving the compiled definitions exposes exactly
the constructor supplied in the original site's lexical reduct. -/
theorem target_iff {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}
    {g : Silmaril.Inst.Comorphism Core.institution B} (E : EquationCompiler g)
    (mem : z ∈ sites b.files) (a : Binding z.install.extension z.scope z.decl z.pub)
    (X : B.Mod (g.sig b.world.frag)) (eqs : E.Solves b.files.extension X) :
    let N : Interpretation b.world.frag := g.mod _ X
    (∃ c, b.world.lookup Cons.key = some ⟨Cons.scheme, c⟩ ∧ @Ordered.Constructor _ N.types c N.terms) ↔
      @Ordered.Constructor _ N.types (z.before.lists _ .cons) (N.reduct z.through.hom).terms := by
  have h := (restore_free b.files.extension ((g.mod _ X).reduct (includeImports b.files.extension))).1
  rw [(E.solves_iff _ X).mp eqs] at h
  exact (linked b mem a _ _ h).constructor_iff

end Silmaril.Logic.Lem.Library.Lists.Installation
