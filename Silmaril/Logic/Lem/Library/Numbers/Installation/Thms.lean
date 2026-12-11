module

public import Silmaril.Logic.Lem.Library.Numbers.Installation.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Installation.Value

/-! # Which inputs determine an installed number or string operation? -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Installation
open Core Elaboration Development CrossTarget.Scheduled

variable {D : TypeModel} {w v : World} {C : Catalogue D}
  {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

/-- The original saved body and its designated interpretation. No
disjointness hypothesis on the other components of the policy. -/
theorem Binding.saved (a : Binding C f s d p) :
    w.lookup a.op.key = none ∧
    Stored v a.op.key (s := a.op.scheme) ((a.op.body a.member).map (a.imports.hom.comp f.hom)) ∧
    a.op.Realized v.frame := Proofs.saved a

open Standard.VerifiedTargets in
/-- An input law for Whole. It holds even for tables excluded by a
particular policy, and for every witness to the installation contract. -/
theorem restored (a : Binding C f s d p) (I : Interpretation (Imports f)) :
    a.Agrees (restore f I) :=
  Proofs.agrees a _ _ (restore_free f I).1

open Standard.VerifiedTargets in
/-- Authorization ensures a binding exists. All witnesses give the same
equation on every restored input. -/
@[expose] def law (C : Catalogue D) : Reconstruction.Whole.Contract.Law (contract C) :=
  fun {_ _ f s d p} _ => ∀ a : Binding C f s d p, ∀ I : Interpretation (Imports f), a.Agrees (restore f I)

/-- Compose using `ReaderAt.union`. The expression reader is unchanged. -/
@[expose] def reader {t r} (plan : Standard.Prepared t) (i : Component plan.rules r plan.types) :
    Reconstruction.Whole.InstallReaderAt (law (table plan)) (some r) plan.types :=
  fun hr hd x => (atInstallation? plan i hr hd x).map fun a => ⟨a.installation, restored⟩

variable {t : Surface.Target} {reg : Registry} {fs : List Surface.File}
  (b : Build t reg w fs) {z : Site b.world}

/-- All assignments, at an arbitrary occurrence and through the actual
suffix. In particular the catalogue equation holds iff the individual
incoming slot has that meaning. No other primitive is pinned. -/
theorem linked (occurs : z ∈ sites b.files) (a : Binding C z.install.extension z.scope z.decl z.pub)
    (P : InstallPolicy) (R : Contract w.frag) {N : Interpretation b.world.frag}
    (h : N ∈ (follow P b.files.extension R).admitted) :
    ∃ c, b.world.lookup a.op.key = some ⟨a.op.scheme, c⟩ ∧
      N.terms _ c = (N.reduct z.through.hom).terms _ a.slot :=
  Proofs.linked b occurs a P R h

/-- Coverage in the reverse direction, including exact operation identity. -/
theorem Complete.every {xs : List (Site v)} (all : Complete C xs) (e : Op D) (m : e ∈ C.operations) :
    ∃ z ∈ xs, ∃ a : Binding C z.install.extension z.scope z.decl z.pub, a.op = e :=
  Proofs.every all e m

/-- Every selected occurrence in the script has its own Whole contract. -/
theorem Complete.covered (all : Complete C (sites b.files)) (occurs : z ∈ sites b.files)
    (selected : (candidate C z.scope z.decl.val).isSome) :
    Reconstruction.Whole.Covered (contract C) z.install.extension z.scope z.decl z.pub :=
  (Reconstruction.Whole.covered_iff _).mpr ((all.checks z occurs selected).map Binding.installation)

/-- The law and authorization hold together for the same installation. -/
theorem Complete.matches (all : Complete C (sites b.files)) (occurs : z ∈ sites b.files)
    (selected : (candidate C z.scope z.decl.val).isSome) :
    ∃ x : Reconstruction.Whole.Installation (contract C) z.install.extension z.scope z.decl z.pub, law C x :=
  (all.checks z occurs selected).elim fun a => ⟨a.installation, restored⟩

theorem Complete.realized (all : Complete C (sites b.files)) (e : Op D) (m : e ∈ C.operations) :
    e.Realized b.world.frame := by
  obtain ⟨z, _, a, rfl⟩ := all.every e m
  exact a.saved.2.2.map z.suffix

universe u v

open Development.Target in
/-- Only the compiled defining equations are needed. The canonical export
has the reference value exactly when this incoming primitive does. -/
theorem target_iff {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}
    {g : Silmaril.Inst.Comorphism Core.institution B} (E : EquationCompiler g)
    (occurs : z ∈ sites b.files) (a : Binding C z.install.extension z.scope z.decl z.pub)
    (X : B.Mod (g.sig b.world.frag)) (eqs : E.Solves b.files.extension X) :
    let N : Interpretation b.world.frag := g.mod _ X
    (∃ c, b.world.lookup a.op.key = some ⟨a.op.scheme, c⟩ ∧ HEq (N.terms _ c) a.op.run) ↔
      HEq ((N.reduct z.through.hom).terms _ a.slot) a.op.run :=
  Proofs.target_iff b E occurs a X eqs

end Silmaril.Logic.Lem.Library.Numbers.Installation
