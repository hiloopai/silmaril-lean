module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Policies

namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
open Core Elaboration Development Development.Target VerifiedTargets
open Reconstruction.Whole (Profile Alignment)

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
    (E : EquationCompiler c) {φ : Reconstruction.Whole.Profile} {A : Alignment φ} {R : Meaning φ.install}
    {t reg w fs} {b : Build t reg w fs} {P : InstallPolicy}

public theorem joint (h : Justified A R b P) (cover : c.ModelExpansive) (C : Development.Contract w.frag)
    (bij : Function.Bijective (inclusion P b.files.extension C).reduct)
    (M : (Development.Signature.mk w C).Model) :
    let e := b.files.extension
    ∃! I : Interpretation (Imports e), permitted P e C I ∧ (restore e I).reduct e.hom = M.val ∧
      ∃ X : B.Mod (c.sig b.world.frag),
        let N : Interpretation b.world.frag := c.mod _ X
        E.Solves e X ∧ N.reduct (includeImports e) = I ∧
        ∀ a ∈ CrossTarget.Scheduled.sites b.files,
          ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub,
            A.install x ∧ R x (N.reduct a.suffix.hom) := by
  let e := b.files.extension
  obtain ⟨I, ⟨ok, old⟩, unique⟩ := assignment P e C bij M
  obtain ⟨X, eq⟩ := cover _ (restore e I)
  change c.mod _ X = restore e I at eq
  have ha := (permitted_iff P e C I).mp ok
  have adm : c.mod _ X ∈ (follow P e C).admitted := eq.symm ▸ ha
  have solved := ((E.admitted_iff P e C X).mp adm).1
  refine ⟨I, ⟨ok, old, X, solved, ?_, ?_⟩, fun J h => unique J ⟨h.1, h.2.1⟩⟩
  · rw [eq, (restore_free e I).2]
  · intro a job
    obtain ⟨x, hx, law⟩ := h a job
    exact ⟨x, hx, law C ⟨_, adm⟩⟩

public theorem target {ss} (d : CrossTarget.Spine t ss) (h : Justified A R d.development P)
    (C : Development.Contract (World.start d.policy d.types).frag) (X : B.Mod (c.sig d.world.frag))
    (history : E.Solves d.development.files.extension X)
    (inputs : permitted P d.development.files.extension C
      ((c.mod _ X).reduct (includeImports d.development.files.extension))) :
    let N : Interpretation d.world.frag := c.mod _ X
    (∀ a ∈ CrossTarget.Scheduled.sites d.development.files,
      ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub,
        A.install x ∧ R x (N.reduct a.suffix.hom)) ∧
    ∀ k (r : Clause d k), r.laws N → r.holds N := by
  let Y : (linked d.development P C).Model := ⟨_, (E.admitted_iff P _ C X).mpr ⟨history, inputs⟩⟩
  refine ⟨?_, fun _ r laws => r.admitted P C Y laws⟩
  intro a job
  obtain ⟨x, hx, law⟩ := h a job
  exact ⟨x, hx, law C Y⟩

end Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
