module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Combined
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Separate.Whole.Reader

/-! # Read original relation jobs under a separate, mapped and direct policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage
open Core Development Reconstruction
open Elaboration (Rules World Extension CheckedInstallation)
open Standard.Denotation.Whole (inputLaw)

variable {f : Family} {T : TypeModel} {C : f.Codec T} {level : String → Nat}
  {r : Rules} {t : Surface.Target} {w v : World} {e : Extension w v} {s d p}

theorem Owns.separate : Owns C level (policy t C) :=
  fun _ _ _ _ _ _ _ _ h => .inl (h.resolve_right fun ⟨_, nope⟩ => nope)

theorem Owns.mapped : Owns C level (Mapped.policy t level) :=
  fun _ _ _ _ _ _ _ _ h => .inr (.inl (h.resolve_right fun ⟨_, nope⟩ => nope))

theorem Owns.direct (own : Adapter.OwnsRelations r) : Owns C level r :=
  fun _ _ _ _ _ _ _ _ h => .inr (.inr (own _ _ _ _ _ _ _ _ h))

theorem Owns.union {a b : Rules} (l : Owns C level a) (h : Owns C level b) (eq : a.target = b.target) :
    Owns C level (a.union b eq) := Proofs.owns_union l h eq

theorem input {x : Whole.Installation _ e s d p} (h : (alternatives t C level).install x) :
    inputLaw pinned (selectedMeaning t C level) x := Proofs.input h

theorem ready {span ts rs cs} (own : Owns C level r) (hr : w.rules = some r)
    (i : CheckedInstallation w s ⟨span, .relations ts rs cs⟩ p) (batch : installs i.extension) :
    ∃ x : Whole.Installation _ i.extension s ⟨span, .relations ts rs cs⟩ p,
      (alternatives r.target C level).install x := Proofs.ready own hr i batch

/-- Read the justification of the issued job. Decline other declarations
and extensions without a primitive batch. No annotations or relinking. -/
def reader (own : Owns C level r) : Whole.Reader (alternatives r.target C level) (some r) where
  expression := (Whole.Reader.ordinary (some r)).expression
  install {_ _ d _} hr job :=
    match d, job with
    | ⟨_, .relations ..⟩, i => if h : installs i.extension then some ⟨ready own hr i h⟩ else none
    | _, _ => none

theorem reader_accepts {span ts rs cs} (own : Owns C level r) (on : w.rules = some r)
    (i : CheckedInstallation w s ⟨span, .relations ts rs cs⟩ p) :
    ((reader own).install on i).isSome = installs i.extension := by
  simp only [reader]
  split <;> simp_all

/-- For `Separate.extend C ... (Mapped.extend level ... base)`. The
base may include nominal recursion and other non-relation components. -/
def combined (own : Adapter.OwnsRelations r) (level : String → Nat) (C : f.Codec T) :
    Whole.Reader (alternatives r.target C level)
      (some ((policy r.target C).union ((Mapped.policy r.target level).union r rfl) rfl)) :=
  reader (Owns.separate.union (Owns.mapped.union (.direct own) rfl) rfl)

/-- The chosen trees and canonical meanings in every admitted final
model. Only membership of this actual site and its own match are needed. -/
theorem site_admitted {D fs} {b : Elaboration.DevelopmentWith r D fs}
    (a : CrossTarget.Scheduled.Site b.world) (mem : a ∈ CrossTarget.Scheduled.sites b.files)
    (x : Whole.Installation _ a.install.extension a.scope a.decl a.pub)
    (ok : (alternatives r.target C level).install x) :
    ∀ B (N : (Development.linked b pinned B).Model),
      selectedMeaning r.target C level x (N.val.reduct a.suffix.hom) :=
  Standard.Denotation.Whole.site_admitted a mem x (input ok)

private theorem at_job {ts rs cs} (own : Owns C level r) (hr : w.rules = some r)
    (i : CheckedInstallation w s d p) (src : d.val = .relations ts rs cs) (batch : installs i.extension) :
    ∃ x : Whole.Installation _ i.extension s d p, (alternatives r.target C level).install x := by
  cases d
  cases src
  exact ready own hr i batch

/-- No matching or coverage assumptions on the rest of the development. -/
theorem scheduled {D fs ts rs cs} {b : Elaboration.DevelopmentWith r D fs} (own : Owns C level r)
    (a : CrossTarget.Scheduled.Site b.world) (mem : a ∈ CrossTarget.Scheduled.sites b.files)
    (src : a.decl.val = .relations ts rs cs) (batch : installs a.install.extension) :
    ∃ x : Whole.Installation _ a.install.extension a.scope a.decl a.pub,
      (alternatives r.target C level).install x ∧ ∀ B (N : (Development.linked b pinned B).Model),
        selectedMeaning r.target C level x (N.val.reduct a.suffix.hom) := by
  obtain ⟨x, ok⟩ := at_job own (a.through.rules_eq.symm.trans b.files.extension.rules_eq) a.install src batch
  exact ⟨x, ok, site_admitted a mem x ok⟩

end Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage
