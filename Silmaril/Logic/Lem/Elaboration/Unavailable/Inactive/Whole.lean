module

public import Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
public import Silmaril.Logic.Lem.Development.Source.Defs

/-! # Reading a val whose adjacent definition or printer belongs to another target -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive.Whole
open Reconstruction.Whole (Contract InstallReaderAt operands)
open Core

/-- The source signature and entire publication are checked in the
incoming scope. The inactive sibling contributes no expression tree. -/
structure Header (t : Surface.Target) (s : Scope) (d : Surface.Decl) (p : Publication) where
  name : Surface.Name
  ascii : Option String
  ty : Surface.Scheme
  sig : Signature
  written : d.val = .spec name ascii ty
  typed : SpecifiesIn s.visible ty sig
  published : p = specPub name.val ascii sig
  other : Origin t name.val ascii s.remaining.tail

variable {t : Surface.Target} {s : Scope} {d : Surface.Decl} {p : Publication} {w v : World}

theorem Header.noOperands (h : Header t s d p) : operands d.val = [] := by rw [h.written]; rfl

/-- The name remains locked even after other files have installed more values. -/
theorem Header.absent (h : Header t s d p) {reg fs} (b : Build t reg w fs)
    (job : Job.install s d p ∈ b.files.jobs) (sep : b.separated) (prior : Extension v b.world) :
    v.lookup (s.key h.name.val) = none ∧ v.familyAt (s.key h.name.val) = none := by
  obtain ⟨_, _, _, _, _, _, issued⟩ := b.unavailableSpec job (congrArg Publication.unavailable h.published)
  exact b.noImplementation sep issued prior

def contract (t : Surface.Target) : Contract :=
  fun {w _} _ s d p _ => ∃ h : Header t s d p, w.vacant (s.key h.name.val)

inductive Unchanged : {w v : World} → Extension w v → Prop where
  | id (w : World) : Unchanged (.id w)

def law (t : Surface.Target) : Contract.Law (contract t) :=
  fun {_ _ f _ _ _} _ => Unchanged f

theorem Unchanged.preserves {f : Extension w v} (h : Unchanged f) :
    v = w ∧ Development.installs f = false ∧ ∀ N : Interpretation v.frag, HEq (N.reduct f.hom) N := by
  cases h; exact ⟨rfl, rfl, fun _ => HEq.rfl⟩

theorem typed {n a ty sig} (h : Effect t s (.spec n a ty) (specPub n.val a sig)) :
    SpecifiesIn s.visible ty sig := by
  cases h; assumption

def header? (t : Surface.Target) (s : Scope) (d : Surface.Decl) (p : Publication) : Option (Header t s d p) :=
  match src : d.val with
  | .spec n a ty => do
    let some (_, _, sig) := p.unavailable | none
    if eq : p = specPub n.val a sig then
      let ⟨origin⟩ ← origin? t n.val a s.remaining.tail
      let ⟨ok⟩ ← (validate t s d p).toOption
      have h := ok (by rw [eq]; rfl)
      return ⟨n, a, ty, sig, src, typed (n := n) (a := a) (t := t) (by rwa [src, eq] at h), eq, origin⟩
    else none
  | _ => none

def unchanged? : {v : World} → (f : Extension w v) → Option (PLift (Unchanged f))
  | _, .id _ => some ⟨.id _⟩
  | _, _ => none

/-- No forward inclusion is needed. A caller cannot substitute an
installing extension or omit the actual target's inactive origin. -/
def install {r : Rules} {D : TypeModel} : InstallReaderAt (law r.target) (some r) D :=
  fun {w s d p} _ _ i => do
    let h ← header? r.target s d p
    let ⟨unchanged⟩ ← unchanged? i.extension
    if fresh : w.vacant (s.key h.name.val) then
      let zero := congrArg List.length h.noOperands
      return ⟨⟨fun j => (j.cast zero).elim0, ⟨h, fresh⟩, fun j => (j.cast zero).elim0⟩, unchanged⟩
    else none

end Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive.Whole
