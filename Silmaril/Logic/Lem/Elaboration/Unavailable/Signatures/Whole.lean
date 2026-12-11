module

public import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive.Whole

/-! # Reading an opted-in, body-free signature block under a composed policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Whole
open Reconstruction.Whole (Contract InstallReaderAt operands)
open Inactive.Whole (Unchanged unchanged?)

variable {path : Key} {s : Scope} {d : Surface.Decl} {p : Publication}
  {w v : World} {f : Extension w v}

/-- Evidence at the original cursor, independently of which component
of the active policy issued this publication. -/
structure Header (path : Key) (s : Scope) (d : Surface.Decl) (p : Publication) where
  name : Surface.Name
  ty : Surface.Scheme
  sig : Signature
  written : d.val = .spec name none ty
  typed : SpecifiesIn s.visible ty sig
  published : p = specPub name.val none sig
  origin : Origin path s name.val

theorem Header.effect (a : Header path s d p) (t : Surface.Target) : Effect t s d.val p := by
  obtain ⟨_, _, _, src, typed, pub, _⟩ := a
  rw [src, pub]
  exact .spec typed

theorem Header.issued (a : Header path s d p) :
    Signatures.issued path a.name.val a.sig (.install s d p) :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true a.published, (eligible_iff ..).mpr a.origin⟩

/-- The job supplies the source position and registry entry. Separation
excludes runtime values and families throughout the completed link. -/
theorem Header.absent (a : Header path s d p) {t reg fs} (b : Build t reg w fs)
    (job : Job.install s d p ∈ b.files.jobs) (sep : b.separated) :
    Absent b path a.name.val a.sig :=
  Signatures.absent b (List.any_eq_true.mpr ⟨_, job, a.issued⟩) sep

def contract (path : Key) : Contract := fun {w _} f s d p _ =>
  Unchanged f ∧ p.valid s ∧ ∃ a : Header path s d p,
    w.lookup (s.key a.name.val) = none ∧ w.familyAt (s.key a.name.val) = none

def law (t : Surface.Target) (path : Key) : Contract.Law (contract path) := fun {w v f s d p} _ =>
  (rules t path).declaration w.frame s d p v.frame ∧
  v = w ∧ Development.installs f = false ∧ ∀ N : Core.Interpretation v.frag, HEq (N.reduct f.hom) N

theorem preserves (t : Surface.Target) (i : Reconstruction.Whole.Installation (contract path) f s d p) :
    law t path i := by
  obtain ⟨h, _, a, vacant⟩ := i.authorized
  exact ⟨⟨a.effect t, congrArg World.frame h.preserves.1, _, _, a.published,
    (eligible_iff ..).mpr a.origin, vacant⟩, h.preserves⟩

def check? (t : Surface.Target) (path : Key) (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) :
    Option (PLift (∃ i : Reconstruction.Whole.Installation (contract path) f s d p, law t path i)) :=
  match src : d.val with
  | .spec n none ty => do
    let some (_, _, sig) := p.unavailable | none
    if ok : p = specPub n.val none sig ∧ eligible path s n.val ∧ p.valid s ∧ w.vacant (s.key n.val) then
      let ⟨same⟩ ← unchanged? f
      let ⟨valid⟩ ← (validate t s d p).toOption
      have effect := valid (by rw [ok.1]; rfl)
      let a : Header path s d p := ⟨n, ty, sig, src,
        Inactive.Whole.typed (t := t) (n := n) (a := none) (by rwa [src, ok.1] at effect),
        ok.1, (eligible_iff ..).mp ok.2.1⟩
      have no := Bool.and_eq_true_iff.mp ok.2.2.2
      have zero : (operands d.val).length = 0 := by rw [src]; rfl
      let i : Reconstruction.Whole.Installation (contract path) f s d p :=
        ⟨fun j => (j.cast zero).elim0, ⟨same, ok.2.2.1, a, Option.isNone_iff_eq_none.mp no.1,
          Option.isNone_iff_eq_none.mp no.2⟩, fun j => (j.cast zero).elim0⟩
      return ⟨i, preserves t i⟩
    else none
  | _ => none

/-- Add with `Bundle.ofInstall` at the same lexical path as the signature
adapter. This callback can only read already checked jobs. -/
def install (path : Key) {r : Rules} {D : Core.TypeModel} : InstallReaderAt (law r.target path) (some r) D :=
  fun {_ s d p} _ _ i => check? r.target path i.extension s d p

end Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Whole
