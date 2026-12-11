module

public import Silmaril.Logic.Lem.Library.Word.Installation.Defs

/-! # A typed Machine_word reservation with only an OCaml printer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Installation.Unavailable
open Elaboration Core
open Elaboration.Unavailable.Inactive (competing)
open Elaboration.Unavailable.Inactive.Whole (Unchanged unchanged?)
open Reconstruction.Whole (Contract InstallReaderAt operands)

def key : Key := ["Machine_word", "ocaml_inject"]

/-- The bare-name policy for ordinary inactive printers excludes dots.
Recognize just the qualified foreign name of this word operation. -/
def printer (t : Surface.Target) (name : String) : List Surface.Decl → Bool
  | ⟨_, .directive (.termRep .ocaml .function ⟨n, []⟩ [] (.replacement ⟨_, .backend token⟩))⟩ :: rest =>
    n.val == name && token == "Lem.machine_word_inject" &&
      !rest.any (competing t [name]) && !rest.any (competing .ocaml [name])
  | _ => false

variable {t : Surface.Target} (p : Standard.Prepared t) {w v : World}
  {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}

/-- Require the original val, the exact word-policy publication and the
next sibling in its scope. The OCaml operation has no prover meaning. -/
def contract : Contract := fun {w _} f s d pub _ =>
  w.types = p.types ∧ p.size.isNone = false ∧ w.vacant key ∧ pub.valid s ∧ Unchanged f ∧
  ∃ x ty, d.val = .spec x none ty ∧ printer t x.val s.remaining.tail ∧
    site? t (Standard.wordProfile p.size) s (.spec x none ty) = some (pub, none)

def law : Contract.Law (contract p) := fun {w v f _ _ _} _ =>
  v = w ∧ Development.installs f = false ∧ ∀ N : Interpretation v.frag, HEq (N.reduct f.hom) N

theorem preserves (i : Reconstruction.Whole.Installation (contract p) f s d pub) : law p i :=
  i.authorized.2.2.2.2.1.preserves

def check? (hd : w.types = p.types) (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) :
    Option (PLift (∃ i : Reconstruction.Whole.Installation (contract p) f s d pub, law p i)) :=
  match h : d.val with
  | .spec x none ty => do
    guard (ocamlOnly t (s.key x.val))
    if ok : p.size.isNone = false ∧ w.vacant key ∧ pub.valid s ∧ printer t x.val s.remaining.tail ∧
        site? t (Standard.wordProfile p.size) s (.spec x none ty) = some (pub, none) then
      let ⟨unchanged⟩ ← unchanged? f
      let zero : (operands d.val).length = 0 := by rw [h]; rfl
      let i : Reconstruction.Whole.Installation (contract p) f s d pub :=
        ⟨fun j => (j.cast zero).elim0, ⟨hd, ok.1, ok.2.1, ok.2.2.1, unchanged, x, ty, h, ok.2.2.2⟩,
          fun j => (j.cast zero).elim0⟩
      return ⟨i, preserves p i⟩
    else none
  | _ => none

def reader {r} (_inc : Component p.rules r p.types) : InstallReaderAt (law p) (some r) p.types :=
  fun {_ s d pub} _ hd i => check? p hd i.extension s d pub

theorem typed (i : Reconstruction.Whole.Installation (contract p) f s d pub) :
    (t = .hol ∨ t = .isabelle) ∧ ∃ x ty sig, d.val = .spec x none ty ∧ s.key x.val = key ∧
      SpecifiesIn s.visible ty sig ∧ sig.scheme = ocamlInjection ∧ pub = Elaboration.Unavailable.specPub x.val none sig := by
  obtain ⟨x, ty, written, _, hit⟩ := i.authorized.2.2.2.2.2
  obtain ⟨on, k, _, sig, src, eq, pubEq⟩ := ocaml_spec hit
  exact ⟨on, x, ty, sig, written, k, src, eq, pubEq⟩

variable {reg : Registry} {u : World} {fs : List Surface.File} (b : Build t reg u fs)

/-- Retain the instantiated source signature after later opens and imports. -/
theorem recorded (i : Reconstruction.Whole.Installation (contract p) f s d pub)
    (job : Job.install s d pub ∈ b.files.jobs) :
    ∃ sig, sig.scheme = ocamlInjection ∧ (key, sig) ∈ b.exports.unavailable := by
  obtain ⟨_, x, _, sig, _, k, _, eq, issued⟩ := typed p i
  obtain ⟨_, _, _, _, _, _, mem⟩ := b.unavailableSpec job (congrArg Publication.unavailable issued)
  exact ⟨sig, eq, k ▸ mem⟩

theorem absent (i : Reconstruction.Whole.Installation (contract p) f s d pub)
    (job : Job.install s d pub ∈ b.files.jobs) (sep : b.separated) {z : World} (prior : Extension z b.world) :
    z.lookup key = none ∧ z.familyAt key = none := by
  obtain ⟨_, _, mem⟩ := recorded p b i job
  exact b.noImplementation sep mem prior

end Silmaril.Logic.Lem.Library.Word.Installation.Unavailable
