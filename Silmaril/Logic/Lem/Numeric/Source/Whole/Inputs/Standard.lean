module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Thms
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Read
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms

/-! # Input laws for the whole-source numeric reader -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Elaboration (World Extension Scope Publication)
open Reconstruction.Whole (Installation)
open Standard.Denotation.Whole (inputLaw input_iff Justified aligned)
variable {t : Surface.Target} {T : Core.TypeModel} {w v : World}
  {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

def meaning (t : Surface.Target) (T : Core.TypeModel) : Standard.Denotation.Whole.Meaning (contract t T) :=
  fun {_ _} {_} {_ d p} i N => Promise d p ∨ Models t T i N

/-- A definition cannot discharge the policy law as a promise. -/
theorem meaning_binding_iff {l b}
    (i : Installation (contract t T) f s ⟨l, .value b⟩ p) (N : Core.Interpretation v.frag) :
    meaning t T i N ↔ Models t T i N := by
  refine ⟨fun h => h.resolve_left ?_, Or.inr⟩
  rintro ⟨_, _, _, _, bad, _⟩; cases bad

theorem Matches.input {i : Installation (contract t T) f s d p} (h : Matches t T i) :
    inputLaw Development.pinned (meaning t T) i :=
  (input_iff i).mpr h.admitted

/-- Necessity uses the admitted runtime model, so an impossible
primitive assignment cannot make this universal test pass. -/
theorem pinned_iff (i : Installation (contract t T) f s d p) :
    inputLaw Development.pinned (meaning t T) i ↔ Matches t T i := by
  refine ⟨fun law => (runtime_iff i).mp ?_, Matches.input⟩
  have ok := (Development.runtime_admitted f (Development.fixed w)).mpr ⟨rfl, fun _ h => h.elim⟩
  exact (input_iff i).mp law _ _ ok

/-- The install callback for Standard's input-law reader. It reuses
the source certificate without interpreting or enumerating operands. -/
def pinnedReader (a : Standard.Prepared t) :
    Reconstruction.Whole.InstallReaderAt (inputLaw Development.pinned (meaning t a.types)) (some a.rules) a.types :=
  fun hr _ i => (read? a hr i).map fun ⟨h⟩ => ⟨h.elim fun x hx => ⟨x, hx.input⟩⟩

/-- Numeric sites in mixed links are justified even when an unrelated
definition or installation has no source reader yet. -/
theorem pinned_site {ss} (b : Standard.Linked t ss) (a : CrossTarget.Scheduled.Site b.development.world)
    (mem : a ∈ CrossTarget.Scheduled.sites b.development.files) (mark : site a.decl a.pub) :
    ∃ i : Installation (contract t b.prepared.types) a.install.extension a.scope a.decl a.pub,
      Matches t b.prepared.types i ∧ ∀ C (N : (Development.linked b.development Development.pinned C).Model),
        meaning t b.prepared.types i (N.val.reduct a.suffix.hom) := by
  have hr := a.through.rules_eq.symm.trans b.development.files.extension.rules_eq
  obtain ⟨i, h⟩ := of_authorized b.prepared a.install.extension hr a.install.justified mark
  exact ⟨i, h, Standard.Denotation.Whole.site_admitted a mem i h.input⟩

theorem justified (a : Standard.Prepared t) {t' reg w fs} (b : Elaboration.Build t' reg w fs)
    (x : Reconstruction.Whole.BatchTree (profile a) t' fs (Reconstruction.eraseBuild b))
    (h : x.Matches (alignment a)) :
    Justified (alignment a) (meaning t a.types) b Development.pinned :=
  aligned ((Reconstruction.Whole.build_ready_iff b).mpr ⟨x, h⟩) (fun _ hx => Matches.input hx)

end Silmaril.Logic.Lem.Numeric.Source.Whole
