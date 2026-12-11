module

public import Silmaril.Formats.Sqlite.File.Header.Paged.Thms
public import Silmaril.Prelude.Recognizer.Thms
import Silmaril.Formats.Sqlite.File.Header.Raw.Thms
import Silmaril.Formats.Sqlite.File.Header.Count.Thms

/-! # Header recognizers on explicit domains -/

public section
namespace Silmaril.Formats.Sqlite.File.Header

open Silmaril.Recognizer
universe u

theorem Raw.prefix_spec {V : Type u} [View.Ops V] :
    SoundOn (fun _ : V => True) Raw.Observed Raw.read? ∧
    CompleteOn (fun _ : V => True) Raw.Observed Raw.read? :=
  sound_complete_iff.mpr fun v _ h => Raw.read?_iff v h

theorem pageOne_spec (size : Nat) :
    SoundOn (PageRead.Consistent size) (OnPageOne size) (readPageOne? size) ∧
    CompleteOn (PageRead.Consistent size) (OnPageOne size) (readPageOne? size) :=
  sound_complete_iff.mpr fun read _ h => readPageOne?_iff size read h

theorem counts_spec (h : Header) :
    SoundOn (fun _ => True) (fun n pair => h.Counts n pair.1 pair.2) h.counts? ∧
    CompleteOn (fun _ => True) (fun n pair => h.Counts n pair.1 pair.2) h.counts? :=
  sound_complete_iff.mpr fun n _ pair => h.counts?_iff n pair.1 pair.2

end Silmaril.Formats.Sqlite.File.Header
