module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Defs
public import Silmaril.Formats.Feather.V2.Mixed.Fixture
import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Thms
import Silmaril.Formats.Feather.V2.Mixed.Examples

public section

namespace Silmaril.Proofs.Formats.Feather.V2.MixedCollectionCheckedFixture

open Silmaril Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Mixed
open Silmaril.Formats.Feather.V2.Mixed.Fixture

theorem mixed_readFileWith :
    readFileWith (standardChecked {}) ({} : Limits).observation mixed =
      .ok (expected, [some 0, none]) := by
  have h := Examples.mixed_read
  unfold readAsExpected at h
  split at h
  · rename_i table codecs hRead
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact readFileWith_standard_iff.2 ⟨_, hRead, rfl⟩
  · exact absurd h Bool.false_ne_true

end Silmaril.Proofs.Formats.Feather.V2.MixedCollectionCheckedFixture
