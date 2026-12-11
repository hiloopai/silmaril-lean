module

public import Silmaril.Formats.Sqlite.File.Freelist.Paged.Defs
import Silmaril.Formats.Sqlite.File.Thms
import Silmaril.Formats.Sqlite.File.View.Materialize.Thms
import Silmaril.Formats.Sqlite.File.Freelist.Chain.Thms
import Silmaril.Formats.Sqlite.File.Header.Count.Thms
import Silmaril.Formats.Sqlite.File.Header.Paged.Thms
import Silmaril.Formats.Sqlite.File.PageRead.Thms
import Silmaril.Prelude.Pages.Read.Thms

public section
open Silmaril.Formats Silmaril.Formats.Sqlite.File
namespace Silmaril.Proofs.Formats.Sqlite.File.Freelist.Paged

private theorem prefix_eq (full part : View) (usable : Nat)
    (e : full.sub? 0 usable = some part) :
    (View.ofBytes (Bytes.ofList (full.materialize.toList.take usable))).get? = part.get? := by
  obtain ⟨_, _, len, bound⟩ := View.sub?_spec _ _ _ _ e
  have fits : usable ≤ full.length := by omega
  funext i
  by_cases hi : i < usable
  · rw [View.sub?_read _ _ _ _ _ e hi, Nat.zero_add, ← full.materialize_get? i (by omega)]
    simp [View.get?, View.ofBytes, View.materialize_length, fits, hi]
    simp [Bytes.ofList, PageRead.byteArray_byte_eq, hi]
  · simp [View.get?, View.ofBytes, View.materialize_length, fits, hi, len]

private theorem wire_eq (v w : View) (e : v.get? = w.get?) (t : FreelistTrunk) :
    FreelistTrunk.Wire v t ↔ FreelistTrunk.Wire w t := by
  simp only [FreelistTrunk.Wire, View.readBE?_view, View.be?, e]

theorem trunk_image (image : Image) (pos : 0 < image.header.pageSize) :
    FreelistTrunk.OnPages image.header image.pageCount image.pageRead = FreelistTrunk.At image := by
  funext number t
  apply propext
  unfold FreelistTrunk.OnPages FreelistTrunk.At Image.pageRead Image.usablePage?
  simp only [Nat.ne_of_gt pos, ↓reduceIte]
  cases read : image.page? number with
  | none => simp
  | some full =>
    have len := (Image.page?_spec _ _ _ read).2.2.2.2
    have fits : image.header.usableSize ≤ full.length := by
      unfold Header.usableSize
      omega
    have found : (full.sub? 0 image.header.usableSize).isSome := by simp [View.sub?, fits]
    obtain ⟨part, eq⟩ := Option.isSome_iff_exists.mp found
    simp [eq, View.materialize_length, len, wire_eq _ _ (prefix_eq full part _ eq) t]

theorem freelist?_onPages {source : Bytes} {image : Image} (parsed : parse? source = some image)
    (fl : Freelist) :
    freelist? image = some fl ↔ Freelist.OnPages image.header image.pageCount image.pageRead fl := by
  have size := ((parse?_counts_iff _ _).mp parsed).2.2.1.2.2
  unfold Header.usableSize at size
  rw [Freelist.OnPages, trunk_image image (by omega)]
  exact freelist?_iff_of_parse? source image fl parsed

theorem image_equiv {a b : Bytes} {left right : Image}
    (ha : parse? a = some left) (hb : parse? b = some right)
    (same : PageRead.Equiv left.pageRead right.pageRead) :
    left.header = right.header ∧ left.pageCount = right.pageCount ∧
      freelist? left = freelist? right := by
  obtain ⟨_, xs, rx, _, hx⟩ :=
    (Header.readPageOne?_iff _ _ _).mp (Header.readPageOne?_image ha)
  obtain ⟨_, ys, ry, _, hy⟩ :=
    (Header.readPageOne?_iff _ _ _).mp (Header.readPageOne?_image hb)
  have bytes : xs = ys := Option.some.inj (rx.symm.trans ((same 1).trans ry))
  rw [bytes] at hx
  have header := Option.some.inj (hx.symm.trans hy)
  have count : left.pageCount = right.pageCount := by
    have domain (n : Nat) : (0 < n ∧ n ≤ left.pageCount) ↔ (0 < n ∧ n ≤ right.pageCount) := by
      rw [← Image.pageRead_hasCount_of_parse? ha n, ← Image.pageRead_hasCount_of_parse? hb n, same]
    have := domain left.pageCount
    have := domain right.pageCount
    omega
  refine ⟨header, count, ?_⟩
  apply Option.ext
  intro fl
  rw [freelist?_onPages ha, freelist?_onPages hb, header, count, funext same]

end Silmaril.Proofs.Formats.Sqlite.File.Freelist.Paged
