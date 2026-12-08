module

public import Silmaril.Formats.TextDecoder.Subcategory.Defs
public import Silmaril.Formats.TextDecoder.Instances.Thms
import Silmaril.Proofs.Formats.TextDecoder.Subcategory

/-!
# The lattice of full subcategories of `PCharDecoder`: laws and witnesses

* Characterizations: `IsTotalP` is exactly the image of `totalToPartial`
  (`isTotalP_iff`); on that image, `IsInjOnSuccess` is injectivity
  (`totalInj_iff`); `IsWidthImage = ∃ n, HasSrc (BitVec n)` (`isWidthImage_iff`).
* Lifts: `CharDecoder ⥤ IsTotalP.FullSubcategory` and
  `InjCharDecoder ⥤ (IsTotalP ⊓ IsInjOnSuccess).FullSubcategory` (full and
  faithful, from Mathlib's `ObjectProperty.lift` instances).
* Order facts with witnesses: `IsTotalP ⊓ IsInjOnSuccess < IsTotalP`
  (`constP`); `IsTotalP` and `IsInjOnSuccess` are incomparable (`constP`,
  `natCharDec`); distinct fixed sources meet only for equal types
  (`hasSrc_inf_hasSrc`); `HasSrc (BitVec n) ≤ IsWidthImage`;
  `HasSrc α ≤ HasSrcIso α`.  Latin-1 lies in
  `IsTotalP ⊓ IsInjOnSuccess ⊓ HasSrc UInt8`, `natChar` in
  `IsInjOnSuccess ⊓ HasSrc ℕ` but not `IsTotalP`; so `natCharDec` witnesses
  that `IsTotalP ⊔ HasSrc ℕ` is strictly larger than `IsTotalP`.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

open CategoryTheory

theorem isTotalP_iff (X : PCharDecoder) :
    IsTotalP X ↔ ∃ Y : CharDecoder, totalToPartial.obj Y = X :=
  Proofs.Formats.TextDecoder.isTotalP_iff X

theorem totalInj_iff (Y : CharDecoder) :
    (IsTotalP ⊓ IsInjOnSuccess) (totalToPartial.obj Y) ↔ Function.Injective Y.dec :=
  Proofs.Formats.TextDecoder.totalInj_iff Y

theorem isWidthImage_iff (X : PCharDecoder) : IsWidthImage X ↔ ∃ n, HasSrc (BitVec n) X :=
  Proofs.Formats.TextDecoder.isWidthImage_iff X

theorem isTotalP_of_iso {X Y : PCharDecoder} (e : X ≅ Y) (h : IsTotalP X) : IsTotalP Y :=
  Proofs.Formats.TextDecoder.isTotalP_of_iso e h

theorem isInjOnSuccess_of_iso {X Y : PCharDecoder} (e : X ≅ Y) (h : IsInjOnSuccess X) :
    IsInjOnSuccess Y :=
  Proofs.Formats.TextDecoder.isInjOnSuccess_of_iso e h

theorem not_isTotalP_natCharDec : ¬ IsTotalP natCharDec :=
  Proofs.Formats.TextDecoder.not_isTotalP_natCharDec

theorem not_isInjOnSuccess_constP : ¬ IsInjOnSuccess constP :=
  Proofs.Formats.TextDecoder.not_isInjOnSuccess_constP

theorem hasSrcIso_of_iso {α : Type} {X Y : PCharDecoder} (e : X ≅ Y) (h : HasSrcIso α X) :
    HasSrcIso α Y :=
  Proofs.Formats.TextDecoder.hasSrcIso_of_iso e h

instance : IsTotalP.IsClosedUnderIsomorphisms := ⟨isTotalP_of_iso⟩
instance : IsInjOnSuccess.IsClosedUnderIsomorphisms := ⟨isInjOnSuccess_of_iso⟩
instance (α : Type) : (HasSrcIso α).IsClosedUnderIsomorphisms := ⟨hasSrcIso_of_iso⟩

theorem hasSrc_le_hasSrcIso (α : Type) : HasSrc α ≤ HasSrcIso α := fun _ h => ⟨Equiv.cast h⟩

theorem hasSrc_inf_hasSrc {α β : Type} {X : PCharDecoder} (h : (HasSrc α ⊓ HasSrc β) X) :
    α = β := h.1.symm.trans h.2

theorem hasSrc_bitVec_le_isWidthImage (n : ℕ) : HasSrc (BitVec n) ≤ IsWidthImage :=
  fun X h => (isWidthImage_iff X).mpr ⟨n, h⟩

theorem totalToPartial_isTotalP (Y : CharDecoder) : IsTotalP (totalToPartial.obj Y) :=
  fun _ => rfl

/-- Total decoders, landing in the full subcategory `IsTotalP`. -/
def totalToTotalP : CharDecoder ⥤ IsTotalP.FullSubcategory :=
  IsTotalP.lift totalToPartial totalToPartial_isTotalP

theorem injChar_mem (Y : InjCharDecoder) :
    (IsTotalP ⊓ IsInjOnSuccess) (totalToPartial.obj Y.obj) :=
  (totalInj_iff Y.obj).mpr Y.2

/-- Injective total decoders, landing in `IsTotalP ⊓ IsInjOnSuccess`. -/
def injToTotalInjP : InjCharDecoder ⥤ (IsTotalP ⊓ IsInjOnSuccess).FullSubcategory :=
  (IsTotalP ⊓ IsInjOnSuccess).lift ((Decoder.IsInjective Char).ι ⋙ totalToPartial) injChar_mem

instance : totalToTotalP.Full := by unfold totalToTotalP; infer_instance
instance : totalToTotalP.Faithful := by unfold totalToTotalP; infer_instance
instance : injToTotalInjP.Full := by unfold injToTotalInjP; infer_instance
instance : injToTotalInjP.Faithful := by unfold injToTotalInjP; infer_instance

/-- Latin-1 is total, injective and has source `UInt8`. -/
theorem latin1P_mem : (IsTotalP ⊓ IsInjOnSuccess ⊓ HasSrc UInt8) latin1P :=
  ⟨(totalInj_iff latin1CharDec).mpr uint8Latin1_injective, rfl⟩

/-- `natChar` is injective on successes with source `ℕ`, but not total. -/
theorem natCharDec_mem : (IsInjOnSuccess ⊓ HasSrc ℕ) natCharDec ∧ ¬ IsTotalP natCharDec :=
  ⟨⟨injOnDom_natChar, rfl⟩, not_isTotalP_natCharDec⟩

theorem constP_isTotalP : IsTotalP constP := fun _ => rfl

theorem totalInj_lt_total : IsTotalP ⊓ IsInjOnSuccess < IsTotalP :=
  lt_of_le_not_ge inf_le_left fun h => not_isInjOnSuccess_constP (h _ constP_isTotalP).2

theorem total_injOnSuccess_incomparable :
    ¬ IsTotalP ≤ IsInjOnSuccess ∧ ¬ IsInjOnSuccess ≤ IsTotalP :=
  ⟨fun h => not_isInjOnSuccess_constP (h _ constP_isTotalP),
   fun h => not_isTotalP_natCharDec (h _ natCharDec_mem.1.1)⟩

theorem total_lt_total_sup_hasSrc_nat : IsTotalP < IsTotalP ⊔ HasSrc ℕ :=
  lt_of_le_not_ge le_sup_left fun h => not_isTotalP_natCharDec (h _ (Or.inr rfl))

end Silmaril.Formats.TextDecoder
