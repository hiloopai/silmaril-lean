module

import Silmaril.Formats.Linux.Pagemap.Entry

/-! # Pagemap fixtures and mapping counterexamples -/

namespace Silmaril.Formats.Linux.Pagemap

/-! The input words are synthetic fixtures. The guard word follows the
v6.15 PTE marker encoding. -/

private def disclosed : Context := ⟨.guardWp, .maskPayload, true, .unknown⟩
private def masked : Context := { disclosed with canSeePayload := false }
private def location (ctx : Context) (word : UInt64) : Except InterpretError Location :=
  (interpret ctx (decode word)).map Observation.location

example : decode 0xffffffffffffffff =
    ⟨0x7fffffffffffff, ⟨true, true, true, true, 3, true, true, true⟩⟩ := rfl
example : encode (decode 0xd9abcdef01234567) = 0xd9abcdef01234567 := rfl
example : location disclosed 0xd9abcdef01234567 = .error .presentAndSwapped := rfl
example : location disclosed 0x0400000000000000 = .error .guardWithoutSwap := rfl
example : location disclosed 1 = .error .payloadWithoutPage := rfl

example : location disclosed 0x8000000000000000 = .ok (.present (.disclosed 0)) := rfl
example : location masked 0x8000000000000000 = .ok (.present .redacted) := rfl
example : location masked 0x8000000000000123 = .error .nonzeroMaskedPayload := rfl
example : (decode 0x8000000000000000).redact = (decode 0x8000000000000123).redact := rfl

example : location disclosed 0x407fffffffffffff =
    .ok (.swapped (.disclosed ⟨31, 0x3ffffffffffff⟩)) := rfl
example : location disclosed 0x4000000000000000 =
    .ok (.swapped (.disclosed ⟨0, 0⟩)) := rfl
example : location masked 0x4000000000000000 = .ok (.swapped .redacted) := rfl
example : location masked 0x4000000000000021 = .error .nonzeroMaskedPayload := rfl
example : (decode 0x4000000000000000).redact = (decode 0x4000000000000021).redact := rfl

example : location disclosed 0x440000000000009f =
    .ok (.guard (.disclosed ⟨31, 4⟩)) := rfl
example : location masked 0x4400000000000000 = .ok (.guard .redacted) := rfl
example : location disclosed 0 = .ok .notPresent := rfl
example : interpret disclosed (decode 0x0080000000000000) =
    .ok ⟨.notPresent, none, some true, some false, .clear, false⟩ := rfl

example : interpret ⟨.pageShift, .restrictedOpen, false, .unknown⟩
    (decode 0x8600000000000000) = .error .openDenied := rfl
example : interpret ⟨.pageShift, .restrictedOpen, true, .unknown⟩
    (decode 0x8600000000000000) =
    .ok ⟨.present (.disclosed 0), some 12, none, none, .unavailable, false⟩ := rfl
example : interpret ⟨.legacySoftDirty, .restrictedOpen, true, .unknown⟩
    (decode 0x8180000000000000) =
    .ok ⟨.present (.disclosed 0), none, some true, none, .unavailable, false⟩ := rfl

example : (interpret disclosed (decode 0x8200000000000000)).map Observation.uffd =
    .ok .writeProtected := rfl
example : (interpret ⟨.guardUffdTracking, .maskPayload, true, .rwp⟩
    (decode 0x8200000000000000)).map Observation.uffd = .ok .readWriteProtected := rfl
example : (interpret ⟨.guardUffdTracking, .maskPayload, true, .unknown⟩
    (decode 0x8200000000000000)).map Observation.uffd = .ok .trackedUnknownMode := rfl

/-! One allocation contains frames 7 and 8. Frame 7 is queried at address 10
in address space 0. -/

private def allocation (frame : Nat) : Prop := frame = 7 ∨ frame = 8

private def aliased : Mapping := fun mm va frame =>
  mm = 0 ∧ ((frame = 7 ∧ (va = 10 ∨ va = 11)) ∨ (frame = 8 ∧ va = 20))

private def split : Mapping := fun mm va frame =>
  (mm = 0 ∧ va = 10 ∧ frame = 7) ∨ (mm = 1 ∧ va = 20 ∧ frame = 8)

private theorem aliased_no_cross : ¬ CrossProcessMapping aliased 0 allocation := by
  intro ⟨_, _, _, _, mapped, other⟩
  exact other mapped.1

private theorem split_cross : CrossProcessMapping split 0 allocation :=
  ⟨8, 20, 1, Or.inr rfl, Or.inr ⟨rfl, rfl, rfl⟩, by decide⟩

private def aliasesKnownLocal : LargeAllocationReport aliased 0 10 7 allocation where
  mapped := ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  member := Or.inl rfl
  maybeShared := false
  covers h := (aliased_no_cross h).elim

private def splitReport : LargeAllocationReport split 0 10 7 allocation where
  mapped := Or.inl ⟨rfl, rfl, rfl⟩
  member := Or.inl rfl
  maybeShared := true
  covers _ := rfl

-- Same-address-space aliases can clear the traditional bit while the large
-- allocation report sets it.
example : TraditionalReport aliased 0 10 7 false ∧ aliasesKnownLocal.bit = true := by
  refine ⟨⟨fun h => Bool.noConfusion h, ?_⟩, rfl⟩
  intro unique
  have h := unique.2 0 11 ⟨rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  omega

-- Another process maps a different frame of the allocation. The queried
-- frame still has one mapping, but the allocation report clears the bit.
example : TraditionalReport split 0 10 7 true ∧ splitReport.bit = false := by
  refine ⟨⟨fun _ => ⟨splitReport.mapped, ?_⟩, fun _ => rfl⟩,
    splitReport.cross_process_forces_clear split_cross⟩
  intro other addr mapped
  rcases mapped with same | remote
  · exact ⟨same.1, same.2.1⟩
  · have := remote.2.2
    omega

private def afterUnmap : Mapping := fun mm va frame => mm = 0 ∧ va = 10 ∧ frame = 7

private def staleReport : LargeAllocationReport afterUnmap 0 10 7 allocation where
  mapped := ⟨rfl, rfl, rfl⟩
  member := Or.inl rfl
  maybeShared := splitReport.maybeShared
  covers _ := rfl

-- The remote mapping was removed and the maybe-shared result remained set.
example : CrossProcessMapping split 0 allocation ∧ staleReport.bit = false ∧
    SameProcessAllocation afterUnmap 0 10 7 allocation := by
  refine ⟨split_cross, rfl, staleReport.mapped, staleReport.member, ?_⟩
  intro ⟨_, _, _, _, mapped, other⟩
  exact other mapped.1

/-! Clearing the PTE erases the swapped PTE and its local soft-dirty bit.
The same file offset can still have data while the page is off RAM. -/

private def slot : SwapPayload := ⟨1, 4⟩
private def swappedPage : SharedPage := ⟨.swappedOut slot false, .swap slot true, false⟩
private def hole : SharedPage := ⟨.neverAllocated, .empty, false⟩

example : encode swappedPage.observe = 0x4080000000000081 := by decide
example : encode swappedPage.clearPte.observe = 0 := by decide
example : swappedPage.clearPte.observe = hole.observe := by decide
example : encode ({ swappedPage with vmaSoftDirty := true }).clearPte.observe =
    0x0080000000000000 := by decide

example : SupplementaryObservation.Accurate ⟨true, false⟩ swappedPage.backing := ⟨rfl, rfl⟩
example : SupplementaryObservation.Accurate ⟨false, false⟩ hole.backing := ⟨rfl, rfl⟩
example : SupplementaryObservation.Accurate ⟨true, true⟩ (.swappedOut slot true) := ⟨rfl, rfl⟩
example : SupplementaryObservation.Accurate ⟨true, true⟩ .resident := ⟨rfl, rfl⟩

end Silmaril.Formats.Linux.Pagemap
