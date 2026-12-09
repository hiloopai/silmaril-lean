module

import Silmaril.Formats.Linux.Pagemap

namespace Silmaril.Formats.Linux.Pagemap

private def pagemapStart : WordCapture :=
  .whole (.leaf 8 0x8000000000000000 ++ .leaf 8 0x8000000000000000 ++
    .leaf 8 0 ++ .leaf 8 0x4000000000000003) 80

private def pagemapLater : WordCapture :=
  .whole (.leaf 8 0x4400000000000003 ++ .leaf 8 0xC000000000000003 ++
    .leaf 8 0x8000000000000003) 160

private def capture : PageTableCapture where
  metadata := ⟨42, 12, .little, ⟨.guardWp, .maskPayload, true, .unknown⟩⟩
  pagemap := [pagemapStart, pagemapLater]
  kpageflags := .captured [.whole (.leaf 8 0x8000000000100000) 0, .whole (.leaf 8 0) 24]
  kpagecount := .captured [.whole (.leaf 8 0) 0]
  kpagecgroup := .captured [.whole (.leaf 8 0) 24]

-- Disclosed zero joins, aliases share the same sample, and all flag and count bits survive.
example : (PageTableState.parse capture).map (fun state =>
    let page := state.metadata.virtualPage (10 * 4096 + 88)
    let joined := (state.lookupPage page).bind PageState.physical
    (joined.map PhysicalPageState.pfn,
      joined.bind (fun physical => physical.flags.toOption.map KPageFlags.encode),
      joined.map PhysicalPageState.count,
      joined.map PhysicalPageState.cgroup,
      (state.lookupPage ⟨11⟩).bind PageState.physical)) =
    .ok (some ⟨0⟩, some 0x8000000000100000, some (.observed ⟨0⟩),
      some .outOfWindow, some ⟨⟨0⟩, .observed (KPageFlags.decode 0x8000000000100000),
        .observed ⟨0⟩, .outOfWindow⟩) := rfl

-- A zero record is captured, while the gap between the two windows supplies no record.
example : (PageTableState.parse capture).map (fun state =>
    (state.lookupPagemap ⟨12⟩, (state.lookupPage ⟨12⟩).map PageState.observation,
      state.lookupPagemap ⟨14⟩, (state.lookupPage ⟨14⟩).map PageState.raw)) =
    .ok (some (decode 0), some (.ok ⟨.notPresent, none, some false, some false, .clear, false⟩),
      none, none) := rfl

-- Swap and guard payloads that coincide with an observed PFN still supply no backlink.
example : (PageTableState.parse capture).map (fun state =>
    ((state.lookupPage ⟨13⟩).map PageState.physical, (state.lookupPage ⟨20⟩).map PageState.physical,
      (state.lookupPage ⟨21⟩).map PageState.physical, (state.lookupPage ⟨21⟩).map PageState.observation,
      (state.lookupPage ⟨22⟩).bind PageState.physical)) =
    .ok (some none, some none, some none, some (.error .presentAndSwapped),
      some ⟨⟨3⟩, .observed (KPageFlags.decode 0), .outOfWindow, .observed ⟨0⟩⟩) := rfl

private def masked : PageTableCapture :=
  { capture with
    metadata.context.canSeePayload := false
    kpagecount := .uncaptured
    kpagecgroup := .unavailable }

example : (PageTableState.parse masked).map (fun state =>
    ((state.lookupPage ⟨10⟩).map PageState.physical,
      (state.lookupPage ⟨10⟩).map (fun page => page.observation.map Observation.location),
      state.lookupKPageFlags ⟨1⟩, state.lookupKPageCount ⟨0⟩, state.lookupKPageCgroup ⟨0⟩)) =
    .ok (some none, some (.ok (.present .redacted)), .outOfWindow, .uncaptured, .unavailable) := rfl

-- Big-endian bytes at file offset 24, with a word spanning two KBytes leaves.
private def bigCount : WordCapture := .whole (.leaf 3 0 ++ .leaf 5 0x0100000000) 24

example : ProcFile.kpagecount.parseList .big bigCount = .ok ⟨3, [⟨1⟩]⟩ := rfl
example : (ProcFile.kpagecount.parseTree .big bigCount).map (·.lookup 3) = .ok (some ⟨1⟩) := rfl
example : (ProcFile.kpagecount.parseMap .little bigCount).map (· ⟨3⟩) =
    .ok (some ⟨0x0100000000000000⟩) := rfl
example : ProcFile.kpagecount.lookup .big bigCount ⟨4⟩ = .ok none := rfl

example : (PageTableState.parse { capture with pagemap := [pagemapLater, pagemapStart] }).map
    (fun _ => ()) = .error ⟨.pagemap, .unorderedOrOverlapping⟩ := rfl

example : (PageTableState.parse { capture with pagemap := [pagemapStart, pagemapStart] }).map
    (fun _ => ()) = .error ⟨.pagemap, .unorderedOrOverlapping⟩ := rfl

example : (PageTableState.parse { capture with kpagecount := .captured [.whole (.leaf 8 0) 9] }).map
    (fun _ => ()) = .error ⟨.kpagecount, .word ⟨9, ⟨9, 8⟩⟩ (.unalignedOffset 9)⟩ := rfl

end Silmaril.Formats.Linux.Pagemap
