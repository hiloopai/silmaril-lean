module

import Silmaril.Formats.Linux.Pagemap

namespace Silmaril.Formats.Linux.Pagemap

local instance : DecidableEq ProcFile.kpagecount.Record := inferInstanceAs (DecidableEq KPageCount)
local instance : DecidableEq ProcFile.kpagecgroup.Record := inferInstanceAs (DecidableEq KPageCgroup)

-- The source starts one byte before the window. The first word crosses a leaf boundary.
private def capture : WordCapture :=
  ⟨.leaf 4 0x030201FF ++ .leaf 13 0x0807060504, ⟨23, ⟨24, 16⟩⟩⟩

example :
    ((WordLayout.ofCapture .little capture).map ProcFile.kpagecount.wordRecords).toOption =
      some ⟨3, [some ⟨0x0807060504030201⟩, some ⟨0⟩]⟩ := by decide +kernel

example :
    ((WordLayout.ofCapture .big capture).map (fun layout =>
      (ProcFile.kpagecgroup.lookupWords layout ⟨2⟩, ProcFile.kpagecgroup.lookupWords layout ⟨3⟩,
        ProcFile.kpagecgroup.lookupWords layout ⟨4⟩, ProcFile.kpagecgroup.lookupWords layout ⟨5⟩)
    )).toOption =
      some (.pastEnd, .occupied ⟨0x0102030405060708⟩, .occupied ⟨0⟩, .pastEnd) := by
  decide +kernel

example :
    (WordLayout.ofCapture .big capture).map (fun layout => ProcFile.kpageflags.lookupWords? layout ⟨3⟩) =
      ProcFile.kpageflags.lookup .big capture ⟨3⟩ :=
  ProcFile.kpageflags.lookupWords_eq_lookup .big capture ⟨3⟩ rfl

example :
    (WordLayout.ofCapture .little (.whole capture.bytes 24)).map ProcFile.kpagecount.wordRecords =
      .error (.unalignedLength 17) := rfl

-- Two complete zero words flank a partially unavailable word. The backing tree also
-- has a word's worth of capacity after the exact 24-byte extent.
private def sparseBytes : Prelude.Layout UInt8 :=
  let storage :=
    Prelude.Layout.ofOptionList (List.replicate 15 (some (0 : UInt8)) ++ [none] ++
      List.replicate 8 (some 0) ++ List.replicate 8 (some 255))
  { storage with extent := 24, hExtent := by decide +kernel }

example :
    ((WordLayout.ofByteLayout .little sparseBytes ⟨16, ⟨16, 24⟩⟩).map (fun layout =>
      (ProcFile.kpagecount.wordRecords layout, ProcFile.kpagecount.lookupWords layout ⟨3⟩,
        ProcFile.kpagecount.lookupWords layout ⟨5⟩))).toOption =
      some (⟨2, [some ⟨0⟩, none, some ⟨0⟩]⟩, .vacant, .pastEnd) := by decide +kernel

example :
    (WordLayout.ofByteLayout .big sparseBytes ⟨16, ⟨40, 8⟩⟩).map ProcFile.kpagecount.wordRecords =
      .error .outOfBounds := rfl

-- Payload zero stays redacted under the existing masked context, and a conflicting raw
-- flag pair is still rejected by the same interpretation.
private def pagemapCapture : WordCapture :=
  .whole (.leaf 8 0x8000000000000000 ++ .leaf 8 0xC000000000000000) 80

example :
    ((WordLayout.ofCapture .little pagemapCapture).map (fun layout =>
      let context : Context := ⟨.guardWp, .maskPayload, false, .unknown⟩
      let first := (ProcFile.pagemap.lookupWords? layout ⟨10⟩).map (interpret context)
      let second := (ProcFile.pagemap.lookupWords? layout ⟨11⟩).map (interpret context)
      (first.bind (fun result => (result.map Observation.location).toOption),
        first.bind observedPFN, match second with
          | some (.error .presentAndSwapped) => true
          | _ => false))).toOption =
      some (some (.present .redacted), none, true) := by
  decide +kernel

end Silmaril.Formats.Linux.Pagemap
