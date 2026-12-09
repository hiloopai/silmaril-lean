module

import SqliteLeafBundleReplay
import Silmaril.Elf.Corpus.SqliteBufferLeaves.Thms

open SqliteLeafBundleReplay
open Silmaril.Elf.LeafBundle
open Silmaril.Elf.Link.ElfBind
open Silmaril.X86

namespace SqliteLeafBundleChecks

private def replaceFirst (rows : List OfferedRow) : Bundle :=
  { bundle with builds := { build0 with rows } :: bundle.builds.drop 1 }

private def wrongExtent : OfferedRow :=
  let shifted := { slice0_1.extent with fileOffset := slice0_1.extent.fileOffset + 1 }
  { offer0_1 with outcome := .translated shifted body0_1 }

private def wrongBody : OfferedRow :=
  { offer0_1 with outcome := .translated slice0_1.extent (.result .loadLE) }

private def wrongFrame : OfferedRow :=
  ⟨{ offer0_1.row with declaration := { offer0_1.row.declaration with contract := .returnSlot } },
    receipt0_1, .translated slice0_1.extent body0_1⟩

private def wrongAbi : OfferedRow :=
  ⟨{ offer0_1.row with declaration := { offer0_1.row.declaration with abi := .ms64 } },
    receipt0_1, .translated slice0_1.extent body0_1⟩

theorem rejectsOmittedRow :
    (replaceFirst [offer0_0, offer0_1, offer0_2]).check plan inventory = false := by decide +kernel

theorem rejectsDuplicateRow :
    (replaceFirst [offer0_0, offer0_1, offer0_1, offer0_3]).check plan inventory = false := by
  decide +kernel

theorem rejectsOmittedBuild :
    ({ bundle with builds := [build0, build1] }).check plan inventory = false := by decide +kernel

theorem rejectsForeignImport :
    bundle.check { plan with imports := [⟨"clock", .registers, .sysv64, .returnSlot⟩] }
      inventory = false := by decide +kernel

theorem rejectsWrongAbi :
    (replaceFirst [offer0_0, wrongAbi, offer0_2, offer0_3]).check plan inventory = false := by
  decide +kernel

theorem rejectsWrongFrame :
    (replaceFirst [offer0_0, wrongFrame, offer0_2, offer0_3]).check plan inventory = false := by
  decide +kernel

theorem rejectsShiftedExtent :
    (replaceFirst [offer0_0, wrongExtent, offer0_2, offer0_3]).check plan inventory = false := by
  decide +kernel

theorem rejectsWrongBufferIR :
    (replaceFirst [offer0_0, wrongBody, offer0_2, offer0_3]).check plan inventory = false := by
  decide +kernel

theorem rejectsSwappedBufferRule :
    checkBody .readBE32 slice0_2 body0_1 = false := by decide +kernel

theorem rejectsRelocatedBody :
    checkBody .readBE32 { slice0_1 with hasRelocation := true } body0_1 = false := by decide +kernel

theorem rejectsPartialExtent :
    checkBody .readBE32 { slice0_1 with extent := { slice0_1.extent with size := 4 } }
      body0_1 = false := by decide +kernel

theorem rejectsMissingClaimForPresentSymbol :
    (replaceFirst [offer0_0, { offer0_1 with outcome := .missing }, offer0_2, offer0_3]).check
      plan inventory = false := by decide +kernel

theorem rejectsCandidateForAbsentSymbol :
    ({ bundle with builds := build0 :: { build1 with rows := [offer1_0,
      { offer1_1 with outcome := .translated slice0_1.extent body0_1 }, offer1_2, offer1_3] }
      :: bundle.builds.drop 2 }).check plan inventory = false := by decide +kernel

private def forgedReceipt : OfferedRow :=
  { offer0_0 with
    receipt := { receipt0_0 with slice := some { slice0_0 with bytes := [0xb8, 0, 0, 0, 0, 0xc3] } }
    outcome := .translated slice0_0.extent (.straight [.move32 .eax 0]) }

theorem forgedReceiptChecksInIsolation :
    forgedReceipt.check build0.artifact = true := by decide +kernel

theorem rejectsForgedReceipt :
    (replaceFirst [forgedReceipt, offer0_1, offer0_2, offer0_3]).check plan inventory = false := by
  decide +kernel

private def wrongBranch : RegisterBody :=
  match body0_3 with
  | .cfg program => .cfg (program.map fun node =>
    if node.offset = 3 then { node with action := .branch .l 10 } else node)
  | .straight ops => .straight ops
  | .framed ops => .framed ops
  | .spilled rule => .spilled rule

theorem rejectsWrongBranchTarget :
    checkBody .registers slice0_3 wrongBranch = false := by decide +kernel

open Silmaril.Elf.Corpus.SqliteBufferLeaves

/-- Reuse the independent kernel ELF layout receipt with the bundle's accepted buffer row. -/
theorem get4_fromMappedElf {base exit : Word} {m : MState}
    (placement : Placement Og.file base) (loaded : RoLoaded Og.file base m.memory)
    (entered : BufferLeaf.Entry m (base + BitVec.ofNat 64 slice0_1.extent.address) exit) :
    BufferLeaf.Effect .get4 (base + BitVec.ofNat 64 slice0_1.extent.address) slice0_1.bytes m exit :=
  (show Silmaril.Elf.BufferLeaf.Verified Og.file Og.get4 .get4 from
    ⟨og_get4.layout, runtime0_1.1⟩).execute placement loaded entered

#print axioms Bundle.check_sound
#print axioms Bundle.row_checked
#print axioms syntactic
#print axioms runtime0_0
#print axioms runtime0_2
#print axioms runtime0_3
#print axioms get4_fromMappedElf

end SqliteLeafBundleChecks
