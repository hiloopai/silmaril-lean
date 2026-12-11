module

meta import Silmaril.Machine.X86.Paging.Walk.Defs
meta import Silmaril.Machine.X86.Paging.Access.Defs
import Silmaril.Machine.X86.Paging.Linear.Thms
import Silmaril.Machine.X86.Paging.Walk.Thms
import Silmaril.Machine.X86.Paging.Access.Thms

/-! Closed examples without a host memory image or data loads. -/

namespace Silmaril.Machine.X86.Paging

private def cpu : Profile := ⟨36, by decide, by decide, true, true⟩
private def pml4 : Table cpu := ⟨0x1000, by decide, by decide⟩
private def pml5 : Table cpu := ⟨0x5000, by decide, by decide⟩

/-- All unlisted reads are unavailable. Nonzero indices at every level
make a wrong shift, stride or descent visible. -/
private def snapshot : Read cpu := fun a =>
  match a.val with
  | 0x5008 => some 0x1007                 -- PML5[1]
  | 0x5808 => some 0x1007                 -- PML5[257]
  | 0x1010 => some 0x2007                 -- PML4[2]
  | 0x1810 => some 0x6007                 -- PML4[258]
  | 0x2018 => some 0x8000000000003005     -- PDPT[3], read-only and XD
  | 0x2020 => some 0x40000087             -- PDPT[4], 1 GiB
  | 0x6020 => some 0x80000087             -- other half, different frame
  | 0x3028 => some 0x4003                 -- PD[5], supervisor
  | 0x3030 => some 0x201087               -- PD[6], 2 MiB + PAT
  | 0x4038 => some 0x980000000000919F     -- PT[7], key 3, G, PAT, PCD, PWT, XD
  | 0x4040 => some 0xFFFFFFFFFFFFFFFE     -- PT[8], P=0
  | 0x3038 => some 0x2087                 -- PD[7], reserved bit 13
  | _ => none

private def four (r : UInt64) : Option (Translation cpu) := do
  let v ← VirtualAddress.Virt48.ofUInt64? r
  (walk4 snapshot pml4 v).toOption

private def five (r : UInt64) : Option (Translation cpu) := do
  let v ← VirtualAddress.Virt57.ofUInt64? r
  (walk5 snapshot pml5 v).toOption

private def summary (t : Translation cpu) : Size × Nat × Nat :=
  (t.size, t.physical.val, t.links.length)

#guard (four 0x0100C0A07ABC).map summary == some (.k4, 0x9ABC, 3)
#guard (four 0x0100C0D01234).map summary == some (.m2, 0x301234, 2)
#guard (four 0x010132103456).map summary == some (.g1, 0x72103456, 1)
#guard (five 0x00010100C0A07ABC).map summary == some (.k4, 0x9ABC, 4)
#guard (five 0x00010100C0D01234).map summary == some (.m2, 0x301234, 3)
#guard (five 0x0001010132103456).map summary == some (.g1, 0x72103456, 2)
#guard (four 0xFFFF810132103456).map summary == some (.g1, 0xB2103456, 1)
#guard (five 0xFF01810132103456).map summary == some (.g1, 0xB2103456, 2)
#guard (VirtualAddress.Virt48.ofUInt64? 0x00010100C0A07ABC).isNone
#guard (VirtualAddress.Virt57.ofUInt64? 0x01010100C0A07ABC).isNone

private def fault? (r : UInt64) : Option (Nat × Nat × Failure) := do
  let v ← VirtualAddress.Virt48.ofUInt64? r
  match walk4 snapshot pml4 v with
  | .error e => some (e.level, e.address.val, e.cause)
  | .ok _ => none

#guard fault? 0x0100C0A08ABC == some (0, 0x4040, .notPresent)
#guard fault? 0x0100C0A09ABC == some (0, 0x4048, .unavailable)
#guard fault? 0x0100C0E00000 == some (1, 0x3038, .reserved .padding)

private def small := four 0x0100C0A07ABC
private def large := four 0x0100C0D01234

#guard small.map Translation.rights == some ⟨false, false, false⟩
#guard small.map Translation.patIndex == some 7
#guard small.map (fun t => (t.attributes.globalPage, t.attributes.key)) == some (true, 3)
#guard large.map Translation.rights == some ⟨true, false, false⟩
#guard large.map Translation.patIndex == some 4
#guard (small.bind (Request.apply? ⟨.read, true, false⟩)).isNone
#guard (large.bind (Request.apply? ⟨.execute, false, false⟩)).isNone
#guard (large.bind (Request.apply? ⟨.write, true, false⟩)).isNone
#guard (large.bind (Request.apply? ⟨.write, false, true⟩)).isNone
#guard (large.bind (Request.apply? ⟨.write, false, false⟩)).map
  (fun t => t.attributes.dirty && t.flags.accessed && t.links.all Flags.accessed) == some true
#guard large.map (fun t => t.attributes.dirty || t.flags.accessed) == some false

-- A total snapshot and a separately constructed tree. The same
-- physical table may be visited at successively lower levels.
private def rwx : Flags := ⟨⟨true, true, true⟩, false, false, false⟩
private def repeated : (n : Nat) → Tree cpu n
  | 0 => fun _ => .page ⟨.k4, rfl, pml4, rwx, ⟨false, false, false, 0⟩⟩
  | n + 1 => fun _ => .link rwx (repeated n)

private def shared : Read cpu := fun _ => some 0x1007

private theorem shared_link (n : Nat) (h : n < 4) (a : Physical cpu) :
    Holds shared a (.table (n := n) rwx pml4) := by
  apply (fetch_iff _).mp
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | k + 4 => omega

private theorem shared_tree (n : Nat) (h : n ≤ 4) : Represents shared pml4 (repeated n) := by
  induction n with
  | zero => exact fun _ => .page ((fetch_iff _).mp rfl)
  | succ n ih => exact fun _ => .link (shared_link n (by omega) _) (ih (by omega))

example (m : Mode) : WellFormed shared m pml4 := ⟨_, shared_tree m.top (by cases m <;> decide)⟩

example (m : Mode) (v : m.Input) :
    (walk m shared pml4 v).toOption = addressMap m (repeated m.top) v :=
  (shared_tree m.top (by cases m <;> decide)).walk_addressMap v

end Silmaril.Machine.X86.Paging
