module

public import Silmaril.Process.Memory
public import Silmaril.Process.LPS.ELFImage
public import Silmaril.Process.LPS.Machines.ProcessMemory
public import Silmaril.Machine.Abi.Linux.Prot.Thms
public import Silmaril.Prelude.Permission.Thms

/-!
# Semantic permission bridges

This module relates the process, ELF, Linux and neutral three-bit permission views.
ELF flags retain arbitrary upper bits at their source.  The bridge projects only
`PF_R = 4`, `PF_W = 2` and `PF_X = 1`.  These permission meanings make no claim
about mapping, byte backing or hardware behavior.
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.Permissions

open Silmaril.Permission

/-- The neutral RWX meaning of process permissions. -/
def toRWX (p : Permissions) : RWX :=
  ⟨⟨(if p.read then 4 else 0) + (if p.write then 2 else 0) +
      (if p.execute then 1 else 0), by
        have hr : (if p.read then 4 else 0) ≤ 4 := by split <;> omega
        have hw : (if p.write then 2 else 0) ≤ 2 := by split <;> omega
        have hx : (if p.execute then 1 else 0) ≤ 1 := by split <;> omega
        omega⟩⟩

end Silmaril.Process.Permissions

namespace Silmaril.Permission.RWX

open Silmaril.Process

/-- Process permissions carrying the neutral RWX meaning. -/
def toPermissions (p : RWX) : Permissions :=
  ⟨p.read, p.write, p.execute⟩

def allows (p : RWX) : Access → Bool
  | .read => p.read
  | .write => p.write
  | .execute => p.execute

theorem toPermissions_toRWX (p : Permissions) : p.toRWX.toPermissions = p := by
  cases p with
  | mk read write execute =>
    cases read <;> cases write <;> cases execute <;> decide

theorem toRWX_toPermissions (p : RWX) : p.toPermissions.toRWX = p := by
  apply RWX.ext
  apply Fin.ext
  cases p with
  | mk bits =>
    cases bits with
    | mk n hn =>
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        revert hn
        decide

theorem allows_agrees (p : Permissions) (access : Access) :
    p.toRWX.allows access = p.allows access := by
  cases p with
  | mk read write execute =>
    cases read <;> cases write <;> cases execute <;> cases access <;> decide

theorem toPermissions_allows (p : RWX) (access : Access) :
    p.toPermissions.allows access = p.allows access := by
  cases access <;> rfl

end Silmaril.Permission.RWX

namespace Silmaril.Process.Permission.ELF

open Silmaril.Process
open Silmaril.Permission

/-- The permission meaning of arbitrary ELF flags, observed through LPS's string view. -/
def flagsToPermissions (flags : Nat) : Permissions :=
  ⟨(Silmaril.Process.LPS.ELFImage.permissions flags).contains 'r',
   (Silmaril.Process.LPS.ELFImage.permissions flags).contains 'w',
   (Silmaril.Process.LPS.ELFImage.permissions flags).contains 'x'⟩

/-- The neutral RWX meaning of arbitrary ELF flags, retaining only PF_R/W/X. -/
def flagsToRWX (flags : Nat) : RWX := (flagsToPermissions flags).toRWX

theorem flagsToRWX_toPermissions (flags : Nat) :
    (flagsToRWX flags).toPermissions = flagsToPermissions flags := by
  exact RWX.toPermissions_toRWX (flagsToPermissions flags)

theorem flagsToPermissions_agrees (flags : Nat) :
    flagsToPermissions flags =
      ⟨(Silmaril.Process.LPS.ELFImage.permissions flags).contains 'r',
       (Silmaril.Process.LPS.ELFImage.permissions flags).contains 'w',
       (Silmaril.Process.LPS.ELFImage.permissions flags).contains 'x'⟩ := by
  rfl

/-- LPS's arbitrary-Nat string projection equals the ELF PF_R/W/X arithmetic tests. -/
theorem flagsToPermissions_arithmetic (flags : Nat) :
    flagsToPermissions flags =
      ⟨decide (flags / 4 % 2 = 1), decide (flags / 2 % 2 = 1),
       decide (flags % 2 = 1)⟩ := by
  unfold flagsToPermissions Silmaril.Process.LPS.ELFImage.permissions
  split <;> split <;> split <;>
    simp_all

theorem flagsToPermissions_segment (file : Silmaril.Formats.ELF.Bytes)
    (header : Silmaril.Formats.ELF.ProgramHeader) :
    flagsToPermissions header.flags =
      Silmaril.Process.LPS.Machines.segmentPermissions
        (Silmaril.Process.LPS.ELFImage.segment file header) := by
  rw [flagsToPermissions_agrees]
  rfl

/-- The neutral ELF meaning agrees directly with the LPS segment permissions. -/
theorem flagsToRWX_segment (file : Silmaril.Formats.ELF.Bytes)
    (header : Silmaril.Formats.ELF.ProgramHeader) :
    (flagsToRWX header.flags).toPermissions =
      Silmaril.Process.LPS.Machines.segmentPermissions
        (Silmaril.Process.LPS.ELFImage.segment file header) := by
  rw [flagsToRWX_toPermissions, flagsToPermissions_segment]

end Silmaril.Process.Permission.ELF

namespace Silmaril.Process.Permission.Linux

open Silmaril.Permission
open Silmaril.Machine.Abi.Linux.Prot

/-- The neutral RWX meaning of a validated Linux base protection value.
Linux assigns read `1`, write `2` and execute `4`; the neutral mask uses
read `4`, write `2` and execute `1`. -/
def baseToRWX (value : Base) : RWX :=
  ⟨⟨(if value.val &&& 1 = 1 then 4 else 0) +
      (if value.val &&& 2 = 2 then 2 else 0) +
      (if value.val &&& 4 = 4 then 1 else 0), by
        have hr : (if value.val &&& 1 = 1 then 4 else 0) ≤ 4 := by split <;> omega
        have hw : (if value.val &&& 2 = 2 then 2 else 0) ≤ 2 := by split <;> omega
        have hx : (if value.val &&& 4 = 4 then 1 else 0) ≤ 1 := by split <;> omega
        omega⟩⟩

def rwxToBase (p : RWX) : Base :=
  ⟨(if p.read then 1 else 0) + (if p.write then 2 else 0) +
      (if p.execute then 4 else 0), by
        have hr : (if p.read then 1 else 0) ≤ 1 := by split <;> omega
        have hw : (if p.write then 2 else 0) ≤ 2 := by split <;> omega
        have hx : (if p.execute then 4 else 0) ≤ 4 := by split <;> omega
        omega⟩

theorem rwxToBase_baseToRWX (value : Base) :
    rwxToBase (baseToRWX value) = value := by
  apply Fin.ext
  cases value with
  | mk n hn =>
    have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      revert hn
      decide

theorem baseToRWX_rwxToBase (p : RWX) : baseToRWX (rwxToBase p) = p := by
  rw [← RWX.toRWX_toPermissions p]
  apply RWX.ext
  apply Fin.ext
  cases p with
  | mk bits =>
    cases bits with
    | mk n hn =>
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        revert hn
        decide

theorem baseToRWX_read (value : Base) :
    (baseToRWX value).read = decide (value.val &&& 1 = 1) := by
  cases value with
  | mk n hn =>
    have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      revert hn
      decide

theorem baseToRWX_write (value : Base) :
    (baseToRWX value).write = decide (value.val &&& 2 = 2) := by
  cases value with
  | mk n hn =>
    have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      revert hn
      decide

theorem baseToRWX_execute (value : Base) :
    (baseToRWX value).execute = decide (value.val &&& 4 = 4) := by
  cases value with
  | mk n hn =>
    have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      revert hn
      decide

theorem base_views_agree (name : BaseName) :
    (baseToRWX name.base).read = decide (name.nat &&& 1 = 1) ∧
    (baseToRWX name.base).write = decide (name.nat &&& 2 = 2) ∧
    (baseToRWX name.base).execute = decide (name.nat &&& 4 = 4) := by
  cases name <;> decide

/-- The meaning also agrees with the existing native and C views of a named base. -/
theorem base_named_views_agree (name : BaseName) :
    name.raw.toNat = name.nat ∧ name.cInt.unsigned = name.nat := by
  exact ⟨(base_views_coherent name).1, (base_views_coherent name).2.2⟩

end Silmaril.Process.Permission.Linux

namespace Silmaril.Process.Permission

open Silmaril.Process
open Silmaril.Permission

/-- The low ELF permission meanings agree with the LPS string projections. -/
theorem elf_segment_permissions_agree (file : Silmaril.Formats.ELF.Bytes)
    (header : Silmaril.Formats.ELF.ProgramHeader) :
    (ELF.flagsToPermissions header.flags).read =
        (Silmaril.Process.LPS.ELFImage.segment file header).readable ∧
    (ELF.flagsToPermissions header.flags).write =
        (Silmaril.Process.LPS.ELFImage.segment file header).writable ∧
    (ELF.flagsToPermissions header.flags).execute =
        (Silmaril.Process.LPS.ELFImage.segment file header).executable := by
  have h := ELF.flagsToPermissions_agrees header.flags
  rw [h]
  constructor
  · rfl
  · constructor <;> rfl
/-- Every process access observes the same neutral ELF and LPS permissions. -/
theorem elf_segment_allows_agree (file : Silmaril.Formats.ELF.Bytes)
    (header : Silmaril.Formats.ELF.ProgramHeader) (access : Access) :
    (ELF.flagsToRWX header.flags).allows access =
      (Silmaril.Process.LPS.Machines.segmentPermissions
        (Silmaril.Process.LPS.ELFImage.segment file header)).allows access := by
  rw [← Silmaril.Permission.RWX.toPermissions_allows,
    ELF.flagsToRWX_segment]

/-- Linux base fixtures cover all eight validated values. -/
theorem linux_base_fixtures :
    Linux.baseToRWX (⟨0, by decide⟩ : Silmaril.Machine.Abi.Linux.Prot.Base) = ⟨⟨0, by decide⟩⟩ ∧
    Linux.baseToRWX (⟨1, by decide⟩ : Silmaril.Machine.Abi.Linux.Prot.Base) = ⟨⟨4, by decide⟩⟩ ∧
    Linux.baseToRWX (⟨2, by decide⟩ : Silmaril.Machine.Abi.Linux.Prot.Base) = ⟨⟨2, by decide⟩⟩ ∧
    Linux.baseToRWX (⟨3, by decide⟩ : Silmaril.Machine.Abi.Linux.Prot.Base) = ⟨⟨6, by decide⟩⟩ ∧
    Linux.baseToRWX (⟨4, by decide⟩ : Silmaril.Machine.Abi.Linux.Prot.Base) = ⟨⟨1, by decide⟩⟩ ∧
    Linux.baseToRWX (⟨5, by decide⟩ : Silmaril.Machine.Abi.Linux.Prot.Base) = ⟨⟨5, by decide⟩⟩ ∧
    Linux.baseToRWX (⟨6, by decide⟩ : Silmaril.Machine.Abi.Linux.Prot.Base) = ⟨⟨3, by decide⟩⟩ ∧
    Linux.baseToRWX (⟨7, by decide⟩ : Silmaril.Machine.Abi.Linux.Prot.Base) = ⟨⟨7, by decide⟩⟩ := by decide

theorem encoding_fixtures :
    ELF.flagsToPermissions 4 = ⟨true, false, false⟩ ∧
    ELF.flagsToPermissions 1 = ⟨false, false, true⟩ ∧
    ELF.flagsToPermissions 2 = ⟨false, true, false⟩ ∧
    ELF.flagsToPermissions 0 = ⟨false, false, false⟩ := by
  rw [ELF.flagsToPermissions_arithmetic 4, ELF.flagsToPermissions_arithmetic 1,
    ELF.flagsToPermissions_arithmetic 2, ELF.flagsToPermissions_arithmetic 0]
  decide

theorem encoding_linux_fixtures :
    ELF.flagsToRWX 4 = Linux.baseToRWX Silmaril.Machine.Abi.Linux.Prot.PROT_READ ∧
    ELF.flagsToRWX 1 = Linux.baseToRWX Silmaril.Machine.Abi.Linux.Prot.PROT_EXEC ∧
    ELF.flagsToRWX 2 = Linux.baseToRWX Silmaril.Machine.Abi.Linux.Prot.PROT_WRITE ∧
    ELF.flagsToRWX 0 = Linux.baseToRWX Silmaril.Machine.Abi.Linux.Prot.PROT_NONE := by
  unfold ELF.flagsToRWX
  rw [ELF.flagsToPermissions_arithmetic 4, ELF.flagsToPermissions_arithmetic 1,
    ELF.flagsToPermissions_arithmetic 2, ELF.flagsToPermissions_arithmetic 0]
  decide


end Silmaril.Process.Permission
