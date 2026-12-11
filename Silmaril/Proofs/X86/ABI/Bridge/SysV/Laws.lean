module

public import Silmaril.X86.ABI.Bridge.Thms
public import Silmaril.X86.ABI.SysV.Contract.Thms
public import Silmaril.X86.ABI.Bridge.SysV.Defs

public section
namespace Silmaril.Proofs.X86.ABI.Bridge.SysV

open Silmaril.X86.ABI
open Silmaril.X86.ABI.SysV
open Silmaril.X86.ABI.SysV.Contract (registerSlice Cell width)
open Silmaril.X86.ABI.SysV.Bridge
open Silmaril.Machine.SystemV.Abi (Location)
open Silmaril.Machine.SystemV.Abi.Ffi (bytesOfNat locationBytes State)

private theorem bytes_cons (v off n : Nat) :
    bytesOfNat v off (n + 1) =
      UInt8.ofNat (v / 2 ^ (8 * off)) :: bytesOfNat v (off + 1) n := by
  simp only [bytesOfNat, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  simp [Function.comp_def, Nat.add_comm, Nat.add_left_comm]

private theorem digits (v off n : Nat) :
    (bytesOfNat v off n).foldr (fun b x => b.toNat + 256 * x) 0 =
      v / 2 ^ (8 * off) % 2 ^ (8 * n) := by
  induction n generalizing off with
  | zero => simp [bytesOfNat, Nat.mod_one]
  | succ n ih =>
    rw [bytes_cons, List.foldr_cons, ih]
    have scale (j : Nat) : 2 ^ (8 * (j + 1)) = 2 ^ (8 * j) * 256 := by
      rw [Nat.mul_add, Nat.pow_add]
    rw [scale off, scale n, ← Nat.div_div_eq_div_mul]
    have h := Nat.mod_add_div (v / 2 ^ (8 * off) % (2 ^ (8 * n) * 256)) 256
    simpa [Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self] using h

theorem read_slice (st : State) (loc : Location) (off count : Nat) (b : RegRange width)
    (ok : registerSlice loc count = some b) :
    readState st ⟨off, count, .register loc⟩ = some
      (bank.slice b (Silmaril.X86.Registers.read pool st) (bank.key b.reg _).property).toNat := by
  cases loc <;> simp only [registerSlice, RegRange.mk?, Span.mk?] at ok
  all_goals split at ok <;> simp only [Option.map_some, Option.map_none, Option.some.injEq,
    reduceCtorEq] at ok
  all_goals subst b
  all_goals simp [readState, locationBytes, digits, Bank.slice, Bank.name, key, bank,
    Silmaril.X86.Registers.read, Nat.shiftRight_eq_div_pow]
  all_goals
    refine ⟨?_, rfl⟩
    rename_i h
    simp only [width] at h
    first | omega | split at h <;> omega

theorem storage_read (st : State) (t : Ty) (rs : List Range)
    (hc : (SysV.Contract.slices rs).registers.complete = true) (r : Range) (hr : r ∈ rs) :
    (storage t rs st).read r = readState st r := by
  obtain ⟨off, count, source⟩ := r
  cases source with
  | memory addr => rfl
  | register loc =>
    have ok := (SysV.Contract.register_complete rs).mp hc _ hr
    cases he : registerSlice loc count with
    | none => simp [SysV.Contract.slice, he, Ranges.ofOption, Ranges.unknown] at ok
    | some b =>
      have hm := (SysV.Contract.register_known rs b).mpr ⟨_, hr, loc, rfl, he⟩
      rw [read_slice st loc off count b he]
      simp [Storage.read, he, bank.member _ b hm]
      rfl

end Silmaril.Proofs.X86.ABI.Bridge.SysV
