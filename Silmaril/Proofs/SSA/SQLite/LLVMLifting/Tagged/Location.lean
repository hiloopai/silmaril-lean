module

public import Silmaril.SSA.SQLite.LLVMLifting.Tagged.Defs

public section

namespace Silmaril.Proofs.SSA.SQLite.LLVMLifting.Tagged

open Silmaril.SSA.SQLite.CallsABI
open Silmaril.SSA.SimpleProfiles (Span byteCount)
open Silmaril.SSA.SQLite.LLVMLifting

theorem ready_of_within {Id : Type} {x : Nominal.Location Id} {live : Id → Option Nominal.Block}
    {block : Nominal.Block} {obj : Nominal.Extent} {align : Alignment} {off : Nat}
    (tag : String) (t : Silmaril.SSA.SQLite.CallsABI.Ty)
    (within : x.within live block obj) (small : off < 2^63) (fits : off + byteCount t ≤ obj.size)
    (baseAlign : align.bytes ∣ obj.align) (offAlign : align.bytes ∣ off) :
    Ready ⟨block.base, block.size⟩ t (x.pointer block tag).bits off align := by
  obtain ⟨_, nonzero, limit, contained, aligned⟩ := within
  have positive : 0 < byteCount t := by cases t <;> decide
  have index : x.address block + off < 2^64 := by
    unfold Nominal.Location.address
    omega
  have addr : ((x.pointer block tag).bits : BitVec 64).toNat = x.address block := by
    change (BitVec.ofNat 64 (x.address block)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have modulus : (x.address block + off) % align.bytes = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans baseAlign aligned) offAlign)
  unfold Ready Inbounds Fits Span.covers
  erw [addr]
  dsimp only [Nominal.Location.address] at *
  omega

end Silmaril.Proofs.SSA.SQLite.LLVMLifting.Tagged
