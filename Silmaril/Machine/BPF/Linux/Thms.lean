module

public import Silmaril.Machine.BPF.Linux.Defs
import Silmaril.Machine.BPF.ISA.Thms
import Silmaril.Proofs.Machine.BPF.Linux.Wire
import Silmaril.Proofs.Machine.BPF.Linux.Execution

/-! Exact decoding, preservation of base execution, and the platform contracts. -/

public section
namespace Silmaril.Machine.BPF.Linux
open ISA (Size Reg Off Byte Imm Endian)
open ISA.Extended (Raw Features KfuncId Profile)
open Extended (Word State Config Driver Oracle)
variable {H K σ : Type}

theorem base_rejects_extra (p : Profile) (f : Features) (i : Extra) :
    ISA.Extended.decode p f [i.encode] = none :=
  Proofs.Machine.BPF.Linux.base_rejects_extra p f i

theorem encode_length (i : Concrete) : (encode i).length = i.slots := by
  cases i with
  | base j => exact ISA.Extended.encode_length j
  | extra _ => rfl

theorem decode_iff (f : Features) (rs : List Raw) (i : Concrete) :
    decode f rs = some i ↔ wellFormed f i ∧ encode i = rs :=
  Proofs.Machine.BPF.Linux.decode_iff f rs i

theorem decodeProgram_iff (f : Features) (rs : List Raw) (p : List Concrete) :
    decodeProgram f rs = some p ↔ p.all (wellFormed f) ∧ encodeProgram p = rs :=
  Proofs.Machine.BPF.Linux.decodeProgram_iff f rs p

theorem fromBytes_iff (e : Endian) (f : Features) (bs : List Byte) (p : List Concrete) :
    fromBytes e f bs = some p ↔ p.all (wellFormed f) ∧ toBytes e p = bs :=
  Proofs.Machine.BPF.Linux.fromBytes_iff e f bs p

theorem fromBytes_embed (e : Endian) (f : Features) (bs : List Byte) (p : List ISA.Extended.Concrete) :
    fromBytes e f bs = some (embed p) ↔ ISA.Extended.fromBytes e .linux618 f bs = some p :=
  Proofs.Machine.BPF.Linux.fromBytes_embed e f bs p

theorem fetch_embed (p : Extended.Program H K) (pc : Int) :
    fetch (embed p) pc = (Extended.fetch p pc).map Insn.base :=
  Proofs.Machine.BPF.Linux.fetch_embed p pc

theorem step_embed (cfg : Config) (plat : Platform) (p : Extended.Program H K)
    (choose : Oracle H K σ) (s : State σ) (b : Budget) :
    (step cfg plat (embed p) choose s b).result = .ok (Extended.step cfg p choose s) :=
  Proofs.Machine.BPF.Linux.step_embed cfg plat p choose s b

/-- Erasing only the private budget preserves the entire Extended result. -/
theorem run_embed (cfg : Config) (plat : Platform) (p : Extended.Program H K)
    (d : Driver H K σ) (n : Nat) (s : State σ) (b : Budget) :
    (run cfg plat (embed p) d n s b).result = .ok (Extended.run cfg p d n s) :=
  Proofs.Machine.BPF.Linux.run_embed cfg plat p d n s b

/-- Any bytes accepted by either ISA profile execute unchanged. -/
theorem runBytes_base (cfg : Config) (plat : Platform) (profile : Profile) (f : Features)
    (bs : List Byte) (d : Driver Imm KfuncId σ) (n : Nat) (s : State σ) (b : Budget)
    (p : List ISA.Extended.Concrete) (ok : ISA.Extended.fromBytes cfg.host profile f bs = some p) :
    (runBytes cfg plat f bs d n s b).result = .ok (Extended.runBytes cfg profile f bs d n s) :=
  Proofs.Machine.BPF.Linux.runBytes_base cfg plat profile f bs d n s b p ok

theorem cast_low (a : Arena) (dir : Direction) (x : Word) :
    (a.cast dir x).setWidth 32 = x.setWidth 32 :=
  Proofs.Machine.BPF.Linux.cast_low a dir x

/-- For visits in a single frame, the counter saturates at zero. Saved callers are unchanged. -/
theorem branch_count (visits : List (Int × Off)) (b : Budget) :
    visits.foldl (fun t v => (branch v.1 v.2 t).2) b =
      { b with remaining := b.remaining - (visits.filter fun v => v.2 != 0).length } :=
  Proofs.Machine.BPF.Linux.branch_count visits b

theorem branch_live (pc : Int) (off : Off) (b : Budget)
    (jump : off ≠ 0) (live : b.remaining ≠ 0) :
    branch pc off b = (pc + 1, { b with remaining := b.remaining - 1 }) := by
  rw [branch, ite_eq_right jump, ite_eq_right live]

theorem branch_empty (pc : Int) (off : Off) (b : Budget) (empty : b.remaining = 0) :
    branch pc off b = (pc + 1 + off.toInt, b) := by
  by_cases h : off = 0#16 <;> simp [branch, h, empty]

theorem restore_caller (b : Budget) (depth left : Nat) :
    ({ b.sync depth (depth + 1) with remaining := left } : Budget).sync (depth + 1) depth = b := by
  simp [Budget.sync, Nat.not_lt_of_ge (Nat.le_succ depth)]

/-- The two casts cancel on zero-extended arena values. -/
theorem cast_roundtrip (a : Arena) (lo : Imm) :
    a.cast .toArena (a.cast .toUser (lo.setWidth 64)) = lo.setWidth 64 := by
  rw [Arena.cast]
  simp [cast_low]

theorem cast_null (a : Arena) (dir : Direction) : a.cast dir 0 = 0 := by
  simp [Arena.cast]

theorem acquire_eq (cfg : Config) (plat : Platform) (z : Size) (dst base : Reg) (off : Off)
    (s : State σ) (b : Budget) (ok : z ≠ .dw ∨ plat.long64) :
    extraStep cfg plat (.acquire z dst base off) s b =
      ⟨.ok (Extended.coreStep { cfg with aligned := true } (.load z dst base off) s), b⟩ := by
  rcases ok with h | h <;> simp [extraStep, h]

theorem release_eq (cfg : Config) (plat : Platform) (z : Size) (base src : Reg) (off : Off)
    (s : State σ) (b : Budget) (ok : z ≠ .dw ∨ plat.long64) :
    extraStep cfg plat (.release z base src off) s b =
      ⟨.ok (Extended.coreStep { cfg with aligned := true } (.store z base off (.reg src)) s), b⟩ := by
  rcases ok with h | h <;> simp [extraStep, h]

theorem runBytes_encode (cfg : Config) (plat : Platform) (f : Features) (p : List Concrete)
    (d : Driver Imm KfuncId σ) (n : Nat) (s : State σ) (b : Budget) (ok : p.all (wellFormed f)) :
    runBytes cfg plat f (toBytes cfg.host p) d n s b = run cfg plat p d n s b := by
  rw [runBytes, (fromBytes_iff cfg.host f _ p).mpr ⟨ok, rfl⟩]

end Silmaril.Machine.BPF.Linux
