module

public import Silmaril.Machine.BPF.Linux.Defs
import Silmaril.Proofs.Machine.BPF.Linux.Wire
import Silmaril.Machine.BPF.ISA.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.Linux
open Silmaril.Machine.BPF
open Silmaril.Machine.BPF.Linux
open Silmaril.Machine.BPF.ISA (Off Byte Imm)
open Silmaril.Machine.BPF.ISA.Extended (Features KfuncId Profile)
open Silmaril.Machine.BPF.Extended (Word State Config Driver Oracle)
variable {H K σ : Type}

theorem fetch_embed (p : Extended.Program H K) (pc : Int) :
    fetch (embed p) pc = (Extended.fetch p pc).map Insn.base := by
  induction p generalizing pc with
  | nil => rfl
  | cons i p ih =>
    change fetch (.base i :: embed p) pc = _
    simp only [fetch, Extended.fetch, Insn.slots]
    split
    · rfl
    · by_cases h : pc < i.slots <;> simp [h, ih]

theorem step_embed (cfg : Config) (plat : Platform) (p : Extended.Program H K)
    (choose : Oracle H K σ) (s : State σ) (b : Budget) :
    (step cfg plat (embed p) choose s b).result = .ok (Extended.step cfg p choose s) := by
  unfold step Extended.step Extended.dispatch
  rw [fetch_embed]
  cases Extended.fetch p s.pc with
  | none => rfl
  | some i => cases i <;> rfl

theorem run_embed (cfg : Config) (plat : Platform) (p : Extended.Program H K)
    (d : Driver H K σ) (n : Nat) (s : State σ) (b : Budget) :
    (run cfg plat (embed p) d n s b).result = .ok (Extended.run cfg p d n s) := by
  induction n generalizing d s b with
  | zero => rfl
  | succ n ih =>
    simp only [run, Extended.run, step_embed]
    cases Extended.step cfg p (d 0) s with
    | stop => rfl
    | next => exact ih _ _ _

private theorem base_wellFormed (profile : Profile) (f : Features) (i : ISA.Extended.Concrete)
    (ok : ISA.Extended.wellFormed profile f i) : ISA.Extended.wellFormed .linux618 f i := by
  cases profile with
  | linux618 => exact ok
  | rfc9669 =>
    cases i with
    | kfunc id =>
      simp only [ISA.Extended.wellFormed, ISA.Extended.valid, Bool.and_eq_true, beq_iff_eq] at ok
      simp [ISA.Extended.wellFormed, ISA.Extended.valid, ok.1, ok.2]
    | _ => exact ok

theorem runBytes_base (cfg : Config) (plat : Platform) (profile : Profile) (f : Features)
    (bs : List Byte) (d : Driver Imm KfuncId σ) (n : Nat) (s : State σ) (b : Budget)
    (p : List ISA.Extended.Concrete) (ok : ISA.Extended.fromBytes cfg.host profile f bs = some p) :
    (runBytes cfg plat f bs d n s b).result = .ok (Extended.runBytes cfg profile f bs d n s) := by
  obtain ⟨wf, enc⟩ := (ISA.Extended.fromBytes_iff ..).mp ok
  have valid : p.all (ISA.Extended.wellFormed .linux618 f) :=
    List.all_eq_true.mpr fun i hi => base_wellFormed profile f i (List.all_eq_true.mp wf i hi)
  have mixed := (fromBytes_embed cfg.host f bs p).mpr
    ((ISA.Extended.fromBytes_iff ..).mpr ⟨valid, enc⟩)
  simp only [runBytes, Extended.runBytes, mixed, ok, run_embed]

theorem cast_low (a : Arena) (dir : Direction) (x : Word) :
    (a.cast dir x).setWidth 32 = x.setWidth 32 := by
  simp only [Arena.cast]
  split
  · simp
  · exact BitVec.setWidth_append_eq_right

theorem branch_count (visits : List (Int × Off)) (b : Budget) :
    visits.foldl (fun t v => (branch v.1 v.2 t).2) b =
      { b with remaining := b.remaining - (visits.filter fun v => v.2 != 0).length } := by
  induction visits generalizing b with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih]
    by_cases zero : v.2 = 0#16
    · simp [branch, zero]
    · by_cases empty : b.remaining = 0 <;>
        simp [branch, zero, empty, Nat.sub_sub, Nat.add_comm]

end Silmaril.Proofs.Machine.BPF.Linux
