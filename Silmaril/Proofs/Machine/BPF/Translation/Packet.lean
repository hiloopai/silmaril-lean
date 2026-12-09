module

public import Silmaril.Machine.BPF.Translation.Profile
public import Silmaril.Proofs.Machine.BPF.Translation.Scratch

public section
namespace Silmaril.Proofs.Machine.BPF.Translation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Translation
open Silmaril.Machine.BPF.Extended

-- Explicit equations avoid generating a second set of named recursion
-- equations in a proof closure that also includes Classic.Thms.
private theorem read_zero (e : Classic.Env) (i : Int) (acc : ISA.Imm) :
    Classic.readBE e i acc 0 = some acc := rfl

private theorem read_next (e : Classic.Env) (i : Int) (acc : ISA.Imm) (n : Nat)
    (hi : i ≥ 0) :
    Classic.readBE e i acc (n + 1) =
      e.packet[i.toNat]?.bind (fun b => Classic.readBE e (i + 1)
        ((acc <<< 8) ||| b.setWidth 32) n) := by
  change (if i ≥ 0 then e.packet[i.toNat]? else _).bind _ = _
  rw [ite_eq_left hi]

private theorem read_succ (e : Classic.Env) (i n : Nat) (acc : ISA.Imm) :
    Classic.readBE e ↑i acc (n + 1) =
      e.packet[i]?.bind (fun b => Classic.readBE e ↑(i + 1)
        ((acc <<< 8) ||| b.setWidth 32) n) := by
  rw [read_next _ _ _ _ (by omega)]
  simp

private theorem read_agree (e : Classic.Env) (size : ISA.SmallSize) (k : Nat) :
    readWord .big (bytes (small size)) (fun i => e.packet.toList[k+i]?) =
      (Classic.readBE e ↑k 0 (Classic.width size)).map widen := by
  cases size <;>
    simp only [Classic.width, small, bytes, read_succ, readWord,
      show List.range 1 = [0] from rfl, show List.range 2 = [0,1] from rfl,
      show List.range 4 = [0,1,2,3] from rfl, List.foldlM_cons, List.foldlM_nil,
      Array.getElem?_toList, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
  all_goals cases e.packet[k]? <;> simp [lane, read_zero, widen]

  all_goals cases e.packet[k+1]? <;> simp [widen]
  case w.some.some =>
    cases e.packet[k+2]? <;> simp
    cases e.packet[k+3]? <;> simp [widen]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    grind
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  grind

private theorem read_past (e : Classic.Env) (i : Int) (hi : i ≥ e.packet.size)
    (size : ISA.SmallSize) : Classic.readBE e i 0 (Classic.width size) = none := by
  have h : e.packet[i.toNat]? = none := by simp [show i.toNat ≥ e.packet.size by omega]
  cases size <;> simp [Classic.width, read_next, show i ≥ 0 by omega, h]

theorem packet_agree (e : Classic.Env) (size : ISA.SmallSize) (k : ISA.Imm)
    (h : k.toInt ≥ 0 ∨ Flat e) :
    (if k.toInt < 0 then none else
      readWord .big (bytes (small size)) (fun i => e.packet.toList[k.toNat + i]?)) =
      ((Classic.resolveOffset e k).bind (fun i => Classic.readBE e i 0 (Classic.width size))).map
        widen := by
  by_cases hn : k.toInt < 0
  · obtain ⟨hnet, hmac⟩ := h.resolve_left (by omega)
    simp only [hn, ↓reduceIte, Classic.resolveOffset, show ¬ k.toInt ≥ 0 by omega, hmac]
    split
    · rw [Option.bind_some, read_past _ _ (by omega)]
      rfl
    · simp
  · have eq : k.toInt = ↑k.toNat := by
      have := k.isLt
      rw [BitVec.toInt_eq_toNat_cond] at hn ⊢
      split <;> omega
    simp only [hn, ↓reduceIte, read_agree, Classic.resolveOffset, show k.toInt ≥ 0 by omega,
      Option.bind_some]
    rw [eq]

end Silmaril.Proofs.Machine.BPF.Translation
