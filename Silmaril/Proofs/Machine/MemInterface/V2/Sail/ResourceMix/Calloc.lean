module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc.Proofs

open Alloc

variable {T L : Type} {m : Bulk.Mask} (enabled : m.set = true) (g : Guard T L)
    (t : T) (h : Heap) (l : L) (b : Layout) (n : Nat)

private abbrev fresh := (Block.mk b n h.table.next).ref
private abbrev installed (zero : Bool) := h.install b n (contents h.bytes none n zero)

private theorem painted (cap : n ≤ b.capacity) :
    Bulk.paint (.constant (some 0)) b.base 0 n (installed h b n false).bytes =
      (installed h b n true).bytes := by
  funext x
  simp only [installed, Heap.install, overlay, contents, Bulk.paint, Bulk.Input.get, Nat.add_zero]
  split <;> split <;> simp_all <;> omega

private theorem commit_install (past : Past g (h, l)) :
    g.commit l h.table (installed h b n false).table := by
  intro r hr
  have ne : h.table.next ≠ r.generation := Nat.ne_of_gt (past r hr)
  simp [installed, Heap.install, Table.lookup, ne]

private theorem fill_ok (past : Past g (h, l)) (owned : g.owns t l = true)
    (fits : b.fits n) :
    let cmd := fill enabled (fresh h b n) n
    (port g cmd.1).spec t cmd.2.val (installed h b n false, l) =
      some (.ok b.base, (installed h b n true, l)) := by
  have free : g.reserved l (fresh h b n) = false := by
    simp only [Guard.reserved, List.any_eq_false]
    intro r hr
    have ne : r.generation ≠ h.table.next := Nat.ne_of_lt (past r hr)
    simp [fresh, Block.ref, ne]
  have chk : (installed h b n false).check (fresh h b n) .write n =
      .ok (Block.mk b n h.table.next) := by
    simp [installed, fresh, Heap.check, Heap.install, Table.lookup, Block.ref, Ref.permits,
      Nat.not_lt.mpr fits.2.2.1]
  apply (Bulk.spec_ok ..).mpr
  refine ⟨⟨?_, by simp [fill, Bulk.Op.source], by simp [fill], ?_⟩, rfl, ?_⟩
  · apply (Bulk.valid_iff ..).mpr
    change b.base < 2^64 ∧ b.base + n ≤ 2^64 ∧
      span g (installed h b n false, l) .write (some (fresh h b n)) b.base n = true
    unfold Layout.fits at fits
    refine ⟨by omega, by omega, ?_⟩
    simp [span, free, chk, show (fresh h b n).address = b.base from rfl]
    rfl
  · simp [port, owned]
  · change (installed h b n true, l) =
      ({ installed h b n false with
        bytes := Bulk.paint (.constant (some 0)) b.base 0 n (installed h b n false).bytes }, l)
    rw [painted h b n fits.2.2.1]
    rfl

private theorem replace_eq (owned : g.owns t l = true) (past : Past g (h, l)) :
    (let out := replace h none n b false
     if g.commit l h.table out.2.table then zeroFill enabled g t l n out else .blocked) =
      .done (replace h none n b true) := by
  have keep : g.commit l h.table h.table := fun _ _ => rfl
  by_cases z : n = 0
  · simp [replace, z, keep, zeroFill]
  by_cases room : h.table.room b n
  · simp only [replace, z, ↓reduceIte, Option.elim_none, room]
    rw [ite_eq_left (commit_install g h l b n past)]
    simp only [zeroFill, Bulk.loop_eq_spec, fill_ok enabled g t h l b n past owned room.1]
  · simp [replace, z, room, keep, zeroFill]

theorem lower_eq (p : Policy) (s : Heap × L) (c : Choice) (a : ArraySize)
    (owned : g.owns t s.2 = true) (past : Past g s) :
    lower enabled p g t s c a = .done (calloc p s.1 c a) := by
  unfold lower calloc
  simp only [owned, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rename_i small
    have exactSize : (BitVec.ofNat 64 (scaled a)).toNat = scaled a :=
      Nat.mod_eq_of_lt (Nat.lt_of_not_ge small)
    simp only [run, Alloc.step, Op.request, resize, exactSize]
    exact replace_eq enabled g t s.1 s.2 _ _ owned past

variable {B : Interface.{0, 0}} {G : Type}

theorem success_path (locks : Control.Handler B T G (Heap × L)) (p : Policy)
    (s : Heap × L) (c : Choice) (a : ArraySize) (r : Ref)
    (owned : g.owns t s.2 = true) (past : Past g s)
    (success : (calloc p s.1 c a).1 = .ok (some r)) :
    Institution.path (realize.obj (withBulk p g locks m)) (word B G enabled t (scaled a) r)
      s ((calloc p s.1 c a).2, s.2) := by
  have small : scaled a < 2^64 := by
    by_contra big
    rw [calloc, ite_eq_left (Nat.le_of_not_gt big)] at success
    cases success
  let n := scaled a
  let ch := p.select n c
  have exactSize : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt small
  have eq : calloc p s.1 c a = replace s.1 none n ch.layout true := by
    rw [calloc, ite_eq_right small.not_ge]
  rw [eq] at success ⊢
  obtain ⟨room, rfl, out⟩ := replace_success success
  change s.1.table.room ch.layout n at room
  rw [out]
  have run : Alloc.step s.1 ch (.malloc64 (BitVec.ofNat 64 n)) =
      (.ok (some (fresh s.1 ch.layout n)), installed s.1 ch.layout n false) := by
    simp [Alloc.step, resize, exactSize, replace, room, Nat.ne_of_gt room.1.2.1]
  refine ⟨(installed s.1 ch.layout n false, s.2), ?_, _, ?_, rfl⟩
  · refine ⟨owned, commit_install g s.1 s.2 ch.layout n past, ⟨True.intro, rfl, ch, ?_, ?_, ?_⟩, rfl⟩
    · change p.Allows (BitVec.ofNat 64 n).toNat ch
      rw [exactSize]
      exact select_allows p n c
    · exact (congrArg Prod.fst run).symm
    · exact (congrArg Prod.snd run).symm
  · exact ⟨rfl, fill_ok enabled g t s.1 s.2 ch.layout n past owned room.1⟩

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc.Proofs
