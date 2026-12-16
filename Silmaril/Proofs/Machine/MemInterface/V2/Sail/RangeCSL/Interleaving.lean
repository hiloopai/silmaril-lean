module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Interleaving.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Interleaving.Proofs

open Silmaril.SSA.RangeCSL _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso V2.X86 V2.X86.Bridge

variable {T : Type} {t : T} {c : Bulk.Call} {h f w : Owned} {s u v : Mem}

theorem trans (a : Same h s u) (b : Same h u v) : Same h s v := by
  exact fun x hx => (a x hx).trans (b x hx)

theorem other_call {S : Type} {s u : S} (p : Bulk.Port T S (Option Byte)) (j : Join h f w)
    (o : OwnsCall f c) (run : p.spec t c s = some (.ok c.dst, u)) :
    Same h (p.view s) (p.view u) := by
  obtain ⟨_, _, rfl⟩ := (Bulk.spec_ok _ _ _ _ _ _).mp run
  rw [p.readback]
  intro x hx
  have out : ¬ In c.dst c.count x := by
    intro hd
    obtain ⟨_, eq⟩ := o.dst x hd
    exact hx (exclusive (join_comm j) eq).1
  exact (Bulk.outside _ _ _ _ _ (by unfold In at out; omega)).symm

theorem one {i : Nat} {s' u' : Mem} (o : OwnsCall h c) (bound : ∀ x,
    c.op.source = some x → x+c.count ≤ 2^64) (hi : i < c.count)
    (before : Same h s s') (clean : Bulk.SC.iteration t c.dst c.op i s u)
    (other : iteration t c h i s' u') : Same h u u' := by
  obtain ⟨b, read, store⟩ := clean
  obtain ⟨a, z, b', e, read', k, store'⟩ := other
  have sa := trans before e
  have eq : b = b' := by
    cases src : c.op.source with
    | none =>
      cases op : c.op <;> simp [Bulk.Op.source, op] at src
      simp only [op, Bulk.Op.source, Bulk.Op.input, Bulk.Input.get] at read read'
      exact Option.some.inj (read.symm.trans read')
    | some x =>
      simp only [src] at read read'
      have lim := bound x src
      have addr : (BitVec.ofNat 64 (x+i)).toNat = x+i := Nat.mod_eq_of_lt (by omega)
      obtain ⟨_, hb⟩ := o.src x src (x+i) (by unfold In; omega)
      have val := sa (x+i) (by simp [hb])
      have sameRead : readMem s (BitVec.ofNat 64 (x+i)).toNat 1 =
          readMem a (BitVec.ofNat 64 (x+i)).toNat 1 := by simp [addr, readMem, val]
      have bytes := read.2.2.2.symm.trans (sameRead.trans read'.2.2.2)
      simpa [readResultToBytes] using bytes
  subst b'
  intro x hx
  rw [store.2.2.2, store'.2.2.2]
  unfold writeMem
  rw [trans sa k x hx]

theorem compare_runs (o : OwnsCall h c) (bound : ∀ x,
    c.op.source = some x → x+c.count ≤ 2^64)
    (clean : Bulk.SC.execution t c s u) (other : execution t c h s v) :
    Same h u v := by
  let back := (c.op.input some).backward c.dst
  have aux : ∀ n k, k+n ≤ c.count → ∀ a b,
      Bulk.Chain (Bulk.SC.iteration t c.dst c.op) back k n s a →
      Bulk.Chain (iteration t c h) back k n s b → Same h a b := by
    intro n
    induction n with
    | zero => rintro k _ a b rfl rfl; exact fun _ _ => rfl
    | succ n ih =>
      rintro k lim a b ⟨a', steps, last⟩ ⟨b', steps', last'⟩
      have prev := ih _ (by split <;> omega) _ _ steps steps'
      exact one o bound (by split <;> omega) prev last last'
  obtain ⟨z, run, tail⟩ := other
  exact trans (aux c.count 0 (by omega) u z clean run) tail

theorem include_clean (clean : Bulk.SC.execution t c s u) (tail : Same h u v) :
    execution t c h s v := by
  let back := (c.op.input some).backward c.dst
  have aux : ∀ n k a, Bulk.Chain (Bulk.SC.iteration t c.dst c.op) back k n s a →
      Bulk.Chain (iteration t c h) back k n s a := by
    intro n
    induction n with
    | zero => exact fun _ _ e => e
    | succ n ih =>
      rintro k a ⟨z, steps, b, read, store⟩
      exact ⟨z, ih _ _ steps, z, z, b, fun _ _ => rfl, read, fun _ _ => rfl, store⟩
  exact ⟨u, aux c.count 0 u clean, tail⟩

theorem execution_iff (policy : T → Mem → Bulk.Policy) (t : T)
    (ok : Bulk.Allowed (Bulk.SC.checked (policy t s) s) c)
    (o : OwnsCall h c) (hv : Agrees h s) :
    execution t c h s u ↔ Agrees (after some c h) u := by
  obtain ⟨run, _, post⟩ := sc_rule policy t s ok o (join_emp h) hv
  have clean := (run _).mpr rfl
  have dom (x : Nat) : (after some c h).get x = none ↔ h.get x = none := by
    have eq := permissions_unchanged some o x
    cases ha : (after some c h).get x <;> cases hb : h.get x <;> simp [ha, hb] at eq ⊢
  constructor
  · intro r
    have bound (x : Nat) (hs : c.op.source = some x) : x+c.count ≤ 2^64 :=
      le_trans ((Bulk.valid_iff ..).mp (ok.src x hs)).2.1 (min_le_right _ _)
    have same := compare_runs o bound clean r
    intro x b hb
    exact (post x b hb).trans (same x (fun e => by rw [(dom x).mpr e] at hb; cases hb))
  · intro a
    apply include_clean clean
    intro x hx
    cases e : (after some c h).get x with
    | none => exact (hx ((dom x).mp e)).elim
    | some b => exact (post x b e).symm.trans (a x b e)

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Interleaving.Proofs
