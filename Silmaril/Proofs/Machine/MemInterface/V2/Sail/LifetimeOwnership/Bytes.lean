module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {l : Ledger} {m n : Mem} {c : Cell} {b : Byte} {t : Nat}

theorem one (m : Mem) (a : Nat) (b : Byte) (x : Nat) :
    writeMem m a [b] x = if x = a then some b else m x := by
  by_cases h : x = a
  · subst x; simp [writeMem, entryByte]
  · have miss := (RA.entry_none a [b] x).mpr (by unfold RA.InSpan; simp; omega)
    simp [writeMem, miss, h]

theorem store (ok : c.addr ∉ l.retired) :
    (l.heap (writeMem m c.addr [b])).bytes = writeMem (l.heap m).bytes c.addr [b] := by
  funext x
  by_cases h : x = c.addr <;> simp [Ledger.heap, one, h, ok]

theorem load {v : Mem} (st : SCStep m (.load t c.addr [b]) v) :
    m c.addr = some b ∧ v = m := by
  cases st with
  | load _ _ _ h => cases hx : m c.addr <;> simp_all [readMem]

theorem check {h : Alloc.Heap} (hl : h.table.lookup c.ticket = some c.block) (mode : Alloc.Mode)
    (k : Nat) (hk : k ≤ 1) : h.check c.ticket mode k = .ok c.block := by
  unfold Alloc.Heap.check
  rw [hl]
  cases mode <;> simp [Cell.ticket, Cell.block, Alloc.Block.ref, Alloc.Ref.permits, hk]

theorem installed (l : Ledger) (t : Nat) (c : Cell) (b : Byte) :
    (l.next (.alloc t c b)).table.lookup c.ticket = some c.block := by
  simp [Ledger.next, Alloc.Table.lookup, Cell.ticket, Alloc.Block.ref]

private theorem malloc (h : Alloc.Heap) (ok : h.table.room c.block.toLayout 1)
    (gen : c.gen = h.table.next) :
    Alloc.run .generic h c.choice (.malloc64 1) =
      (.ok (some c.ticket), h.install c.block.toLayout 1 (Alloc.contents h.bytes none 1 false)) := by
  have allow : Alloc.Policy.generic.Allows 1 c.choice := by
    simp [Alloc.Policy.Allows, Alloc.Policy.generic, Cell.choice, Alloc.SizeRule.rank]
  change Alloc.replace h none 1 (Alloc.Policy.generic.select 1 c.choice).layout false = _
  rw [Alloc.Policy.select, ite_eq_left allow]
  simp only [Cell.choice, Alloc.replace, Option.elim_none, Nat.one_ne_zero, ↓reduceIte]
  simp [Cell.ticket, Cell.block, gen]
  exact ok

private theorem initialized (ok : l.admits (.alloc t c b)) :
    Calls (l.heap m) (.alloc t c b) ((l.next (.alloc t c b)).heap (writeMem m c.addr [b])) := by
  obtain ⟨fresh, gen, room⟩ := ok
  let h := l.heap m
  let u := h.install c.block.toLayout 1 (Alloc.contents h.bytes none 1 false)
  have table : u.table = (l.next (.alloc t c b)).table := by
    simp [u, h, Ledger.heap, Alloc.Heap.install, Ledger.next, Cell.block, gen]
  have valid : u.table.lookup c.ticket = some c.block := by rw [table, installed]
  refine ⟨u, malloc h room gen, ?_⟩
  rw [Alloc.access, check valid .write 1 (by decide)]
  change ((Except.ok () : Except Alloc.Fault Unit), Alloc.Heap.mk (writeMem u.bytes c.addr [b]) u.table) = _
  rw [table]
  congr 2
  funext x
  by_cases he : x = c.addr
  · subst x; simp [Ledger.next, fresh, one]
  · have off : x < c.block.base ∨ c.block.base + c.block.capacity ≤ x := by simp [Cell.block]; omega
    simp [one, he, u, Alloc.Heap.install, Alloc.overlay_frame _ _ _ x off, h, Ledger.heap, Ledger.next]

theorem cleared (l : Ledger) (m : Mem) (t : Nat) (c : Cell) :
    (l.next (.free t c)).heap (writeMem m c.addr [0]) = (l.heap m).retire c.block := by
  unfold Ledger.heap Alloc.Heap.retire
  congr 1
  funext x
  by_cases he : x = c.addr
  · subst x; simp [Ledger.next, Alloc.overlay, Cell.block]
  · have off : x < c.block.base ∨ c.block.base + c.block.capacity ≤ x := by simp [Cell.block]; omega
    simp [one, he, Ledger.next, Alloc.overlay_frame _ _ _ x off]

theorem calls {e : Event} (ok : l.admits e) (sc : Protocol.step m e.action n) :
    Calls (l.heap m) e ((l.next e).heap n) := by
  cases e with
  | alloc t c b => cases sc; exact initialized ok
  | sync t op => exact congrArg l.heap sc
  | free t c =>
    cases sc
    rw [cleared]
    change Alloc.release (l.heap m) (some c.ticket) = _
    rw [Alloc.release, check (h := l.heap m) ok.2 .release 0 (by decide)]
  | read t c b =>
    obtain ⟨h, rfl⟩ := load sc
    change Alloc.access .ub (l.heap n) 0 (.load (some c.ticket)) = _
    rw [Alloc.access, check (h := l.heap n) ok.2 .read 1 (by decide)]
    simp [Ledger.heap, Cell.ticket, Cell.block, Alloc.Block.ref, Alloc.Ref.address, ok.1, h, Ledger.next]
    rfl
  | write t c b =>
    cases sc
    change Alloc.access .ub (l.heap m) 0 (.store (some c.ticket) b) = _
    rw [Alloc.access, check (h := l.heap m) ok.2 .write 1 (by decide)]
    change (Except.ok () (ε := Alloc.Fault), Alloc.Heap.mk (writeMem (l.heap m).bytes c.addr [b]) l.table) = _
    rw [← store ok.1]
    rfl

theorem calls_safe {h k : Alloc.Heap} {e : Event} (go : Calls h e k) : h.table.SafeAfter k.table := by
  cases e with
  | alloc _ c b =>
    obtain ⟨u, born, put⟩ := go
    have hs := Alloc.run_safe .generic h c.choice (.malloc64 1)
    have ht := Alloc.access_table u .ub 0 (.store (some c.ticket) b)
    rw [born] at hs
    rw [put] at ht
    exact ht.symm ▸ hs
  | free _ c =>
    have hs := Alloc.run_safe .generic h {} (.free (some c.ticket))
    rw [go] at hs
    exact hs
  | read _ c _ =>
    have ht := Alloc.access_table h .ub 0 (.load (some c.ticket))
    rw [go] at ht
    exact ht.symm ▸ Alloc.safe_refl _
  | write _ c b =>
    have ht := Alloc.access_table h .ub 0 (.store (some c.ticket) b)
    rw [go] at ht
    exact ht.symm ▸ Alloc.safe_refl _
  | sync => exact (show k = h from go).symm ▸ Alloc.safe_refl _

private theorem deterministic {h k j : Alloc.Heap} {e : Event} (f : Calls h e k) (g : Calls h e j) :
    k = j := by
  cases e with
  | sync => exact Eq.trans f (Eq.symm g)
  | alloc =>
    obtain ⟨u, f, fk⟩ := f
    obtain ⟨v, g, gj⟩ := g
    have e : u = v := congrArg Prod.snd (f.symm.trans g)
    subst v
    exact congrArg Prod.snd (fk.symm.trans gj)
  | free | read | write => exact congrArg Prod.snd (Eq.trans (Eq.symm f) g)

theorem calls_iff {e : Event} {h : Alloc.Heap} (ok : l.admits e) :
    Calls (l.heap m) e h ↔ ∃ n, Protocol.step m e.action n ∧ h = (l.next e).heap n := by
  constructor
  · intro act
    suffices ∃ n, Protocol.step m e.action n by
      obtain ⟨_, st⟩ := this
      exact ⟨_, st, deterministic act (calls ok st)⟩
    cases e with
    | alloc | write | free => exact ⟨_, SCStep.store ..⟩
    | sync => exact ⟨m, rfl⟩
    | read t c b =>
      change Alloc.access .ub _ _ (.load _) = _ at act
      rw [Alloc.access, check (h := l.heap m) ok.2 .read 1 (by decide)] at act
      simp only [Cell.ticket, Cell.block, Alloc.Block.ref, Alloc.Ref.address, Nat.add_zero,
        Ledger.heap, ite_eq_right ok.1] at act
      cases hx : m c.addr with
      | none => simp [hx] at act
      | some byte =>
        have h : byte = b := by simpa [hx] using congrArg Prod.fst act
        exact ⟨m, SCStep.load _ _ _ _ (by simp [readMem, hx, h])⟩
  · rintro ⟨_, st, rfl⟩
    exact calls ok st

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs
