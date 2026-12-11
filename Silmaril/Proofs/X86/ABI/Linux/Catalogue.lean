module

public import Silmaril.X86.ABI.Linux.Registers

public section

namespace Silmaril.X86.ABI.Linux.Proofs

private def checkIndex (m : Mode) (n : Nat) : Bool :=
  match lookup m n with
  | none => true
  | some s => decide (s.mode = m ∧ s.number = n ∧ s.prototype.fields.length ≤ 6 ∧
      s.mode.entry.mode s.eax = m ∧ s.eax.toNat - m.tag = n)

set_option maxRecDepth 12000 in
private theorem checked (m : Mode) : (List.range m.limit).all (checkIndex m) = true := by
  cases m <;> decide +kernel

set_option maxRecDepth 12000 in
theorem catalogue_sizes :
    (catalogue .native).length = 383 ∧ (catalogue .i386).length = 459 ∧
    (catalogue .x32).length = 372 := by
  decide +kernel

theorem lookup_sound {m : Mode} {n : Nat} {s : Signature} (h : lookup m n = some s) :
    s.mode = m ∧ s.number = n ∧ s.prototype.fields.length ≤ 6 ∧
    select s.mode.entry s.eax = some s := by
  have hn : n < m.limit := by
    by_contra! ge
    simp [lookup, ge] at h
  have valid := List.all_eq_true.mp (checked m) n (List.mem_range.mpr hn)
  simp only [checkIndex, h, decide_eq_true_eq] at valid
  obtain ⟨hm, num, len, mode, untag⟩ := valid
  refine ⟨hm, num, len, ?_⟩
  unfold select
  rw [mode]
  simp [untag, h, hm]

theorem catalogue_select {m : Mode} {s : Signature} (h : s ∈ catalogue m) :
    select s.mode.entry s.eax = some s := by
  obtain ⟨n, _, found⟩ := List.mem_filterMap.mp h
  exact (lookup_sound found).2.2.2

theorem select_mem {e : Entry} {ax : BitVec 32} {s : Signature}
    (h : select e ax = some s) : s ∈ catalogue (e.mode ax) := by
  have found := (Option.filter_eq_some_iff.mp h).1
  apply List.mem_filterMap.mpr
  refine ⟨_, List.mem_range.mpr ?_, found⟩
  by_contra! ge
  simp [lookup, ge] at found

end Silmaril.X86.ABI.Linux.Proofs
