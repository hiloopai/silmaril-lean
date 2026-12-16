module

public import Silmaril.SSA.CASWinners.Interval.Defs

/-! Action cases following Neel Krishnaswami's `Atomic.Chain.step`.
Only the monitored history needs to be consecutive. -/

public section
namespace SSA.CASWinners.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {m n : Mem A}
    {h H : Hist A} {B : Finset A} {V U : RA.View A}

omit [DecidableEq A] [Infinite A] in
private theorem same (e : m.val l = some ⟨h⟩) (e' : m.val l = some ⟨H⟩) : h = H :=
  congrArg Excl.val (Option.some.inj (e.symm.trans e'))

-- If a new entry was made, a nonlast entry was already present.
private def Older (h H : Hist A) : Prop :=
  ∀ t x, H.msg t = some x → t ≠ H.lastTs → h.msg t = some x

omit [DecidableEq A] [Infinite A] in
private theorem older_eq (e : h = H) : Older h H := by subst H; exact fun _ _ he _ => he

omit [Infinite A] in
private theorem older_wr (old : m.val l = some ⟨h⟩) {a t ht w V}
    (new : (wr m a t ht w V).val l = some ⟨H⟩) : Older h H := by
  by_cases eq : l = a
  · subst a
    rw [wr, FMap.val_insert_self] at new
    have E := congrArg Excl.val (Option.some.inj new)
    change Hist.one t ht (w, V.set l t) = H at E
    subst H
    intro u x he hn
    have occ := he.trans_ne (Option.some_ne_none _)
    have := Hist.firstTs_le occ
    have := Hist.le_lastTs occ
    simp only [Hist.lastTs_one, Hist.firstTs_one] at *
    omega
  · rw [wr, FMap.val_insert_of_ne _ eq] at new
    exact older_eq (same old new)

omit [Infinite A] in
private theorem older_add {w : Val A}
    (new : (m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w, U)⟩).val l = some ⟨H⟩) :
    Older h H := by
  have eq := same (FMap.val_insert_self ..) new
  rw [← eq]
  intro t x he hn
  rw [Hist.lastTs_add _ _ (Nat.lt_succ_self _)] at hn
  rwa [Hist.add_msg_ne _ _ _ hn] at he

private theorem older_act (old : m.val l = some ⟨h⟩) (chain : h.Chain)
    (new : n.val l = some ⟨H⟩) {k : (Atomic.asig A).Kind} {a : (Atomic.asig A).Arg k}
    {b : (Atomic.asig A).Ret k}
    (hs : (Atomic.mach A).ActStep ⟨k, (a, V)⟩ m B (b, U) n) : Older h H := by
  obtain ⟨_, step, mem, sub, _⟩ := hs
  rcases k with (_ | _ | _ | _ | _) | (_ | _ | _ | _)
  · obtain ⟨_, e, _⟩ := RAV.read_ne_none (step.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, _, _, rfl⟩ := RAV.read_mem e step mem sub
    exact older_eq (same old new)
  · obtain ⟨a, d⟩ : A × Val A := a
    obtain ⟨_, e, _⟩ := RAV.write_ne_none (step.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := RAV.write_mem e step mem sub
    exact older_wr old new
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := RAV.alloc_mem step mem sub
    exact older_wr old new
  · obtain ⟨_, e, _⟩ := RAV.free_ne_none (step.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, _, rfl⟩ := RAV.free_mem e step mem sub
    change A at a
    by_cases eq : l = a
    · subst l; rw [FMap.val_erase_self] at new; cases new
    · rw [FMap.val_erase_of_ne _ eq] at new
      exact older_eq (same old new)
  · obtain ⟨_, _, rfl⟩ := RAV.flip_mem (u := a) step mem sub
    exact older_eq (same old new)
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := RAV.alloc_mem step mem sub
    exact older_wr old new
  · obtain ⟨a, w, d⟩ : A × Val A × Val A := a
    by_cases eq : l = a
    · subst a
      obtain ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ := Atomic.cas_mem_chain chain old step mem sub
      · exact older_eq (same old new)
      · exact older_add new
    obtain ⟨_, e, _⟩ := Atomic.cas_ne_none (step.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, _, _, rfl⟩ := Atomic.acc_mem (U := Atomic.casUpd a w d V) e step mem sub
    rw [FMap.val_insert_of_ne _ eq] at new
    exact older_eq (same old new)
  · obtain ⟨a, d⟩ : A × Val A := a
    by_cases eq : l = a
    · subst a
      obtain ⟨_, _, rfl⟩ := Atomic.xchg_mem_chain chain old step mem sub
      exact older_add new
    obtain ⟨_, e, _⟩ := Atomic.xchg_ne_none (step.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, _, _, rfl⟩ := Atomic.acc_mem (U := Atomic.xchgUpd a d V) e step mem sub
    rw [FMap.val_insert_of_ne _ eq] at new
    exact older_eq (same old new)
  · obtain ⟨_, e, _⟩ := Atomic.unshare_ne_none (step.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := Atomic.unshare_mem e step mem sub
    exact older_wr old new

theorem pool_past {X : Type} [Nominal A X] {c d : St A (Atomic.asig A) X × Views A}
    (step : RPoolStep (Atomic.mach A) c m B d n)
    (old : m.val l = some ⟨h⟩) (chain : h.Chain) (new : n.val l = some ⟨H⟩)
    {w : Val A} {s : ℕ} (last : H.lastVal = w) (past : Past h w s) : Past H w s := by
  have keep : Older h H := by
    cases step
    case base => exact older_act old chain new ‹_›
    all_goals exact older_eq (same old new)
  intro t x he ne
  apply past t x _ ne
  apply keep t x he
  rintro rfl
  exact ne ((congrArg Prod.fst (Option.some.inj (he.symm.trans H.msg_lastTs))).trans last)

end SSA.CASWinners.Proofs
