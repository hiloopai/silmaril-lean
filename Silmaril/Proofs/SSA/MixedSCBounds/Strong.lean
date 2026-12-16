module

public import Silmaril.SSA.MixedSCBounds.Strong.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem emit_step {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Ret k)] {W : Type} [NomSepAlg 𝔸 W]
    {M : Machine 𝔸 S W} {a : S.Act} {z z' : W} {r : Option (S.Ret a.kind × W)}
    {B : Finset 𝔸} {b : S.Ret a.kind} (e : M.step a z = emit r) :
    M.ActStep a z B b z' ↔ B = ∅ ∧ r = some (b, z') := by
  unfold Machine.ActStep
  rw [e]
  constructor
  · rintro ⟨O, he, hm, hsub, _⟩
    cases r with
    | none => cases he
    | some p =>
      cases he
      obtain ⟨heq, hd⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.mp hm)
      exact ⟨disjoint_self.mp (hd.mono_right hsub), congrArg some heq.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

theorem emit_smul {Y : Type} [Nominal 𝔸 Y] (π : FinPerm 𝔸) (r : Option Y) :
    emit (𝔸 := 𝔸) (r.map (π • ·)) = (emit r).map (fun O => (π • ·) '' O) := by
  cases r with
  | none => rfl
  | some y => simp [emit, Res.smul_mk]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem at_perm (π : FinPerm 𝔸) (h : Heap 𝔸) (l : 𝔸) :
    (π • h).val (π l) = (h.val l).map (π • ·) := by
  simp [Heap.smul_val]

omit [Infinite 𝔸] in
private theorem swap_perm (π : FinPerm 𝔸) (h : Heap 𝔸) (l : 𝔸) (w u : Val 𝔸) :
    compareSwap (π l) (π • w) (π • u) (π • h) = (compareSwap l w u h).map (π • ·) := by
  unfold compareSwap
  rw [at_perm]
  cases h.val l with
  | none => rfl
  | some b =>
    simp only [Option.map_some, smul_left_cancel_iff]
    split <;> simp [*, Heap.smul_set]

omit [Infinite 𝔸] in
private theorem exchange_perm (π : FinPerm 𝔸) (h : Heap 𝔸) (l : 𝔸) (u : Val 𝔸) :
    exchange (π l) (π • u) (π • h) = (exchange l u h).map (π • ·) := by
  unfold exchange
  rw [at_perm]
  cases h.val l <;> simp [Heap.smul_set]

theorem strong_equivariant : (strong 𝔸).Equivariant := by
  rintro π ⟨k, a⟩ h
  cases k with
  | inl k => exact Std.equivariantD16 π ⟨k, a⟩ h
  | inr op =>
    cases op with
    | allocAt => exact Std.equivariantD16 π ⟨.alloc, a⟩ h
    | unshare => exact Std.equivariantD16 π ⟨.read, a⟩ h
    | cas =>
      obtain ⟨l, w, u⟩ := a
      exact (congrArg emit (swap_perm π h l w u)).trans (emit_smul _ _)
    | xchg =>
      obtain ⟨l, u⟩ := a
      exact (congrArg emit (exchange_perm π h l u)).trans (emit_smul _ _)

theorem emit_not_blocked {Y : Type} [Nominal 𝔸 Y] (r : Option Y) : emit (𝔸 := 𝔸) r ≠ some ∅ := by cases r <;> simp [emit]

private theorem old_not_blocked (a : (Std.asigD16 𝔸).Act) (h : Heap 𝔸) :
    (Std.machD16 𝔸).step a h ≠ some ∅ := by
  obtain ⟨k, v⟩ := a
  change Std.stepD16 k v h ≠ some ∅
  cases k with
  | read => simp only [Std.stepD16]; cases h.val v <;> simp
  | write => obtain ⟨l, v⟩ := v; simp only [Std.stepD16]; split <;> simp
  | free => simp only [Std.stepD16]; split <;> simp
  | flip =>
    intro he
    refine Set.nonempty_iff_ne_empty.mp ?_ (Option.some.inj he)
    exact ⟨_, .inl rfl⟩
  | alloc =>
    obtain ⟨l, hf⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) h ∪ supp (show Val 𝔸 from v))
    intro he
    refine Set.nonempty_iff_ne_empty.mp ?_ (Option.some.inj he)
    exact ⟨_, l, fun hx => hf (Finset.mem_union_left _ hx),
      fun hx => hf (Finset.mem_union_right _ hx), rfl⟩

theorem strong_not_blocked (a : (Atomic.asig 𝔸).Act) (h : Heap 𝔸) :
    (strong 𝔸).step a h ≠ some ∅ := by
  obtain ⟨k, v⟩ := a
  cases k with
  | inl k => exact old_not_blocked ⟨k, v⟩ h
  | inr op =>
    cases op with
    | allocAt => exact old_not_blocked ⟨.alloc, v⟩ h
    | unshare => exact old_not_blocked ⟨.read, v⟩ h
    | cas => exact emit_not_blocked (compareSwap v.1 v.2.1 v.2.2 h)
    | xchg => exact emit_not_blocked (exchange v.1 v.2 h)

end Silmaril.Proofs.SSA.MixedSCBounds
