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

end Silmaril.Proofs.SSA.MixedSCBounds
