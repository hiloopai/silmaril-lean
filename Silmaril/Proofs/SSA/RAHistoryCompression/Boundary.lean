module

public import Silmaril.Proofs.SSA.RAHistoryCompression.Projection
public import Silmaril.Proofs.SSA.RAHistoryCompression.Trace

public section

namespace SSA.RAF.Proofs

open Nom
variable {A I : Type} [DecidableEq A] {J : Archive A} {U : RA.View A}
  {x : A} {a t : ℕ}

theorem fork_before_init [DecidableEq I] {T : Table I A} {i j : I} (hp : T.val i = some U)
    (hf : T.val j = none) (hx : J x = .empty) (ha : 0 < a) (ht : a < t) (v : Val A) :
    let P := push J U x a .allocated
    let W := U.set x a
    (J x).writes (U.ts x) a ∧ (P x).writes (W.ts x) t ∧
      ∃ S, Trace FullStep P (T.insert i W) [.fork i j] P S ∧ S.val i = some W ∧
        (S.insert i (W.set x t)).val j = some W ∧ FullFault (initAt J U x a t v) W (.read x v) := by
  have ne : j ≠ i := by rintro rfl; cases hp.symm.trans hf
  obtain ⟨hw, hk⟩ := (alloc_times (U := U) hx).mpr ⟨ha, ht⟩
  refine ⟨hw, hk, _, .fork (FMap.val_insert_self ..) ((FMap.val_insert_of_ne _ ne _).trans hf)
    .nil, by simp [ne.symm], by simp [ne], .inr (.inl ?_)⟩
  simpa [initAt] using ht

variable [Infinite A]

theorem alloc_one (x : A) (n : ℕ) :
    CompactStep .empty .zero (.alloc x (.num n))
      (RAV.wr .empty x 1 Nat.one_pos (.num n) .zero) (RA.View.zero.set x 1) ∧
      ¬∃ K W, FullStep (fun _ => .empty) .zero (.alloc x (.num n)) K W ∧ W.ts x = 1 := by
  constructor
  · refine ⟨_, RAV.step_alloc .., x, 1, Nat.one_pos, ?_, ?_, ?_, rfl⟩
    · simp [FMap.supp_empty]
    · simp [Val.supp_num]
    · simp [RA.View.supp_zero]
  · rintro ⟨_, _, st, he⟩
    have := alloc_stamp st
    omega

theorem alloc_then_fork_safe [DecidableEq I] (m : RAV.Mem A) (T : Table I A)
    (i j : I) (x : A) (v : Val A) :
    ¬ReachesFault CompactStep CompactFault m T [.act i (.alloc x v), .fork i j] j (.read x v) := by
  rintro ⟨_, _, _, run, hj, fault⟩
  cases run with
  | @act _ _ _ V _ n Z _ _ _ _ alloc rest =>
    obtain ⟨O, hs, hr⟩ := alloc
    have hsub : {x} ⊆ supp (𝔸 := A) ((x, Z), n) := by simp [supp_prod, supp_name]
    obtain ⟨_, _, _, _, t, ht, rfl, rfl⟩ := RAV.alloc_mem hs hr hsub
    cases rest with
    | fork hp _ tail =>
      cases tail
      simp only [FMap.val_insert_self, Option.some.injEq] at hp hj
      rw [← hj, ← hp] at fault
      simp only [CompactFault] at fault
      rw [RAV.step_read (RAV.wr_val_self ..) (by simp)] at fault
      cases fault

theorem stale_after_fork (x : A) :
    let T : Table ℕ A := FMap.single 0 .zero
    let es : List (Label ℕ A) := [.act 0 (.alloc x (.num 0)), .fork 0 1, .act 0 (.write x (.num 1))]
    ReachesFault CompactStep CompactFault .empty T es 1 (.read x (.num 1)) ∧
      ReachesFault FullStep FullFault (fun _ => .empty) T es 1 (.read x (.num 1)) := by
  dsimp only
  let V : RA.View A := RA.View.zero.set x 1
  let m : RAV.Mem A := RAV.wr .empty x 1 Nat.one_pos (.num 0) .zero
  let n := RAV.wr m x 2 (by decide) (.num 1) V
  have hw : CompactStep m V (.write x (.num 1)) n (V.set x 2) := by
    refine ⟨_, RAV.step_write (RAV.wr_val_self ..) (by simp [V]), 2, by decide, ?_, ?_, rfl⟩
    · simp [V]
    · simp
  let es : List (Label ℕ A) := [.act 0 (.alloc x (.num 0)), .fork 0 1, .act 0 (.write x (.num 1))]
  have ok : FreshTrace ∅ es {x} := by
    refine .act (by simp [Event.allowed, Val.supp_num]) (.fork (.act trivial ?_))
    simp only [Event.reserve, Val.supp_num, Finset.union_empty, Finset.insert_idem]
    exact .nil
  have bad : ReachesFault CompactStep CompactFault .empty (FMap.single 0 .zero) es 1 (.read x (.num 1)) := by
    refine ⟨n, _, V, .act (FMap.val_single_self ..) (alloc_one x 0).1
      (.fork (FMap.val_insert_self ..) (by simp) (.act (by simp [V]) hw .nil)), by simp [V], ?_⟩
    exact RAV.step_read_race (RAV.wr_val_self ..) (by simp [V])
  exact ⟨bad, (reachesFault_iff initial (initial_tables 0) ok 1 _).mp bad⟩

end SSA.RAF.Proofs
