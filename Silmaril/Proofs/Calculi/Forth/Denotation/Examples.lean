module

public import Silmaril.Calculi.Forth.Denotation.Examples.Defs
public import Silmaril.Calculi.Forth.Denotation.Thms

/-! # Distinguishing success, failure, blocking and divergence -/

public section
namespace Silmaril.Calculi.Forth.Denotation.Examples.Proofs

open Effects Elgot

private noncomputable def continuePoll : Reply Bool Nat → ITree.Tree (Event Bool Unit Nat) (Reply Bool Nat) :=
  after (code rules request [.branch true false, .lit true])

private theorem poll_eq (w : Nat) :
    tree rules (poll w) = ITree.vis (.prim () ⟨[], w⟩) continuePoll := by
  change code rules request [.call true, .lit true] ⟨[], w⟩ = _
  rw [code_call]
  change (code rules request [.prim (), .branch true false] ⟨[], w⟩ >>=
    after (code rules request [.lit true])) = _
  rw [← code_append, List.cons_append, code_prim]
  simp [request, continuePoll]
  exact funext fun _ => pure_bind _ _

private theorem continue_retry (w : Nat) :
    continuePoll (retry w) = tree rules (poll w) := by
  change code rules request [.branch true false, .lit true] ⟨[true], w⟩ =
    code rules request [.call true, .lit true] ⟨[], w⟩
  rw [code_branch, code_cons rules request (.call true)]
  rfl

private theorem continue_stop : continuePoll stop = ITree.ret (.ok ⟨[true], 2⟩) := by
  change code rules request [.branch true false, .lit true] ⟨[false], 2⟩ = _
  rw [code_branch]
  change (calls rules request false ⟨[], 2⟩ >>= after (code rules request [.lit true])) = _
  rw [calls_unfold]
  simp [rules, code_lit, after]
  rfl

theorem success : Returns channel (tree rules (poll 0)) (.ok ⟨[true], 2⟩) := by
  rw [poll_eq, returns_vis]
  exact ⟨stop, by simp [channel], by rw [continue_stop, returns_ret]⟩

theorem failure : Returns channel (tree rules (poll 0)) fault := by
  rw [poll_eq, returns_vis]
  exact ⟨fault, by simp [channel], .refl⟩

private theorem retries {w : Nat} (hw : w = 0 ∨ w = 1) :
    Responds channel (tree rules (poll 0)) (tree rules (poll w)) :=
  ⟨(), ⟨[], 0⟩, continuePoll, retry w, poll_eq 0,
    by rcases hw with rfl | rfl <;> simp [channel], continue_retry w⟩

theorem disconnected : Blocked channel (tree rules (poll 1)) := by
  rw [poll_eq, blocked_vis]
  simp [channel]

theorem mayBlock : MayBlock channel (tree rules (poll 0)) :=
  ⟨_, .single (retries (.inr rfl)), disconnected⟩

theorem mayDiverge : MayDiverge channel (tree rules (poll 0)) :=
  ⟨fun _ => tree rules (poll 0), rfl, fun _ => .inl (retries (.inl rfl))⟩

theorem spin_eq : tree spin (.start [.call true] [] (0 : Nat)) = ITree.diverge := by
  apply bottom_iff.mpr
  refine ⟨fun n => ⟨⟨[.call true], [], List.replicate n []⟩, 0⟩, rfl, fun n => ?_⟩
  simp only [List.replicate_succ]
  exact .call rfl

end Silmaril.Calculi.Forth.Denotation.Examples.Proofs
