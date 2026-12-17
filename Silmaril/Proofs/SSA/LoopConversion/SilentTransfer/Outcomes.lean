module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Undo

/-! Recording on Neel Krishnaswami's heap preserves exactly the convergent
outcomes, even when an action has several responses. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Designated.SC.Std
open scoped ProdAlg
noncomputable section

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {c : (model A).T Y} {r : Undo A X} {x : X} {w v : Heap A}

structure Recorded (c : (model A).T Y) (t : (model A).T (Y × Undo A X)) (w : Heap A)
    (x : X) (v : Heap A) : Prop where
  all : Complete t w
  lift : ∀ {y u}, Ex c w y u → ∃ k, Ex t w (y, k) u
  lower : ∀ {y k u}, Ex t w (y, k) u → Ex c w y u ∧ Returns k u x v

variable {a : (model A).sig.Act} {κ : (model A).sig.R a → (model A).T Y}
  {f : (model A).sig.R a → (model A).T (Y × Undo A X)}

private theorem sameNode (h : Complete (Tree.node a κ) w) (hc : Avoids (∅ : Finset A) (Tree.node a κ))
    (ht : Avoids (∅ : Finset A) (Tree.node a f)) (acts : Acts (StableAct (model A).Mt) (Tree.node a f))
    (next : ∀ b u, (model A).Mt.ActStep a w ∅ b u → Recorded (κ b) (f b) u x v) :
    Recorded (Tree.node a κ) (Tree.node a f) w x v := by
  refine ⟨.node acts h.ok (fun b u s => (next b u s).all), ?_, ?_⟩
  · intro _ _ e
    obtain ⟨b, u, st, tail⟩ := (exNode hc).mp e
    obtain ⟨k, ret⟩ := (next b u st).lift tail
    exact ⟨k, (exNode ht).mpr ⟨_, _, st, ret⟩⟩
  intro _ _ _ e
  obtain ⟨b, u, st, tail⟩ := (exNode ht).mp e
  obtain ⟨ret, undo⟩ := (next b u st).lower tail
  exact ⟨(exNode hc).mpr ⟨_, _, st, ret⟩, undo⟩

private theorem readNode {l : A} {old : Val A} {g : (model A).sig.R (readA l) → (model A).T (Y × Undo A X)}
    (atL : w.val l = some old) (ht : Avoids (∅ : Finset A) (Tree.node (readA l) g))
    (acts : Acts (StableAct (model A).Mt) (Tree.node (readA l) g))
    (next : Recorded c (g old) w x v) : Recorded c (Tree.node (readA l) g) w x v := by
  have st : (model A).Mt.ActStep (readA l) w ∅ old w :=
    emptyOp.mpr (step_read_iff.mpr ⟨atL, rfl, rfl⟩)
  have ok : (model A).Mt.step (readA l) w ≠ none := by
    obtain ⟨_, eq, _⟩ := st
    rw [eq]; simp
  have only {b u} (s : (model A).Mt.ActStep (readA l) w ∅ b u) : b = old ∧ u = w := by
    obtain ⟨e, _, eu⟩ := step_read_iff.mp (emptyOp.mp s)
    exact ⟨Option.some.inj (e.symm.trans atL), eu⟩
  refine ⟨.node acts ok ?_, ?_, ?_⟩
  · intro b u s
    obtain ⟨rfl, rfl⟩ := only s
    exact next.all
  · intro _ _ e
    obtain ⟨k, ret⟩ := next.lift e
    exact ⟨k, (exNode ht).mpr ⟨_, _, st, ret⟩⟩
  intro _ _ _ e
  obtain ⟨b, u, s, tail⟩ := (exNode ht).mp e
  obtain ⟨rfl, rfl⟩ := only s
  exact next.lower tail

theorem recorded (h : Complete c w) (av : Avoids (∅ : Finset A) c) (done : Returns r w x v) :
    Recorded c (record c r) w x v := by
  revert r
  refine Complete.induct (fun c w => ∀ {r}, Returns r w x v → Recorded c (record c r) w x v) h av ?_ ?_
  · intro y u k hk
    rw [record_ret]
    refine ⟨.ret .., ?_, ?_⟩
    · intro _ _ e
      obtain ⟨_, rfl, rfl⟩ := (exits_ret_iff _).mp e
      exact ⟨k, (exits_ret_iff _).mpr ⟨rfl, rfl, rfl⟩⟩
    intro _ _ _ e
    obtain ⟨_, eq, rfl⟩ := (exits_ret_iff _).mp e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨(exits_ret_iff _).mpr ⟨rfl, rfl, rfl⟩, hk⟩
  intro a κ u all good next k hk
  have ht := record_avoids good k
  have acts := record_acts all.confined.1 k
  rw [record_node] at ht acts ⊢
  cases key : writeLoc a with
  | none =>
    rw [key, before] at ht acts
    refine sameNode all good ht acts fun b z st => next b z st ?_
    have eq := effect all.confined.1.node.1 st
    rw [key] at eq
    exact eq ▸ hk
  | some l =>
    rw [key, before] at ht acts
    obtain ⟨old, atL⟩ := own_write key all.ok
    apply readNode atL ht acts
    obtain ⟨D, hd, _⟩ := ht
    refine sameNode all good ⟨_, Tree.supports_node_sub hd old, by simp⟩ (acts.node.2 old)
      fun b z st => next b z st ?_
    have eq := effect all.confined.1.node.1 st
    rw [key] at eq
    obtain ⟨y, rfl⟩ := eq
    exact undo_write atL y hk

end
end SSA.LoopConversion.SilentTransfer.Proofs
