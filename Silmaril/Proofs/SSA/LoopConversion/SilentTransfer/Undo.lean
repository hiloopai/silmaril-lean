module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Complete

/-! Undo at the same starting heap, including repeated writes to the same address.
Independent proofs for Neel Krishnaswami's designated SC heap. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Designated.SC.Std
open scoped ProdAlg
noncomputable section

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {c : (model A).T Y} {r : Undo A X} {x : X} {w v : Heap A}

def Returns (r : Undo A X) (w : Heap A) (x : X) (v : Heap A) : Prop :=
  Complete r.1 w ∧ ∀ y z, Ex r.1 w y z ↔ y = x ∧ z = v

def start (x : X) : Undo A X := Tree.fs A (Tree.ret x)

theorem start_val (x : X) : (start (A := A) x).1 = Tree.ret x :=
  Tree.fs_val (SSA.Ref.supports_ret_of subset_rfl)

theorem returns_start : Returns (start x) w x w := by
  unfold Returns
  rw [start_val]
  exact ⟨.ret .., fun _ _ => by simp [Ex, exits_ret_iff]⟩

theorem undo_write {l : A} {old : Val A} (h : w.val l = some old) (new : Val A)
    (done : Returns r w x v) : Returns (prepend l old r) (w.set l new) x v := by
  have own : l ∈ (w.set l new).dom := by simp
  have eq : (w.set l new).set l old = w := (Std.set_set ..).trans (Std.set_eq_self h)
  obtain ⟨D, hs⟩ := (prepend l old r).2
  rw [prepend_val] at hs
  unfold Returns
  rw [prepend_val]
  constructor
  · apply Complete.node (.node_intro (Store.write_stable _ _) fun _ => done.1.confined.1)
    · exact (Store.write_confined (v := old) (x := x) own).2 ∘ fun e => halts_node_iff.mpr (.inl e)
    intro b u st
    rw [(step_write_iff.mp (emptyOp.mp st)).2.2, eq]
    exact done.1
  intro y z
  rw [exNode ⟨D, hs, by simp⟩, ← done.2]
  constructor
  · rintro ⟨b, u, st, ret⟩
    rwa [(step_write_iff.mp (emptyOp.mp st)).2.2, eq] at ret
  exact fun ret => ⟨PUnit.unit, w, emptyOp.mpr (step_write_iff.mpr ⟨own, rfl, eq.symm⟩), ret⟩

omit [Nominal A Y] in
theorem record_acts (hc : Acts (StableAct (model A).Mt) c) (r : Undo A X) :
    Acts (StableAct (model A).Mt) (record c r) := by
  let K (t : (model A).T (Y × Undo A X)) :=
    ∃ c r, Acts (StableAct (model A).Mt) c ∧ t = record c r
  let N (t : (model A).T (Y × Undo A X)) :=
    ∃ a κ, StableAct (model A).Mt a ∧ (∀ b, K (κ b)) ∧ t = Tree.node a κ
  refine ⟨fun t => K t ∨ N t, .inl ⟨_, _, hc, rfl⟩, ?_⟩
  have inner {a κ} (h : N (Tree.node a κ)) :
      StableAct (model A).Mt a ∧ ∀ b, K (κ b) ∨ N (κ b) := by
    obtain ⟨_, _, ha, next, eq⟩ := h
    obtain rfl := Tree.node_act_inj eq
    obtain rfl := Tree.node_inj eq
    exact ⟨ha, fun b => .inl (next b)⟩
  rintro _ a κ (⟨t, u, ht, rfl⟩ | h) eq
  · rcases Tree.cases t with rfl | ⟨y, rfl⟩ | ⟨d, f, rfl⟩
    · rw [record_bot] at eq; exact (Tree.bot_ne_node _ _ eq).elim
    · rw [record_ret] at eq; exact (Tree.ret_ne_node _ _ _ eq).elim
    have sub (s : Undo A X) : N (Tree.node d fun b => record (f b) s) :=
      ⟨_, _, ht.node.1, fun b => ⟨_, _, ht.node.2 b, rfl⟩, rfl⟩
    rw [record_node] at eq
    cases key : writeLoc d with
    | none => rw [key, before] at eq; exact inner (eq ▸ sub u)
    | some l =>
      rw [key, before] at eq
      obtain rfl := Tree.node_act_inj eq
      obtain rfl := Tree.node_inj eq
      exact ⟨read_stable l, fun b => .inr (sub _)⟩
  exact inner (eq ▸ h)

theorem record_avoids (av : Avoids (∅ : Finset A) c) (r : Undo A X) :
    Avoids (∅ : Finset A) (record c r) := by
  obtain ⟨D, hd, _⟩ := av
  refine ⟨D ∪ supp r, ?_, by simp⟩
  intro π hp
  rw [smul_record, hd π (fun i m => hp i (Finset.mem_union_left _ m)),
    supp_supports r π (fun i m => hp i (Finset.mem_union_right _ m))]

end
end SSA.LoopConversion.SilentTransfer.Proofs
