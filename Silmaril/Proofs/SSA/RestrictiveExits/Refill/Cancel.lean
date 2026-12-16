module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Pairs
public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Prefix
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Cancel

/-! Cancellation with a possible snapshot. Adapted from Cycles/Cancel. -/

@[expose] public section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {s : State 𝔸}
  {P : Fam 𝔸 X (Heap 𝔸)} {Q : Fam 𝔸 Y (Heap 𝔸)}

theorem swapIn : CanSwap s (takeIn P) (takeIn Q) := by
  rintro _ _ _ _ h g _ _ ⟨⟨u, m, j, rfl⟩, a⟩ ⟨⟨v, n, i, rfl⟩, b⟩
  obtain ⟨_, e, f⟩ := join_assoc (join_comm j) (join_comm i)
  obtain ⟨w, c, d⟩ := join_assoc' f (join_comm e)
  let t := s.2.log.add v.dom s.2.heap (Barrier Q) (Flexible Q)
  refine ⟨⟨w, t⟩, ⟨⟨v, n, join_comm c, rfl⟩, ?_⟩, ⟨u, m, join_comm d, rfl⟩, ?_⟩
  · dsimp; rw [added (join_comm c)]
  · dsimp at a b ⊢
    rw [b, a, added i, added j, added (join_comm d)]
    exact Record.adds _ j (join_comm c) (Heap.join_iff.mp e).1 _ _ _ _

omit [Infinite 𝔸] in
theorem swapOut : CanSwap s (giveOut P) (giveOut Q) := by
  rintro _ _ _ _ h g _ _ ⟨⟨rfl, u, m, j⟩, a⟩ ⟨⟨rfl, v, n, i⟩, b⟩
  obtain ⟨_, e, f⟩ := join_assoc' j i
  obtain ⟨w, c, d⟩ := join_assoc (join_comm e) f
  refine ⟨⟨w, s.2.log.pop v.dom⟩, ⟨⟨rfl, v, n, d⟩, ?_⟩, ⟨rfl, u, m, c⟩, ?_⟩
  · dsimp; rw [added d]
  · dsimp at a b ⊢
    rw [b, a, added i, added j, added c, Record.pops]

omit [Infinite 𝔸] in
theorem skipNew (k : Cmd 𝔸 Z) : seq (run false fresh) (fun _ => k) = wait k := by
  funext s
  rw [← tag fresh (fun _ => ()) (fun _ => k) false]
  apply replace
  intro E i _ g
  obtain ⟨x, j⟩ := i.2.nonempty
  constructor
  · rintro ⟨_, _, _, ⟨_, rfl⟩, _⟩; exact ⟨_, World.empty, rfl, rfl, rfl⟩
  · rintro ⟨_, _, _, _, rfl⟩; exact ⟨{x}, by simpa [World.Binds], x, ⟨rfl, rfl⟩, rfl⟩

omit [Infinite 𝔸] in
theorem weaken {P' : Fam 𝔸 X (Heap 𝔸)} (i : ∀ x, P.sat x ⊆ P'.sat x) (d : P'.Determinate)
    (h : ∃ x w, HeapTest.giveOut P ∅ s.2.heap x w) (k : X → Cmd 𝔸 Z) :
    seq (run false (giveOut P')) k s = seq (run false (giveOut P)) k s := by
  obtain ⟨x, w, _, u, m, j⟩ := h
  apply replace
  intro E _ y g
  constructor
  · rintro ⟨_, _, ⟨_, v, n, l⟩, a⟩
    obtain ⟨rfl, rfl⟩ := d (join_comm l) (join_comm j) n (i _ m)
    exact ⟨_, World.empty, ⟨rfl, u, m, j⟩, a⟩
  · rintro ⟨_, _, ⟨_, v, n, l⟩, a⟩
    exact ⟨_, World.empty, ⟨rfl, v, i _ n, l⟩, a⟩

noncomputable def remember (p : Prop) : Step 𝔸 Unit :=
  liftStep (HeapTest.keep ()) fun w _ _ => w.log.note w.heap p

theorem matched {R : X → Fam 𝔸 Unit (Heap 𝔸)} (k : Cmd 𝔸 Z) (h : s.1.Knows s.2.heap)
    (av : ∃ x v, v ∈ P.sat x ∧ ∃ u, Join s.2.heap v u)
    (i : ∀ x, P.sat x ⊆ (R x).sat ()) (d : ∀ x, (R x).Determinate) :
    seq (run false (takeIn P)) (fun x => seq (run false (giveOut (R x))) (fun _ => k)) s =
      seq (run false (remember (Barrier P))) (fun _ => k) s := by
  rw [← seq_assoc, chain_run]
  apply replace
  intro E j _ g
  constructor
  · rintro ⟨_, _, _, _, x, w, _, _, ⟨⟨u, m, a, _⟩, l⟩, ⟨_, v, n, b⟩, r⟩
    have e := (d x (join_comm b) (join_comm a) n (i _ m)).2
    refine ⟨_, World.empty, ⟨rfl, rfl, e⟩, ?_⟩
    dsimp at r l ⊢
    rw [r, l, e, Record.pop_add]
  · rintro ⟨_, _, ⟨_, _, e⟩, f⟩
    obtain ⟨B, x, w, t, u, m, a, l⟩ := supply (P := P) j h av
    let r := s.2.log.add (w.dom \ s.2.heap.dom) s.2.heap (Barrier P) (Flexible P)
    refine ⟨B, t, B, ∅, x, ⟨w, r⟩, by simp, by simp, ⟨⟨u, m, a, l⟩, rfl⟩,
      ⟨rfl, u, i _ m, e.symm ▸ a⟩, ?_⟩
    dsimp [r]
    rw [e, Record.pop_add]
    exact f

omit [Infinite 𝔸] in
theorem forget {p : Prop} (h : ¬ p) : remember (𝔸 := 𝔸) p = keep () := by
  ext B w x g
  unfold remember liftStep HeapTest.keep keep
  simp only [Record.quiet _ _ h]
  exact ⟨fun ⟨⟨a, b, c⟩, e⟩ => ⟨a, b, tape_eq c e⟩,
    fun ⟨a, b, c⟩ => ⟨⟨a, b, congrArg _ c⟩, congrArg _ c⟩⟩

theorem erase {R : X → Fam 𝔸 Unit (Heap 𝔸)} (hP : ¬ Barrier P) (k : Cmd 𝔸 Z)
    (h : s.1.Knows s.2.heap) (av : ∃ x v, v ∈ P.sat x ∧ ∃ u, Join s.2.heap v u)
    (i : ∀ x, P.sat x ⊆ (R x).sat ()) (d : ∀ x, (R x).Determinate) :
    seq (run false (takeIn P)) (fun x => seq (run false (giveOut (R x))) (fun _ => k)) s = wait k s := by
  rw [matched k h av i d, forget hP]
  rfl

theorem subsumed {p : Prop} (i : p → Barrier P) :
    chain (remember p) (fun _ => takeIn P) = takeIn P := by
  ext B w x h
  constructor
  · rintro ⟨_, C, _, t, _, rfl, ⟨⟨rfl, _, a⟩, b⟩, j, k⟩
    rw [Finset.empty_union]
    refine ⟨a ▸ j, ?_⟩
    dsimp at b k ⊢
    rw [k, a, b, Record.absorb _ _ _ _ _ i]
  · rintro ⟨j, k⟩
    refine ⟨∅, B, (), ⟨w.heap, w.log.note w.heap p⟩, by simp, by simp,
      ⟨⟨rfl, rfl, rfl⟩, rfl⟩, j, ?_⟩
    dsimp
    rw [Record.absorb _ _ _ _ _ i]
    exact k

noncomputable def havoc (P : Fam 𝔸 Unit (Heap 𝔸)) (k : Cmd 𝔸 Z) :=
  seq (run false (giveOut P)) fun _ => seq (run false (takeIn P)) fun _ => k

theorem absorb {P Q : Fam 𝔸 Unit (Heap 𝔸)} (k : Cmd 𝔸 Z) (h : s.1.Knows s.2.heap)
    (i : P.sat () ⊆ Q.sat ()) (d : Q.Determinate) (j : ∃ w, HeapTest.giveOut P ∅ s.2.heap () w) :
    havoc P (havoc Q k) s = havoc Q k s := by
  unfold havoc
  rw [weaken (fun _ => i) d (show ∃ x w, HeapTest.giveOut P ∅ s.2.heap x w from ⟨(), j⟩)]
  apply Ans.congrBind
  rintro _ ⟨_, E, w⟩ ⟨_, a, _, _, ⟨_, v, m, n⟩, _⟩
  have l := matched (s := (E, w)) (P := P) (R := fun _ => Q)
    (seq (run false (takeIn Q)) fun _ => k) (((known_join n).mp h).2.up a)
    ⟨(), v, m, _, join_comm n⟩ (fun _ => i) (fun _ => d)
  refine l.trans ?_
  rw [← seq_assoc, chain_run, subsumed (fun p => p.mono (fun _ => i) d)]
  rfl

theorem test_havoc (Q : Assn I Γ) (r : CTm T Γ l .reg) (γ : (I).env Γ) :
    test (CTm.havoc Q r) γ () = havoc ((Q.wk (A := .unit)).fam γ) (test r γ ()) := by
  simp only [CTm.havoc, test, test_wk (𝔸 := 𝔸), havoc]
  rfl

end SSA.HeapTest.Refill
