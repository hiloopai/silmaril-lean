module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Prefix
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Laws

/-! Lift cancellation and exchange of transfers in `Cycles.Cancel` using their actual footprints. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
variable {σ : Schedule}


variable {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {s : State 𝔸}
  {P : Fam 𝔸 X (Heap 𝔸)} {Q : Fam 𝔸 Y (Heap 𝔸)}

theorem swapAdd : CanSwap s (addPart P) (addPart Q) := by
  rintro _ _ _ _ _ _ _ _ ⟨a, j, rfl⟩ ⟨b, i, rfl⟩
  obtain ⟨g, c, d⟩ := join_assoc (join_comm j) (join_comm i)
  obtain ⟨w, e, f⟩ := join_assoc' d (join_comm c)
  exact ⟨w, ⟨b, join_comm e, rfl⟩, a, join_comm f, rfl⟩

omit [Infinite 𝔸] in
theorem swapRemove : CanSwap s (removePart P) (removePart Q) := by
  rintro _ _ _ _ _ _ _ _ ⟨rfl, a, j⟩ ⟨rfl, b, i⟩
  obtain ⟨g, c, d⟩ := join_assoc' j i
  obtain ⟨w, e, f⟩ := join_assoc (join_comm c) d
  exact ⟨w, ⟨rfl, b, f⟩, rfl, a, e⟩

omit [Infinite 𝔸] in
theorem restrictRemove {P' : Fam 𝔸 X (Heap 𝔸)} (i : ∀ x, P.sat x ⊆ P'.sat x) (d : P'.Determinate)
    (h : ∃ x w, giveOut P ∅ s.2 x w) (k : X × Heap 𝔸 → Cmd 𝔸 Z) :
    seq (run false (removePart P')) k s = seq (run false (removePart P)) k s := by
  obtain ⟨x, w, _, u, m, j⟩ := h
  apply replace
  rintro E _ ⟨y, v⟩ g
  constructor
  · rintro ⟨_, _, _, b, l⟩
    obtain ⟨rfl, rfl⟩ := d (join_comm l) (join_comm j) b (i _ m)
    have e : v = u := join_cancel l j
    exact ⟨_, World.empty, rfl, e.symm ▸ m, l⟩
  · rintro ⟨_, _, _, b, l⟩
    exact ⟨_, World.empty, rfl, i _ b, l⟩

def deposit (P : Fam 𝔸 X (Heap 𝔸)) (k : X → Meter 𝔸 → Cmd 𝔸 Z) (n : Meter 𝔸) :=
  seq (run false (addPart P)) fun y => k y.1 (push y.2.dom n)

def withdraw (P : Fam 𝔸 X (Heap 𝔸)) (k : X → Meter 𝔸 → Cmd 𝔸 Z) (n : Meter 𝔸) :=
  seq (run false (removePart P)) fun y => k y.1 (pop y.2.dom n)

theorem matched {R : X → Fam 𝔸 Unit (Heap 𝔸)} (k : Meter 𝔸 → Cmd 𝔸 Z) (n : Meter 𝔸)
    (h : s.1.Knows s.2) (av : ∃ x v, v ∈ P.sat x ∧ ∃ u, Join s.2 v u)
    (i : ∀ x, P.sat x ⊆ (R x).sat ()) (d : ∀ x, (R x).Determinate) :
    deposit P (fun x => withdraw (R x) (fun _ => k)) n s = wait (k n) s := by
  rw [← HeapTest.matched (k n) h av i d, ← forget_add, tag]
  apply Ans.congrBind
  rintro _ ⟨⟨x, u⟩, E, w⟩ ⟨_, _, _, _, a, j, _⟩
  change withdraw (R x) _ _ _ = seq (run false (giveOut (R x))) _ _
  rw [← forget_remove, tag]
  apply Ans.congrBind
  rintro _ ⟨⟨_, v⟩, F, g⟩ ⟨_, _, _, _, _, b, l⟩
  have e : g = s.2 := (d x (join_comm l) (join_comm j) b (i x a)).2
  subst g
  have : v = u := join_cancel l j
  subst v
  simp only [pop_push]

def reset (P : Fam 𝔸 Unit (Heap 𝔸)) (k : Meter 𝔸 → Cmd 𝔸 Z) :=
  withdraw P fun _ => deposit P fun _ => k

theorem absorb {P Q : Fam 𝔸 Unit (Heap 𝔸)} (k : Meter 𝔸 → Cmd 𝔸 Z) (n : Meter 𝔸)
    (h : s.1.Knows s.2) (i : P.sat () ⊆ Q.sat ()) (d : Q.Determinate)
    (j : ∃ w, giveOut P ∅ s.2 () w) :
    reset P (reset Q k) n s = reset Q k n s := by
  unfold reset withdraw
  rw [restrictRemove (fun _ => i) d (show ∃ x w, giveOut P ∅ s.2 x w from ⟨(), j⟩)]
  apply Ans.congrBind
  rintro _ ⟨⟨_, v⟩, E, w⟩ ⟨_, a, _, _, _, m, j⟩
  have t := matched (s := (E, w)) (P := P) (R := fun _ => Q)
    (deposit Q fun _ => k) (pop v.dom n) (((known_join j).mp h).2.up a)
    ⟨(), v, m, _, join_comm j⟩ (fun _ => i) (fun _ => d)
  simpa only [withdraw, deposit, wait_seq, wait_run] using t

theorem test_havoc (Q : Assn I Γ) (r : CTm T Γ l .reg) (γ : (I).env Γ) :
    test σ (CTm.havoc Q r) γ = reset ((Q.wk (A := .unit)).fam γ) (test σ r γ) := by
  simp only [CTm.havoc, test, test_wk (𝔸 := 𝔸), reset]
  rfl

end SSA.HeapTest.Depth
