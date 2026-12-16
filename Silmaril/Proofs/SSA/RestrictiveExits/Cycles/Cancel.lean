module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Pairs

/-! Cancelling ghost transfers with no change to later name choices. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {s : State 𝔸}
  {P : Fam 𝔸 X (Heap 𝔸)} {Q : Fam 𝔸 Y (Heap 𝔸)}

theorem swapIn : CanSwap s (takeIn P) (takeIn Q) := by
  rintro _ _ _ _ _ _ _ _ ⟨u, m, j, rfl⟩ ⟨v, n, i, rfl⟩
  obtain ⟨g, a, b⟩ := join_assoc (join_comm j) (join_comm i)
  obtain ⟨w, c, d⟩ := join_assoc' b (join_comm a)
  exact ⟨w, ⟨v, n, join_comm c, rfl⟩, u, m, join_comm d, rfl⟩

omit [Infinite 𝔸] in
theorem swapOut : CanSwap s (giveOut P) (giveOut Q) := by
  rintro _ _ _ _ _ _ _ _ ⟨rfl, u, m, j⟩ ⟨rfl, v, n, i⟩
  obtain ⟨g, a, b⟩ := join_assoc' j i
  obtain ⟨w, c, d⟩ := join_assoc (join_comm a) b
  exact ⟨w, ⟨rfl, v, n, d⟩, rfl, u, m, c⟩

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
    (h : ∃ x w, giveOut P ∅ s.2 x w) (k : X → Cmd 𝔸 Z) :
    seq (run false (giveOut P')) k s = seq (run false (giveOut P)) k s := by
  obtain ⟨x, w, _, u, m, j⟩ := h
  apply replace
  intro E _ y g
  constructor
  · rintro ⟨_, _, _, v, n, l⟩
    obtain ⟨rfl, rfl⟩ := d (join_comm l) (join_comm j) n (i _ m)
    exact ⟨_, World.empty, rfl, u, m, j⟩
  · rintro ⟨_, _, _, v, n, l⟩
    exact ⟨_, World.empty, rfl, v, i _ n, l⟩

theorem matched {R : X → Fam 𝔸 Unit (Heap 𝔸)} (k : Cmd 𝔸 Z) (h : s.1.Knows s.2)
    (av : ∃ x v, v ∈ P.sat x ∧ ∃ u, Join s.2 v u)
    (i : ∀ x, P.sat x ⊆ (R x).sat ()) (d : ∀ x, (R x).Determinate) :
    seq (run false (takeIn P)) (fun x => seq (run false (giveOut (R x))) (fun _ => k)) s = wait k s := by
  rw [← seq_assoc, chain_run]
  apply replace
  intro E j _ g
  constructor
  · rintro ⟨_, _, _, _, x, _, _, _, ⟨u, m, a, _⟩, _, v, n, b⟩
    exact ⟨_, World.empty, rfl, rfl, (d x (join_comm b) (join_comm a) n (i _ m)).2⟩
  · rintro ⟨_, _, _, _, rfl⟩
    obtain ⟨B, x, w, t, u, m, a, l⟩ := supply (P := P) j h av
    exact ⟨B, t, B, ∅, x, w, by simp, by simp, ⟨u, m, a, l⟩, rfl, u, i _ m, a⟩

def havoc (P : Fam 𝔸 Unit (Heap 𝔸)) (k : Cmd 𝔸 Z) :=
  seq (run false (giveOut P)) fun _ => seq (run false (takeIn P)) fun _ => k

theorem absorb {P Q : Fam 𝔸 Unit (Heap 𝔸)} (k : Cmd 𝔸 Z) (h : s.1.Knows s.2)
    (i : P.sat () ⊆ Q.sat ()) (d : Q.Determinate) (j : ∃ w, giveOut P ∅ s.2 () w) :
    havoc P (havoc Q k) s = havoc Q k s := by
  unfold havoc
  rw [weaken (fun _ => i) d (show ∃ x w, giveOut P ∅ s.2 x w from ⟨(), j⟩)]
  apply Ans.congrBind
  rintro _ ⟨_, E, w⟩ ⟨_, a, _, _, _, v, m, n⟩
  have l := matched (s := (E, w)) (P := P) (R := fun _ => Q)
    (seq (run false (takeIn Q)) fun _ => k) (((known_join n).mp h).2.up a)
    ⟨(), v, m, _, join_comm n⟩ (fun _ => i) (fun _ => d)
  rwa [wait_seq, wait_run] at l

theorem test_havoc (Q : Assn I Γ) (r : CTm T Γ l .reg) (γ : (I).env Γ) :
    test (CTm.havoc Q r) γ () = havoc ((Q.wk (A := .unit)).fam γ) (test r γ ()) := by
  simp only [CTm.havoc, test, test_wk (𝔸 := 𝔸), havoc]
  rfl

end SSA.HeapTest
