module

public import Silmaril.SSA.RoundNames.Flow.Defs
import Silmaril.Proofs.SSA.RoundNames.Steps
import Silmaril.Proofs.SSA.RoundNames.Table

public section
namespace SSA.Pool.RoundNames.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- One name budget works for all children and the outgoing label. -/
theorem tick_bound (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {σ τ : Cfg 𝔸 S W Fml X} {B d : Finset 𝔸} {l}
    (atStep : Tick M sem σ τ B l) (bound : Supports (↑d : Set 𝔸) (own σ)) :
    Supports (↑(d ∪ B ∪ l.given) : Set 𝔸) (own τ) ∧ l.names ⊆ d ∪ B ∪ l.given := by
  rcases atStep with ⟨_, _, h, _⟩ | ⟨rfl, rfl, _, _, _, h⟩
  · obtain ⟨state, label⟩ := BStep.supports hw hm hi h bound
    exact ⟨state, MvLbl.supports_iff.mp label⟩
  · simpa [MvLbl.given, MvLbl.names] using own_move bound h

/-- No restriction on the number of forks or the length of the run.
The hypotheses are needed only through the prefix in question. -/
theorem prefix_bound (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {σ : ℕ → Cfg 𝔸 S W Fml X} {B : ℕ → Finset 𝔸} {l : ℕ → MvLbl 𝔸 W Fml X} {d : Finset 𝔸}
    (init : Supports (↑d : Set 𝔸) (own (σ 0))) (n : ℕ)
    (ticks : ∀ i < n, Tick M sem (σ i) (σ (i+1)) (B i) (l i)) :
    Supports (↑(budget d B l n) : Set 𝔸) (own (σ n)) ∧
      ∀ i < n, (l i).names ⊆ budget d B l (i+1) := by
  induction n with
  | zero => exact ⟨init, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨prev, earlier⟩ := ih (fun i h => ticks i (Nat.lt_succ_of_lt h))
    obtain ⟨last, names⟩ := tick_bound hw hm hi (ticks n (Nat.lt_succ_self n)) prev
    refine ⟨last, fun i h => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h' | rfl
    · exact earlier _ h'
    · exact names

theorem budget_mem {B : ℕ → Finset 𝔸} {l : ℕ → MvLbl 𝔸 W Fml X} {d : Finset 𝔸}
    (w : 𝔸) (n : ℕ) :
    w ∈ budget d B l n ↔ w ∈ d ∨ ∃ i < n, w ∈ B i ∨ w ∈ (l i).given := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    rw [budget, Finset.mem_union, Finset.mem_union, ih]
    constructor
    · rintro (((h | ⟨i, h, has⟩) | h) | h)
      · exact .inl h
      · exact .inr ⟨i, h.trans (Nat.lt_succ_self n), has⟩
      · exact .inr ⟨n, Nat.lt_succ_self n, .inl h⟩
      · exact .inr ⟨n, Nat.lt_succ_self n, .inr h⟩
    · rintro (h | ⟨i, h, has⟩)
      · exact .inl (.inl (.inl h))
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h' | rfl
      · exact .inl (.inl (.inr ⟨i, h', has⟩))
      · exact has.imp_left Or.inr

private theorem deposit_no_take (l : MvLbl 𝔸 W Fml X) :
    deposited l = ∅ ∨ l.given = ∅ := by
  cases l with
  | quiet | cont => exact .inl rfl
  | node x => cases x <;> first | exact .inl rfl | exact .inr rfl

/-- (N) A name neither present initially nor minted here cannot
occur in any private slot or deposit before an earlier receipt. -/
theorem no_first_deposit (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {σ : ℕ → Cfg 𝔸 S W Fml X} {B : ℕ → Finset 𝔸} {l : ℕ → MvLbl 𝔸 W Fml X} {w : 𝔸}
    (init : Apart w (σ 0)) (n : ℕ) (ticks : ∀ i ≤ n, Tick M sem (σ i) (σ (i+1)) (B i) (l i))
    (fresh : ∀ i ≤ n, w ∉ B i) (received : ∀ i < n, w ∉ (l i).given) :
    Apart w (σ n) ∧ w ∉ deposited (l n) := by
  obtain ⟨d, avoid, bound⟩ := init
  have state := (prefix_bound hw hm hi bound n (fun i h => ticks i h.le)).1
  have absent : w ∉ budget d B l n := by
    intro has
    rcases (budget_mem w n).mp has with h | ⟨i, lt, h | h⟩
    · exact avoid h
    · exact fresh i lt.le h
    · exact received i lt h
  refine ⟨⟨_, absent, state⟩, ?_⟩
  rcases deposit_no_take (l n) with empty | empty
  · simp only [empty, Finset.notMem_empty, not_false_eq_true]
  · have names := (tick_bound hw hm hi (ticks n le_rfl) state).2
    rw [empty, Finset.union_empty] at names
    exact fun h => (Finset.mem_union.mp (names (deposited_subset _ h))).elim absent (fresh n le_rfl)

theorem apart_out {w : 𝔸} {σ : Cfg 𝔸 S W Fml X} {t x p}
    (clean : Apart w σ) (out : σ.out.val t = some (x, p)) :
    w ∉ (MvLbl.cont t x p (σ.tok.val t)).given := by
  obtain ⟨d, avoid, bound⟩ := clean
  obtain ⟨key, value, part⟩ := Cfg.supports_out bound out
  have tok : supp (σ.tok.val t) ⊆ d := Cfg.supp_tok_val (σ := own σ) bound
  exact fun h => avoid (Finset.union_subset (Finset.singleton_subset_iff.mpr key)
    (Finset.union_subset value (Finset.union_subset part tok)) h)

end SSA.Pool.RoundNames.Proofs
