module

public import Silmaril.Proofs.SSA.RAInterference.Interpolate
import Mathlib.Tactic.Linarith

/-! Decode timestamps within an occupied segment back to its endpoint. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

def middle (m : Msg n V) : ℚ := (m.start + m.time) / 2

theorem halves (h : m.start < m.time) : m.start < middle m ∧ middle m < m.time := by
  unfold middle
  constructor <;> linarith

def Point (μ : Mem n V) (i : Fin n) (t u : ℚ) :=
  ∃ m ∈ μ, m.loc = i ∧ m.start < t ∧ t ≤ m.time ∧ m.time = u

def Decodes (μ : Mem n V) (b a : View n) := ∀ i, Point μ i (b i) (a i)

theorem Point.order {i t u s r} (v : ValidMem μ) (h : Point μ i t u) (k : Point μ i s r)
    (le : t ≤ s) : u ≤ r := by
  obtain ⟨m, hm, key, lt, _, rfl⟩ := h
  obtain ⟨d, hd, loc, _, hi, rfl⟩ := k
  by_cases eq : m = d
  · subst m; exact le_rfl
  rcases v.apart m hm d hd (key.trans loc.symm) eq with l | l
  · exact l.trans (v.segment _ hd).le
  · exact (lt.not_ge (le.trans (hi.trans l))).elim

theorem self_decode (v : ValidMem μ) (h : Down μ a) : Decodes μ a a := by
  intro i
  obtain ⟨m, hm, key, tm, _⟩ := h i
  exact ⟨m, hm, key, (v.segment _ hm).trans_eq tm, tm.ge, tm⟩

theorem Decodes.low (h : Decodes μ b a) : b ≤ a := by
  intro i
  obtain ⟨_, _, _, _, le, eq⟩ := h i
  exact le.trans_eq eq

theorem Decodes.join (v : ValidMem μ) (h : Decodes μ a b) (k : Decodes μ c w) :
    Decodes μ (a ⊔ c) (b ⊔ w) := by
  intro i
  change Point μ i (max _ _) (max _ _)
  rcases le_total (a i) (c i) with le | le
  · rw [max_eq_right le, max_eq_right (Point.order v (h i) (k i) le)]; exact k i
  · rw [max_eq_left le, max_eq_left (Point.order v (k i) (h i) le)]; exact h i

-- Upper halves form the synthetic opening memory. Lower halves are
-- reserved exclusively for publications by the program.
def Upper (μ : Mem n V) (d : Msg n V) :=
  Down μ d.view ∧ ∃ m ∈ μ, d.loc = m.loc ∧ d.val = m.val ∧ d.start = middle m ∧
    d.time = m.time ∧ m.view ≤ d.view

def Lower (γ μ : Mem n V) (d : Msg n V) :=
  ∃ m ∈ μ, d.loc = m.loc ∧ d.val = m.val ∧ d.start = m.start ∧
    d.time = middle m ∧ Decodes γ d.view m.view

theorem Upper.more (sub : μ ⊆ ρ) (h : Upper μ d) : Upper ρ d := by
  obtain ⟨hd, m, hm, rest⟩ := h
  exact ⟨Proofs.more sub hd, m, sub hm, rest⟩

theorem Lower.more {γ} (sub : μ ⊆ ρ) (h : Lower γ μ d) : Lower γ ρ d := by
  obtain ⟨m, hm, rest⟩ := h
  exact ⟨m, sub hm, rest⟩

def Below (γ : Mem n V) (b a : View n) := ∃ c, Decodes γ a c ∧ b ≤ c

theorem Below.bound (v : ValidMem μ) (h : Below μ b a) (k : Decodes μ c w) (le : a ≤ c) :
    b ≤ w := by
  obtain ⟨r, hr, low⟩ := h
  exact low.trans fun i => Point.order v (hr i) (k i) (le i)

theorem replay_get {γ : Mem n V} (v : ValidMem γ) (sub : μ ⊆ γ)
    (rep : Upper μ d ∨ Lower γ μ d) (h : Below γ b a) (can : a d.loc ≤ d.time) :
    ∃ m ∈ μ, m.loc = d.loc ∧ m.val = d.val ∧ b m.loc ≤ m.time ∧
      Below γ (b ⊔ m.view) (a ⊔ d.view) := by
  have dec : ∃ m ∈ μ, m.loc = d.loc ∧ m.val = d.val ∧
      ∃ r, Decodes γ d.view r ∧ r d.loc = m.time ∧ m.view ≤ r := by
    rcases rep with ⟨hv, m, hm, key, val, _, tm, lo⟩ | ⟨m, hm, key, val, _, _, hd⟩
    · exact ⟨m, hm, key.symm, val.symm, _, self_decode v (more sub hv), tm, lo⟩
    · exact ⟨m, hm, key.symm, val.symm, m.view, hd, congrArg m.view key, le_rfl⟩
  obtain ⟨m, hm, loc, val, r, rep, tm, low⟩ := dec
  obtain ⟨s, hs, le⟩ := h
  have order := Point.order v (hs d.loc) (rep d.loc) can
  exact ⟨m, hm, loc, val, (congrArg b loc).le.trans ((le _).trans (order.trans_eq tm)),
    _, hs.join v rep, sup_le_sup le low⟩

end SSA.RAInterference.Proofs
