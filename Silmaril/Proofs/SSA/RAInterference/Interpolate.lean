module

public import Silmaril.SSA.RAInterference.Exact.Defs
public import Silmaril.Proofs.SSA.RAInterference.Sufficiency

/-! Interpolate comparable downward views by changing one coordinate at a time. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

theorem advances (wr : Publishes μ a m) : a < m.view := by
  refine lt_of_le_of_ne ?_ (fun eq => wr.advance.ne (congrFun eq _))
  intro i
  by_cases eq : i = m.loc
  · subst i; exact wr.advance.le
  · rw [wr.update, Function.update_of_ne eq]

theorem executes_placed (r : Executes w x p a xs) : Placed w x p a xs := by
  induction r with
  | stop le => exact .skip (.done le)
  | skip _ ih => exact .skip ih
  | get m hit can _ ih => exact .get m hit can ih
  | put m wr _ ih => exact .put m wr.new (advances wr).le ih

theorem nonempty (r : Executes w x p a xs) : xs ≠ [] := by cases r <;> simp

/-- One downward step. No program is required to perform these extra steps. -/
structure Tick (μ : Mem n V) (a b : View n) : Prop where
  down : Down μ b
  step : ∃ m ∈ μ, a m.loc < m.time ∧ b = Function.update a m.loc m.time

private theorem smallest (S : Mem n V) (h : S.Nonempty) :
    ∃ m ∈ S, ∀ d ∈ S, d.view ≤ m.view → m.view ≤ d.view := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at h
  | @insert m S no ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨d, hd, low⟩ := ih ne
      by_cases le : m.view ≤ d.view
      · refine ⟨m, by simp, fun e he cmp => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h
        · exact le_rfl
        · exact le.trans (low e h (cmp.trans le))
      · exact ⟨d, by simp [hd], fun e he cmp =>
          low e ((Finset.mem_insert.mp he).resolve_left (fun eq => le (eq ▸ cmp))) cmp⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

private noncomputable def ahead (μ : Mem n V) (a b : View n) : Mem n V :=
  letI := Classical.propDecidable
  μ.filter (fun m => a m.loc < m.time ∧ m.view ≤ b)

private theorem in_ahead : m ∈ ahead μ a b ↔ m ∈ μ ∧ a m.loc < m.time ∧ m.view ≤ b := by
  classical simp [ahead]

/-- Picking a minimal advancing message avoids assuming that unrelated
locations' timestamps share a total order. A tie on a causal edge
would put a strictly nonminimal message on a cycle. -/
theorem interpolate (v : ValidMem μ) (ha : Down μ a) (hb : Down μ b) (le : a ≤ b) :
    Relation.ReflTransGen (Tick μ) a b := by
  classical
  generalize bound : (ahead μ a b).card = k
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    by_cases eq : a = b
    · subst b; exact .refl
    have ne : (ahead μ a b).Nonempty := by
      by_contra no
      apply eq
      apply le_antisymm le
      intro i
      obtain ⟨m, hm, key, tm, low⟩ := hb i
      by_contra! gt
      exact no ⟨m, in_ahead.mpr ⟨hm, by simpa [key, tm] using gt, low⟩⟩
    obtain ⟨m, hit, least⟩ := smallest _ ne
    obtain ⟨hm, gt, below⟩ := in_ahead.mp hit
    let c := a ⊔ m.view
    have hc := join_down ha (v.causal _ hm)
    have step : c = Function.update a m.loc m.time := by
      funext i
      by_cases same : i = m.loc
      · subst i; rw [Function.update_self]; exact max_eq_right gt.le
      rw [Function.update_of_ne same]
      apply max_eq_left
      by_contra! lt
      obtain ⟨d, hd, key, tm, low⟩ := v.causal m hm i
      have mem : d ∈ ahead μ a b := in_ahead.mpr ⟨hd, by rwa [key, tm], low.trans below⟩
      have views := le_antisymm low (least d mem low)
      have diff : d ≠ m := fun eq => same (key.symm.trans (congrArg Msg.loc eq))
      have f : Edge μ m d := ⟨hm, hd, diff.symm, by rw [key, tm]⟩
      have g : Edge μ d m := ⟨hd, hm, diff, congrFun views _⟩
      obtain ⟨l, hl, lk, lt, _⟩ := ha m.loc
      exact gt.not_ge ((v.minimal m (.tail (.single f) g) l hl lk).trans_eq lt)
    have drop : (ahead μ c b).card < k := by
      rw [← bound]
      apply Finset.card_lt_card
      apply lt_of_le_of_ne
      · intro d hd
        obtain ⟨hd, lt, l⟩ := in_ahead.mp hd
        exact in_ahead.mpr ⟨hd, le_sup_left.trans_lt lt, l⟩
      · intro eq
        exact (in_ahead.mp (eq.symm ▸ hit)).2.1.not_ge le_sup_right
    exact .head ⟨hc, m, hm, gt, step⟩ (ih _ drop hc (sup_le le below) rfl)

end SSA.RAInterference.Proofs
