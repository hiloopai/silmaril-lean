module

public import Silmaril.SSA.AssertionCompleteness.Defs
import Silmaril.Proofs.SSA.AssertionCompleteness.Observation

public section

namespace Silmaril.SSA.AssertionCompleteness.Proofs

open _root_.SSA
open Nat.Partrec (Code)

theorem bounded_iff (c : Code) (n : ℕ) : (c.eval n).Dom ↔ ∃ k, (c.evaln k n).isSome := by
  rw [Code.eval_eq_rfindOpt, Nat.rfindOpt_dom]
  simp [Option.isSome_iff_exists]

private noncomputable def round (c : Code) (v k : Val ℕ) : model.T (PUnit ⊕ Val ℕ) :=
  Tree.ret (probe c v k)

private theorem zero_val {Γ : Ctx sig} (γ : model.env Γ) :
    model.val (Tm.pop (S := sig) (.inl (.num 0)) .unit) γ = .num 0 := by
  rw [Ref.Model.val.eq_2]
  rfl

private theorem closed_den (c : Code) (γ : model.env []) :
    (closed c).den γ = (search c).den (γ, .num 0) := by
  simp only [closed, Ref.RTm.den, zero_val]

private theorem pair_val (c : Code) (γ : model.env [V, V]) :
    model.val (Tm.pop (S := sig) (.inr c) (.pair (.var (.s .z)) (.var .z))) γ =
      probe c γ.1.2 γ.2 := by
  rw [Ref.Model.val.eq_2, Ref.Model.val.eq_5, Ref.Model.val.eq_1, Ref.Model.val.eq_1]
  rfl

private theorem body_eq (c : Code) (γ : model.env [V]) : (body c).den γ = round c γ.2 := by
  funext k
  simp only [body, Ref.RTm.den, pair_val, Ref.Model.val.eq_1, Ref.Model.val.eq_4]
  unfold round
  cases probe c γ.2 k <;> rfl

private theorem search_eq (c : Code) (γ : model.env [V]) :
    (search c).den γ = Tree.dagger (round c γ.2) (.num 0) := by
  simp only [search, Ref.RTm.den, zero_val]
  change Tree.bind (Tree.dagger ((body c).den γ) (.num 0)) Tree.ret = _
  rw [Tree.bind_ret, body_eq]

private theorem at_fuel (c : Code) (v : Val ℕ) (k : ℕ) :
    Tree.dagger (round c v) (.num k) =
      if (c.evaln k (number v)).isSome then Tree.ret .unit
      else Tree.dagger (round c v) (.num (k + 1)) := by
  rw [Tree.dagger_fix, round, Tree.ret_bind]
  unfold probe
  change Sum.elim Tree.ret _ (if (c.evaln k (number v)).isSome then _ else _) = _
  split <;> rfl

theorem search_halts (c : Code) (γ : model.env [V]) (h : (c.eval (number γ.2)).Dom) :
    (search c).den γ = Tree.ret .unit := by
  rw [search_eq]
  obtain ⟨k, hk⟩ := (bounded_iff ..).mp h
  have reach : ∀ d n, n + d = k → Tree.dagger (round c γ.2) (.num n) = Tree.ret .unit := by
    intro d
    induction d with
    | zero =>
      intro n hn
      have : n = k := hn
      rw [this, at_fuel, ite_eq_left hk]
    | succ d ih =>
      intro n hn
      rw [at_fuel]
      split
      · rfl
      · exact ih (n + 1) (by omega)
  exact reach k 0 (by omega)

theorem search_diverges (c : Code) (γ : model.env [V]) (h : ¬ (c.eval (number γ.2)).Dom) :
    (search c).den γ = ⊥ := by
  rw [search_eq]
  apply bot_unique
  apply Tree.dagger_le (round c γ.2) (φ := fun _ => ⊥)
  intro k
  have hn : ¬ (c.evaln (number k) (number γ.2)).isSome :=
    fun hh => h ((bounded_iff ..).mpr ⟨_, hh⟩)
  simp [Tree.dagF, round, probe, hn, Tree.ret_bind]

private theorem search_shape (c : Code) (γ : model.env [V]) :
    (search c).den γ = Tree.ret .unit ∨ (search c).den γ = ⊥ := by
  by_cases h : (c.eval (number γ.2)).Dom
  · exact .inl (search_halts c γ h)
  · exact .inr (search_diverges c γ h)

theorem never_iff (c : Code) : Never c ↔ ¬ (c.eval 0).Dom := by
  unfold Never
  have hf (γ : model.env []) : (closed c).den γ = Tree.ret .unit ∨ (closed c).den γ = ⊥ := by
    rw [closed_den]
    exact search_shape c _
  rw [equivalent_iff _ hf (fun γ => .inr (spin_den γ))]
  constructor
  · intro h dom
    have e := h PUnit.unit ⟨SepAlg.emp, trivial⟩
    rw [spin_den, closed_den] at e
    exact Tree.bot_ne_ret _ (e.symm.trans (search_halts c (.unit, .num 0) dom))
  · intro h γ _
    rw [spin_den, closed_den]
    exact search_diverges c (γ, .num 0) h

theorem always_iff (c : Code) : Always c ↔ ∀ n, (c.eval n).Dom := by
  unfold Always
  rw [equivalent_iff _ (search_shape c) (fun _ => .inl rfl)]
  constructor
  · intro h n
    by_contra hn
    have e := h (.unit, .num n) ⟨SepAlg.emp, trivial⟩
    exact Tree.bot_ne_ret _ ((search_diverges c (.unit, .num n) hn).symm.trans e)
  · exact fun h γ _ => search_halts c γ (h _)

theorem hard (r : ℕ × ℕ → ℕ → Bool) (hr : Computable₂ r) :
    (fun x => ∀ n, ∃ k, r (x, n) k = true) ≤₀ (fun c : Code => ∀ n, (c.eval n).Dom) := by
  let f (p : ℕ × ℕ) (k : ℕ) := cond (r p k) (some 0) (none : Option ℕ)
  have hf : Computable₂ f := Computable.cond hr (Computable.const _) (Computable.const _)
  have hs := (Partrec.rfindOpt hf).comp Computable.unpair
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hs)
  refine ⟨Code.curry c, Code.primrec₂_curry.to_comp.comp (Computable.const _) Computable.id, ?_⟩
  intro x
  simp [Code.eval_curry, hc, Nat.rfindOpt_dom, f]

theorem re_down {α β : Type} [Primcodable α] [Primcodable β] {p : α → Prop} {q : β → Prop}
  (red : p ≤₀ q) (hq : REPred q) : REPred p := by
  obtain ⟨f, comp, eq⟩ := red
  have h : REPred (fun a => q (f a)) := Partrec.comp hq comp
  exact h.of_eq (fun a => (eq a).symm)
end Silmaril.SSA.AssertionCompleteness.Proofs
