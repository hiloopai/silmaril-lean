module

public import Silmaril.SSA.HavocDerivations.Defs

/-! # Bounded heaps as an existential family of thread formulas -/

public section

namespace SSA.HavocDerivations.Proofs

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "I" => model 𝔸

-- A single value naming at most n keys. Neither a linear order on
-- names nor an equivariant choice of a listing is needed.
private def keys : ℕ → sig.Ty
  | 0 => .unit
  | n+1 => .sum .unit (.prod (.base .loc) (keys n))

private noncomputable def formula : (n : ℕ) → (model 𝔸).ty (keys n) → Body 𝔸
  | 0, _ => .emp
  | _+1, .inl _ => .emp
  | n+1, .inr z => .star (.ptAny z.1) (formula n z.2)

private theorem formula_smul (n : ℕ) (π : FinPerm 𝔸) (x : (model 𝔸).ty (keys n)) :
    formula n (π • x) = π • formula n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl u => rfl
    | inr z =>
      change Body.star (.ptAny (π z.1)) (formula n (π • z.2)) = .star (.ptAny (π z.1)) (π • formula n z.2)
      rw [ih]

private noncomputable def shape (n : ℕ) : BodyIn 𝔸 (keys n :: Γ) where
  «at» γ := formula n γ.2
  at_smul π γ := formula_smul n π γ.2

private noncomputable def part (n : ℕ) : Assn I (keys n :: Γ) where
  sat γ := {h | statePart h ∈ (formula n γ.2).sem}
  smul_mem π γ h hh := by
    change statePart (π • h) ∈ (formula n (π • γ.2)).sem
    rw [← smul_statePart, formula_smul]
    exact Body.sem_smul π _ _ hh

private theorem pack {u v w : Heap 𝔸} (j : Join u v w) :
    Join (statePart u) (statePart v) (statePart w) :=
  ⟨j, join_emp _⟩

private theorem token_free (n : ℕ) (x : (model 𝔸).ty (keys n)) {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)}
    (h : p ∈ (formula n x).sem) : p = statePart p.1 ∧ p.1.dom.card ≤ n := by
  induction n generalizing p with
  | zero =>
    obtain rfl := Body.mem_sem_emp.mp h
    exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih =>
    cases x with
    | inl u =>
      obtain rfl := Body.mem_sem_emp.mp h
      exact ⟨rfl, Nat.zero_le _⟩
    | inr z =>
      obtain ⟨s, t, ⟨w, rfl⟩, ht, j⟩ := Body.mem_sem_star.mp h
      have tail := ih z.2 ht
      have j' : Join (Heap.single z.1 w) t.1 p.1 := j.1
      constructor
      · exact join_func j (tail.1 ▸ pack j')
      · rw [Heap.join_dom j', Finset.card_union_of_disjoint j'.1, Heap.single_dom, Finset.card_singleton]
        omega

private theorem represented (n : ℕ) :
    ((shape (𝔸 := 𝔸) (Γ := Γ) n).fml 0).assn = liftA T (part n) := by
  apply Assn.ext
  intro γ
  apply Set.ext
  intro p
  constructor
  · rintro ⟨hp, ho⟩
    have t := (token_free n γ.2 hp).1
    exact ⟨t ▸ hp, congrArg Prod.snd t, ho⟩
  · rintro ⟨hh, ht, ho⟩
    have t : p.1 = statePart p.1.1 := Prod.ext rfl ht
    exact ⟨t.symm ▸ hh, ho⟩

private theorem covered (n : ℕ) (u : Heap 𝔸) (size : u.dom.card ≤ n) :
    ∃ x : (model 𝔸).ty (keys n), statePart u ∈ (formula n x).sem := by
  by_cases z : u.dom = ∅
  · have e : u = Heap.empty := by
      apply Heap.ext_val
      funext a
      change u.val a = none
      by_contra hn
      have ha := (u.hdom a).mpr hn
      simp [z] at ha
    subst u
    cases n with
    | zero => exact ⟨(), rfl⟩
    | succ _ => exact ⟨.inl (), rfl⟩
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr z
  have hp := Finset.card_pos.mpr ⟨a, ha⟩
  cases n with
  | zero => omega
  | succ m =>
    have hn : (u.erase a).dom.card ≤ m := by
      rw [Heap.erase_dom, Finset.card_erase_of_mem ha]
      omega
    obtain ⟨x, hx⟩ := covered m (u.erase a) hn
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp ((u.hdom a).mp ha)
    have eq : (u.erase a).set a w = u := by
      apply Heap.ext_val
      funext b
      by_cases e : b = a <;> simp [Heap.set_val, Heap.erase_val, e, hw]
    have j := Heap.join_single (h := u.erase a) (l := a) (by simp) w
    rw [eq] at j
    exact ⟨.inr (a, x), _, _, ⟨w, rfl⟩, hx, pack (join_comm j)⟩

/-- A heap predicate represented by a standard thread formula determines
the split. This uses precision of the formula on token-free parts. -/
theorem formula_determinate {Q : Assn I Γ} {φ : FmlIn (thr 𝔸) Γ}
    (rep : φ.assn = liftA T Q) : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate := by
  intro γ
  have mem {u : Heap 𝔸} (h : u ∈ Q.sat γ) : statePart u ∈ (thr 𝔸).sem (φ.at γ) := by
    have z : (statePart u, Obs.none) ∈ φ.assn.sat γ := by
      rw [rep]
      exact ⟨h, rfl, rfl⟩
    exact z.1
  rintro w w₁ p₁ w₂ p₂ ⟨⟩ ⟨⟩ j k hu hv
  have eq := thr_precise (φ.at γ) _ _ _ (mem hu) (mem hv) ⟨_, pack j⟩ ⟨_, pack k⟩
  have same : p₁ = p₂ := congrArg Prod.fst eq
  rw [← same] at k
  exact ⟨rfl, join_cancel j k⟩

/-- A single existential value suffices to describe every heap of size
at most n by a precise thread formula. Each witness lists keys only. -/
theorem bounded_cover (n : ℕ) :
    ∃ (A : sig.Ty) (φ : FmlIn (thr 𝔸) (A :: Γ)) (U : Assn I (A :: Γ)),
      φ.assn = liftA T U ∧ ∀ γ u, u ∈ U.ex.sat γ ↔ u.dom.card ≤ n := by
  refine ⟨keys n, (shape n).fml 0, part n, represented n, fun γ u => ?_⟩
  exact ⟨fun ⟨x, hx⟩ => (token_free n x hx).2, covered n u⟩

end SSA.HavocDerivations.Proofs
