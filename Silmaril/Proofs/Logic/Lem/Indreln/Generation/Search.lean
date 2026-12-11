module

public import Silmaril.Logic.Lem.Indreln.Generation.Search.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Proofs

open Core

private theorem bind_ok {α β E : Type} {x : Except E α} {f : α → Except E β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem gather_ok {k : Nat} {E : Type} {α : Fin k → Type} {f : ∀ j, Except E (α j)}
    {a : ∀ j, α j} (h : gather f = .ok a) (j : Fin k) : f j = .ok (a j) := by
  induction k with
  | zero => exact j.elim0
  | succ _ ih =>
      obtain ⟨b, hb, rest⟩ := bind_ok h
      obtain ⟨bs, hbs, ha⟩ := bind_ok rest
      cases Except.ok.inj ha
      cases j using Fin.cases with
      | zero => exact hb
      | succ i => exact ih hbs i

theorem mem_combinations {k : Nat} {α : Fin k → Type}
    (f : ∀ j, List (α j)) (x : ∀ j, α j) : x ∈ combinations f ↔ ∀ j, x j ∈ f j := by
  induction k with
  | zero =>
      exact ⟨fun _ j => j.elim0,
        fun _ => List.mem_singleton.mpr (funext fun j => j.elim0)⟩
  | succ _ ih =>
      simp only [combinations, List.mem_flatMap, List.mem_map, ih]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩ j
        cases j using Fin.cases with
        | zero => exact ha
        | succ i => exact hb i
      · exact fun h => ⟨x 0, h 0, Fin.tail x, fun i => h i.succ, Fin.cons_self_tail x⟩

variable {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m} (M : Model F)

theorem bindVar_eq {a : Ty n} (t : Term F Γ a) (ρ : Env δ Γ) (j : Fin d)
    {y : Val δ (Γ j)} (h : bindVar j t (t.eval M δ ρ) = some y) : ρ j = y := by
  cases t <;> simp only [bindVar, reduceCtorEq] at h
  rename_i k
  split at h
  · subst k
    exact Option.some.inj h
  · cases h

theorem bindings_unique (r : Rule F σ) {q : Inputs T σ δ r.head.rel} {ρ η : Env δ r.locals.types}
    (h : bindings r q = .ok ρ) (fits : Fits q (r.head.fact M δ η).2) : η = ρ := by
  funext j
  have hj := gather_ok h j
  dsimp only at hj
  split at hj
  next x he =>
    obtain ⟨_, k, _, _, hk, _⟩ := List.findSome?_eq_some_iff.mp he
    obtain ⟨z, hz, hb⟩ := Option.bind_eq_some_iff.mp hk
    have ev := congrFun fits k
    rw [hz] at ev
    change z = (r.head.args k).eval M δ η at ev
    subst z
    exact (bindVar_eq M _ η j hb).trans (Except.ok.inj hj)
  next => cases hj

variable (eqs : EqualArgs T σ δ)

private def Good (q : Inputs T σ δ i) (w : Witness T δ B i) : Prop :=
  ∃ xs, check M eqs w = some xs ∧ Fits q xs

private def Exact (rec : Search T δ B) : Prop :=
  ∀ i q ws, rec i q = .ok ws → ∀ w, w ∈ ws ↔ Good M eqs q w

private theorem good_node (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel)
    (ρ : Env δ (clause B k).locals.types) (sub : ∀ j, Witness T δ B (child (clause B k) j).rel) :
    Good M eqs q (.node k ρ sub) ↔
      guards M δ ρ (clause B k).premise = true ∧ Fits q ((clause B k).head.fact M δ ρ).2 ∧
        ∀ j, Good M eqs (ground ((child (clause B k) j).fact M δ ρ).2) (sub j) := by
  constructor
  · rintro ⟨xs, hw, hf⟩
    obtain ⟨hg, hs, rfl⟩ := (node_iff M eqs k ρ sub xs).mp hw
    exact ⟨hg, hf, fun j => ⟨_, hs j, rfl⟩⟩
  · rintro ⟨hg, hf, hs⟩
    refine ⟨_, (node_iff M eqs k ρ sub _).mpr ⟨hg, ?_, rfl⟩, hf⟩
    intro j
    obtain ⟨xs, hw, hfit⟩ := hs j
    exact hw.trans (congrArg some hfit.symm)

private theorem step_spec {rec : Search T δ B} (ok : Exact M eqs rec)
    (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel) {ws}
    (h : step M eqs rec k q = .ok ws) :
    (∀ w ∈ ws, Good M eqs q w) ∧
    (∀ ρ sub, Good M eqs q (.node k ρ sub) → Witness.node k ρ sub ∈ ws) := by
  unfold step at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨ρ, hb, hs⟩ := bind_ok h
  let r := clause B k
  let xs := (r.head.fact M δ ρ).2
  have hf : agrees eqs (some (fun j => (q j).getD (xs j))) xs = true ↔ Fits q xs :=
    decide_eq_true_iff.trans ⟨Option.some.inj, congrArg some⟩
  split at hs
  · rename_i enabled
    obtain ⟨choices, hall, he⟩ := bind_ok hs
    cases Except.ok.inj he
    constructor
    · intro w hw
      obtain ⟨sub, hsub, rfl⟩ := List.mem_map.mp hw
      refine (good_node M eqs k q ρ sub).mpr ⟨enabled.1, hf.mp enabled.2, ?_⟩
      exact fun j => (ok _ _ _ (gather_ok hall j) _).mp ((mem_combinations _ _).mp hsub j)
    · intro η sub hg
      obtain ⟨_, hfit, hc⟩ := (good_node M eqs k q η sub).mp hg
      have := bindings_unique M _ hb hfit
      subst η
      apply List.mem_map_of_mem
      exact (mem_combinations _ _).mpr fun j => (ok _ _ _ (gather_ok hall j) _).mpr (hc j)
  · rename_i disabled
    cases Except.ok.inj hs
    refine ⟨fun _ hm => (List.not_mem_nil hm).elim, fun η sub hg => ?_⟩
    obtain ⟨hg, hfit, _⟩ := (good_node M eqs k q η sub).mp hg
    have := bindings_unique M _ hb hfit
    subst η
    exact (disabled ⟨hg, hf.mpr hfit⟩).elim

private theorem branch_good {rec : Search T δ B} (ok : Exact M eqs rec)
    (k : Slot B) (q : Inputs T σ δ i) {ws} (h : branch M eqs rec k q = .ok ws) :
    ∀ w ∈ ws, Good M eqs q w := by
  unfold branch at h
  split at h
  · subst i
    exact (step_spec M eqs ok k q h).1
  · cases Except.ok.inj h
    exact fun _ hw => (List.not_mem_nil hw).elim

private theorem run_exact (fuel : Nat) : Exact M eqs (run M eqs B fuel) := by
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ k ih =>
      intro i q ws h w
      obtain ⟨bs, hall, he⟩ := bind_ok h
      cases Except.ok.inj he
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨j, _, hj⟩
        exact branch_good M eqs ih j q (gather_ok hall j) w hj
      · cases w with
        | node j ρ sub =>
            intro hw
            have hj := gather_ok hall j
            simp only [branch, ↓reduceDIte] at hj
            exact ⟨j, List.mem_finRange j, (step_spec M eqs ih j q hj).2 ρ sub hw⟩

theorem run_iff {k : Nat} {q : Inputs T σ δ i} {ws} (h : run M eqs B k i q = .ok ws)
    (w : Witness T δ B i) : w ∈ ws ↔ ∃ xs, check M eqs w = some xs ∧ Fits q xs :=
  run_exact M eqs k i q ws h w

private theorem step_instances {rec : Search T δ B} {prev : Forest T δ B}
    (ok : ∀ i q ws, rec i q = .ok ws → prev i q = ws)
    (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel) {ws}
    (h : step M eqs rec k q = .ok ws) : instances M prev k q = ws := by
  unfold step at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨ρ, hb, hs⟩ := bind_ok h
  let r := clause B k
  let xs := (r.head.fact M δ ρ).2
  have hf : agrees eqs (some (fun j => (q j).getD (xs j))) xs = true ↔ Fits q xs :=
    decide_eq_true_iff.trans ⟨Option.some.inj, congrArg some⟩
  have ha : (guards M δ ρ r.premise = true ∧ agrees eqs (some (fun j => (q j).getD (xs j))) xs = true) ↔
      Applicable M r q ρ := by
    rw [Applicable, ← rule_iff, hf]
    exact and_congr ⟨fun hg => ⟨hg, fun _ => Set.mem_univ _⟩, And.left⟩ Iff.rfl
  have unique (η) (he : Applicable M r q η) : η = ρ := bindings_unique M _ hb he.2
  unfold instances
  dsimp only
  split at hs
  · rename_i enabled
    obtain ⟨choices, hall, he⟩ := bind_ok hs
    cases Except.ok.inj he
    have existsOne : ∃! η, Applicable M (clause B k) q η := ⟨ρ, ha.mp enabled, unique⟩
    rw [dite_eq_left existsOne, unique _ existsOne.choose_spec.1]
    congr 2
    funext j
    exact ok _ _ _ (gather_ok hall j)
  · rename_i disabled
    cases Except.ok.inj hs
    apply dite_eq_right
    rintro ⟨η, he, _⟩
    exact disabled (ha.mpr (unique η he ▸ he))

theorem run_derivations {fuel : Nat} {q : Inputs T σ δ i} {ws}
    (h : run M eqs B fuel i q = .ok ws) {d : Nat} (hd : fuel ≤ d) :
    derivations M B d i q = ws := by
  induction fuel generalizing i d with
  | zero => cases h
  | succ fuel ih =>
    cases d with
    | zero => cases hd
    | succ d =>
      obtain ⟨bs, hall, he⟩ := bind_ok h
      cases Except.ok.inj he
      rw [derivations]
      congr 1
      funext k
      have hk := gather_ok hall k
      unfold branch at hk
      split at hk
      · subst i
        simp only [↓reduceDIte]
        exact step_instances M eqs (fun _ _ _ hp => ih hp (Nat.le_of_succ_le_succ hd)) k q hk
      · rename_i hne
        rw [dite_eq_right hne]
        exact Except.ok.inj hk

private theorem gather_succeeds {k : Nat} {E : Type} {α : Fin k → Type}
    {f : ∀ j, Except E (α j)} (h : ∀ j, ∃ a, f j = .ok a) : ∃ xs, gather f = .ok xs := by
  induction k with
  | zero => exact ⟨_, rfl⟩
  | succ k ih =>
      obtain ⟨a, ha⟩ := h 0
      obtain ⟨as, hs⟩ := ih (fun j => h j.succ)
      rw [gather, ha, hs]
      exact ⟨_, rfl⟩

theorem bindVar_some {a : Ty n} (t : Term F Γ a) (j : Fin d)
    (h : patternVar t = some j) (x : Val δ a) : (bindVar j t x).isSome := by
  cases t <;> simp only [patternVar, reduceCtorEq] at h
  cases Option.some.inj h
  simp [bindVar]

theorem bindings_cover {r : Rule F σ} {q : Inputs T σ δ r.head.rel} {ρ}
    (h : bindings r q = .ok ρ) : Covers r (fun j => (q j).isSome) := by
  intro k
  have hj := gather_ok h k
  dsimp only at hj
  split at hj
  next x he =>
    obtain ⟨_, j, _, _, hx, _⟩ := List.findSome?_eq_some_iff.mp he
    obtain ⟨z, hz, hb⟩ := Option.bind_eq_some_iff.mp hx
    refine ⟨j, Option.isSome_iff_exists.mpr ⟨z, hz⟩, ?_⟩
    suffices ∀ {a : Ty n} (term : Term F r.locals.types a) (v : Val δ a),
        bindVar k term v = some x → patternVar term = some k from this _ _ hb
    intro a term v hv
    cases term <;> simp only [bindVar, reduceCtorEq] at hv
    split at hv
    · exact congrArg some ‹_›
    · cases hv
  next => cases hj

theorem bindings_exist {r : Rule F σ} {dirs : Directions σ} (hc : Covers r (dirs r.head.rel))
    {q : Inputs T σ δ r.head.rel} (hq : HasInputs dirs q) :
    ∃ ρ, bindings r q = .ok ρ := by
  unfold bindings
  apply gather_succeeds
  intro k
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · rename_i hn
    obtain ⟨j, hi, hj⟩ := hc k
    obtain ⟨x, he⟩ := Option.isSome_iff_exists.mp (hq j hi)
    have hh := List.findSome?_eq_none_iff.mp hn j (List.mem_finRange j)
    rw [he] at hh
    have hb := bindVar_some _ k hj x
    change bindVar k (r.head.args j) x = none at hh
    rw [hh] at hb
    cases hb

theorem terminates (R : Ranking (δ := δ) M B) (fuel : Nat) (q : Inputs T σ δ i)
    (hq : R.domain i q) (hf : R.rank i q < fuel) : ∃ ws, run M eqs B fuel i q = .ok ws := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
      have all : ∀ k, ∃ ws, branch M eqs (run M eqs B f) k q = .ok ws := by
        intro k
        unfold branch
        split
        next e =>
          subst i
          let r := clause B k
          obtain ⟨hc, ρ, hr⟩ := R.bound r (List.get_mem _ k) q hq
          change ∃ ws, step M eqs (run M eqs B f) k q = .ok ws
          unfold step
          dsimp only
          rw [hc, hr]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
          split
          next enabled =>
            have fit : Fits q (r.head.fact M δ ρ).2 :=
              Option.some.inj (of_decide_eq_true enabled.2)
            have childOK (j : Child r) :
                ∃ ws, run M eqs B f (child r j).rel (ground ((child r j).fact M δ ρ).2) = .ok ws := by
              obtain ⟨ha, hd⟩ := R.descends r (List.get_mem _ k) q ρ hq enabled.1 fit j
              exact ih _ ha (lt_of_lt_of_le hd (Nat.lt_succ_iff.mp hf))
            obtain ⟨cs, hcs⟩ := gather_succeeds childOK
            erw [hcs]
            exact ⟨_, rfl⟩
          next => exact ⟨[], rfl⟩
        next => exact ⟨[], rfl⟩
      obtain ⟨bs, hb⟩ := gather_succeeds all
      rw [run, hb]
      exact ⟨_, rfl⟩

end Silmaril.Logic.Lem.Indreln.Generation.Proofs
