module

public import Silmaril.Logic.Lem.Classes.Resolution.Bound.Defs
public import Silmaril.Logic.Lem.Classes.Grouping.Thms

/-! # Default steps decrease rank. Ordinary steps consume a rigid constructor. -/

public section
namespace Silmaril.Logic.Lem.Classes.Proofs.Bound
open Core Inference Search

variable {F : Fragment} {N n m : Nat}

private theorem first_candidates (f : (g : Goal n) → Search (Evidence F g)) (g : Goal n)
    (rs : List (Entry F)) : first f g rs = first f g (candidates rs g.cls) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.profile.cls = g.cls
    · have : candidates (r :: rs) g.cls = r :: candidates rs g.cls := by simp [candidates, h]
      rw [this, first, first, ih]
    · have : candidates (r :: rs) g.cls = candidates rs g.cls := by simp [candidates, h]
      have miss : r.match? g = none := by simp [Entry.match?, h]
      rw [this, first, miss]
      exact ih

theorem class_order {rs ss : List (Entry F)} (h : ∀ c, candidates rs c = candidates ss c)
    (g : Goal n) (k : Nat) :
    resolve rs k g = resolve ss k g := by
  induction k generalizing g with
  | zero =>
    obtain ⟨c, a⟩ := g
    cases a <;> rfl
  | succ k ih =>
    have step : first (resolve rs k) g rs = first (resolve ss k) g ss := by
      rw [first_candidates _ _ rs, first_candidates _ _ ss, h, funext ih]
    obtain ⟨c, a⟩ := g
    cases a <;> first | exact step | rfl

private theorem le_maximum {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hit
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih hit) (Nat.le_max_right ..)

private theorem occurs_height (a : Ty m) (σ : Fin m → Ty n) (i : Fin m)
    (h : i.val ∈ parameters ⟨m, a⟩) :
    height (σ i) + (if isParam a then 0 else 1) ≤ height (a.subst σ) := by
  simp only [parameters, instantiate, Nat.zero_add] at h
  induction a with
  | param j =>
    have eq : i = j := Fin.ext (by simpa [Pattern.encode, Mono.vars] using h)
    subst j
    simp [Ty.subst, isParam]
  | bool | nat => simp [Pattern.encode, Mono.vars] at h
  | list a ih =>
    simp [Pattern.encode, Mono.vars, List.ofFn_succ] at h
    have := ih h
    simp only [Ty.subst, height, isParam, Bool.false_eq_true, ↓reduceIte]
    omega
  | prod a b ha hb | arr a b ha hb =>
    simp [Pattern.encode, Pattern.arrow, Mono.vars, List.ofFn_succ] at h
    simp only [Ty.subst, height, isParam, Bool.false_eq_true, ↓reduceIte]
    rcases h with hl | hr
    · have := ha hl
      omega
    · have := hb hr
      omega
  | named c ns ts ih =>
    simp only [Pattern.encode, Mono.vars, List.mem_flatten, List.mem_ofFn] at h
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h
    have := ih j hj
    have sub := le_maximum (xs := List.ofFn fun u => height ((ts u).subst σ)) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    simp only [Ty.subst, mappedArgs_eq, height, isParam, Bool.false_eq_true, ↓reduceIte]
    omega

variable {rank : Class → Fin N} {rs : List (Entry F)} {g : Goal n}

private theorem positive {a : Ty n} (h : isParam a = false) : 0 < height a := by
  cases a <;> simp [isParam, height] at * <;> omega

private theorem flat_rigid {a : Ty m} (h : flat a = true) : isParam a = false := by
  cases a <;> first | rfl | cases h

theorem premise_bound (h : RankedDefaults rs rank) {r : Entry F} (hr : r ∈ rs)
    (σ : r.Args n) (hn : isParam (r.result σ).arg = false) (i : r.Index) :
    bound rank (r.premise σ i) < bound rank (r.result σ) := by
  let p := r.profile.spec.needs.get i
  let a := r.profile.spec.plain.body
  let c := r.profile.cls
  change bound rank ⟨p.cls, σ p.param⟩ < bound rank ⟨c, a.subst σ⟩
  change isParam (a.subst σ) = false at hn
  unfold bound
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  by_cases hp : isParam (σ p.param) = true
  · simp [hp]
  rw [ite_eq_right hp]
  have hh := occurs_height a σ p.param (r.valid.2.2.2 p.param)
  by_cases hd : r.profile.isDefault = true
  · have hc : (rank p.cls).val < (rank c).val := h r hr hd p (List.get_mem ..)
    have he : height (σ p.param) - 1 ≤ height (a.subst σ) - 1 := by omega
    have := Nat.mul_le_mul_right N he
    omega
  · have flatHead : flat a = true := by simpa only [hd, Bool.false_eq_true, ↓reduceIte] using r.valid.1
    simp only [flat_rigid flatHead, Bool.false_eq_true, ↓reduceIte] at hh
    have ht := positive (Bool.eq_false_iff.mpr hp)
    have he : height (σ p.param) - 1 + 1 ≤ height (a.subst σ) - 1 := by omega
    have := Nat.mul_le_mul_right N he
    rw [Nat.succ_mul] at this
    have := (rank p.cls).isLt
    omega

private theorem all_decides {k : Nat} {β : Fin k → Type} (f : ∀ i, Search (β i))
    (h : ∀ i, f i ≠ .exhausted) : Search.all f ≠ .exhausted := by
  induction k with
  | zero => simp [Search.all]
  | succ k ih =>
    rw [Search.all]
    cases hx : f 0 with
    | exhausted => exact (h 0 hx).elim
    | missing => simp
    | found x =>
      dsimp only
      have hs := ih (fun i => f i.succ) (fun i => h i.succ)
      cases he : Search.all (fun i => f i.succ) <;> first | exact (hs he).elim | simp

private theorem first_decides (f : (g : Goal n) → Search (Evidence F g))
    (rs : List (Entry F))
    (h : ∀ r ∈ rs, ∀ σ, r.result σ = g → ∀ i, f (r.premise σ i) ≠ .exhausted) :
    Search.first f g rs ≠ .exhausted := by
  induction rs with
  | nil => simp [Search.first]
  | cons r rest ih =>
    have hr := ih (fun q hq => h q (by simp [hq]))
    rw [Search.first]
    cases r.match? g with
    | none => exact hr
    | some x =>
      obtain ⟨σ, eq⟩ := x
      have ha := all_decides _ (h r (by simp) σ eq)
      dsimp only
      cases he : Search.all (fun i => f (r.premise σ i)) with
      | exhausted => exact (ha he).elim
      | missing => exact hr
      | found _ => simp

theorem decides (h : RankedDefaults rs rank) {k : Nat} (hk : bound rank g ≤ k) :
    resolve rs k g ≠ .exhausted := by
  induction k generalizing g with
  | zero =>
    obtain ⟨c, a⟩ := g
    cases a <;> simp [resolve, bound, isParam] at *
  | succ k ih =>
    have step (hn : isParam g.arg = false) : Search.first (resolve rs k) g rs ≠ .exhausted := by
      apply first_decides
      intro r hr σ eq i
      have ht := premise_bound h hr σ (eq.symm ▸ hn) i
      rw [eq] at ht
      exact ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ht hk))
    obtain ⟨c, a⟩ := g
    cases a <;> first | exact step rfl | simp [resolve]

theorem derives (h : RankedDefaults rs rank) {k : Nat} (hk : bound rank g ≤ k) :
    Derivable rs g ↔ ∃ e, resolve rs k g = .found e := by
  constructor
  · intro hg
    cases he : resolve rs k g with
    | found e => exact ⟨e, rfl⟩
    | missing => exact (resolve_missing he hg).elim
    | exhausted => exact (decides h hk he).elim
  · rintro ⟨e, he⟩
    exact (resolve_selected he).derivable

theorem registers {k : Nat} (h : RankedDefaults rs rank) (r : Entry F)
    (hk : Search.bound rank (r.result Ty.param) ≤ k) :
    let prior := overlapTable rs r.profile
    let head := r.result Ty.param
    ∃ old, register rs k r = some (r :: rs, old) ∧
      ((¬ Derivable prior head ∧ old = none) ∨ ∃ e : Evidence F head,
        Selected prior e ∧ old = e.root.filter (fun q => !q.profile.isDefault)) := by
  have ranked : RankedDefaults (overlapTable rs r.profile) rank :=
    fun q hq => h q (List.mem_filter.mp hq).1
  dsimp only
  unfold register
  cases he : resolve (overlapTable rs r.profile) k (r.result Ty.param) with
  | exhausted => exact (decides ranked hk he).elim
  | missing => exact ⟨none, rfl, .inl ⟨resolve_missing he, rfl⟩⟩
  | found e => exact ⟨_, rfl, .inr ⟨e, resolve_selected he, rfl⟩⟩

private theorem all_blocked {k : Nat} {β : Fin k → Type} (f : ∀ i, Search (β i))
    (hp : 0 < k) (h : f ⟨0, hp⟩ = .exhausted) : Search.all f = .exhausted := by
  cases k with
  | zero => cases hp
  | succ k =>
    change f 0 = .exhausted at h
    rw [Search.all, h]

theorem blocked (r : Entry F) (σ : r.Args n) (he : r.result σ = g) (hn : isParam g.arg = false)
    (hp : 0 < r.profile.spec.needs.length) (cycle : r.premise σ ⟨0, hp⟩ = g) (k : Nat) :
    resolve (r :: rs) k g = .exhausted := by
  induction k with
  | zero =>
    obtain ⟨c, a⟩ := g
    cases a <;> first | rfl | cases hn
  | succ k ih =>
    have hx : resolve (r :: rs) k (r.premise σ ⟨0, hp⟩) = .exhausted := by rw [cycle, ih]
    have hs := all_blocked (fun j => resolve (r :: rs) k (r.premise σ j)) hp hx
    have step : Search.first (resolve (r :: rs) k) g (r :: rs) = .exhausted := by
      rw [Search.first, r.match_complete he]
      dsimp only
      rw [hs]
    obtain ⟨c, a⟩ := g
    cases a <;> first | exact step | cases hn

open Grouping
variable {keys : List (Entry (origins F))}

theorem indexed_ranked (h : Table rs keys) (hr : RankedDefaults rs rank) :
    RankedDefaults keys rank := by
  induction h with
  | nil => simp [RankedDefaults]
  | cons r _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact hr r (by simp)
    · exact ih (fun a ha => hr a (by simp [ha])) z hm

theorem table_complete (h : Table rs keys) : table rs = some ⟨keys, h⟩ := by
  induction h with
  | nil => rfl
  | cons r valid ok h ih => simp [table, valid, ih]; exact ok

theorem choose_isSome (h : Table rs keys) (hr : RankedDefaults rs rank)
    {k : Nat} (hk : bound rank g ≤ k) :
    (choose rs k (carrier g) g.arg).isSome ↔ Derivable keys g := by
  obtain ⟨c, a⟩ := g
  unfold choose
  rw [table_complete h]
  dsimp only [bind, Option.bind, carrier]
  split
  · rename_i e he
    have hs := resolve_selected he
    obtain ⟨q, hq⟩ := h.restorable hs
    erw [hq.complete]
    exact iff_of_true rfl hs.derivable
  · rename_i no
    have : ¬ Derivable keys ⟨c, a⟩ := by
      intro d
      obtain ⟨p, he⟩ := (derives (indexed_ranked h hr) hk).mp d
      exact no p he
    exact iff_of_false (by simp) this

theorem choose_complete {shape} {p : Evidence F g} (h : Choice rs shape p)
    (hr : RankedDefaults rs rank) {k : Nat} (hk : bound rank ⟨g.cls, shape⟩ ≤ k) :
    choose rs k g shape = some ⟨p, h⟩ := by
  obtain ⟨keys, ht, e, hs, hp⟩ := h
  have he := (resolve_iff (decides (indexed_ranked ht hr) hk)).mpr hs
  unfold choose
  rw [table_complete ht]
  dsimp only [bind, Option.bind]
  split
  · rename_i e' he'
    cases Search.found.inj (he.symm.trans he')
    rw [hp.complete]
    rfl
  · rename_i no
    exact (no e he).elim

end Silmaril.Logic.Lem.Classes.Proofs.Bound
