module

public import Silmaril.Wasm.Wax.Full.Conditions.Bounded
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Complete

@[expose] public section

/-! # Proofs: partial evaluation is sound, and complete on full configurations

Proofs of the `evalPartial` theorems of `Silmaril.Wasm.Wax.Full.Conditions.Thms`. Soundness
is by `Cond.rec`, matching `evalPartial` and `eval` case by case: `evalPartial` answers only
from bindings `ρ` holds, which an extension keeps. Completeness is by induction on
`WellFormed`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.PartialEval

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

section
variable (vs : Vars) {ρ ρ' : Config} (hx : ρ.Extends ρ')
include hx

theorem sound (c : Cond) : ∀ b, evalPartial ρ c = .known b → eval vs ρ' c = b := by
  apply Cond.rec
    (motive_1 := fun c => ∀ b, evalPartial ρ c = .known b → eval vs ρ' c = b)
    (motive_2 := fun l =>
      (∀ b, andPartial (evalPartialList ρ l) = .known b → evalAll vs ρ' l = b) ∧
      (∀ b, orPartial (evalPartialList ρ l) = .known b → evalAny vs ρ' l = b))
  · intro v b h
    simp only [evalPartial] at h
    split at h
    · next r heq => cases h; simp [eval, hx _ _ heq]
    · cases h
  · intro _ b h; cases h
  · intro _ _ _ b h; cases h
  · intro l ih b h; exact ih.1 b h
  · intro l ih b h; exact ih.2 b h
  · intro c ih b h
    simp only [evalPartial] at h
    split at h
    · next b' heq => cases h; simp [eval, ih b' heq]
    · cases h
  · intro op a b iha ihb r h
    cases a <;> cases b <;> rw [evalPartial.eq_def] at h <;> rw [eval.eq_def] <;>
      (try simp only at h) <;> (try simp only)
    all_goals first
      | (cases h; rfl)
      | (split at h
         · next r' heq => rw [hx _ _ heq]; cases h; rfl
         · cases h)
      | (split at h
         · next x y hxa hyb => cases h; rw [iha x hxa, ihb y hyb]
         · cases h)
  · exact ⟨fun b h => by cases h; rfl, fun b h => by cases h; rfl⟩
  · intro c l ihc ihl
    constructor
    · intro b h
      simp only [evalPartialList] at h
      cases hc : evalPartial ρ c with
      | unknown =>
        rw [hc] at h
        simp only [andPartial] at h
        split at h
        · next hl => cases h; simp [evalAll, ihl.1 false hl]
        · cases h
        · cases h
      | known v =>
        rw [hc] at h
        have hv := ihc v hc
        cases v with
        | false => simp only [andPartial] at h; cases h; simp [evalAll, hv]
        | true => simp only [andPartial] at h; simp [evalAll, hv, ihl.1 b h]
    · intro b h
      simp only [evalPartialList] at h
      cases hc : evalPartial ρ c with
      | unknown =>
        rw [hc] at h
        simp only [orPartial] at h
        split at h
        · next hl => cases h; simp [evalAny, ihl.2 true hl]
        · cases h
        · cases h
      | known v =>
        rw [hc] at h
        have hv := ihc v hc
        cases v with
        | true => simp only [orPartial] at h; cases h; simp [evalAny, hv]
        | false => simp only [orPartial] at h; simp [evalAny, hv, ihl.2 b h]

end

/-- A configuration's outcomes are fixed by `fixedOutcomes` for every extension. -/
theorem fixedOutcomes_sound (vs : Vars) {ρ ρ' : Config} (hx : ρ.Extends ρ') (conds : List Cond)
    (v : List Bool) (h : fixedOutcomes conds ρ = some v) : outcomes vs conds ρ' = v := by
  simp only [fixedOutcomes] at h
  split at h
  · next hall =>
    simp only [Option.some.injEq] at h
    subst h
    simp only [outcomes, List.map_map]
    apply List.map_congr_left
    intro c hc
    have hk : (evalPartial ρ c).isKnown = true := List.all_eq_true.mp hall _ (List.mem_map_of_mem hc)
    cases he : evalPartial ρ c with
    | unknown => rw [he] at hk; cases hk
    | known b => simp [Partial.value!, he, sound vs hx c b he]
  · cases h

/-! ## Completeness on configurations binding every variable at its kind -/

/-- `ρ` binds every variable of `vs` to one of its regions. -/
def Covers (vs : Vars) (ρ : Config) : Prop :=
  ∀ x i, vs.lookup x = some i → ∃ r ∈ regions i, ρ.lookup x = some r

theorem evalPartialList_eq (ρ : Config) (l : List Cond) : evalPartialList ρ l = l.map (evalPartial ρ) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [evalPartialList, ih]

theorem andPartial_known (vs : Vars) (ρ : Config) (l : List Cond)
    (h : ∀ c ∈ l, evalPartial ρ c = .known (eval vs ρ c)) :
    andPartial (evalPartialList ρ l) = .known (evalAll vs ρ l) ∧
      orPartial (evalPartialList ρ l) = .known (evalAny vs ρ l) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons c l ih =>
    have hc := h c (by simp)
    obtain ⟨h1, h2⟩ := ih (fun c' hc' => h c' (by simp [hc']))
    simp only [evalPartialList, hc, evalAll, evalAny]
    cases eval vs ρ c <;> simp [andPartial, orPartial, h1, h2]

theorem evalPartial_nonLiteral (ρ : Config) (op : CmpOp) {a b : Cond}
    (ha : isLiteral a = false) (hb : isLiteral b = false) :
    evalPartial ρ (.cmp op a b) = match evalPartial ρ a, evalPartial ρ b with
      | .known x, .known y => .known (cmpBool op x y)
      | _, _ => .unknown := by
  cases a <;> cases b <;> simp_all [isLiteral] <;> (rw [evalPartial.eq_def]; rfl)

theorem complete (vs : Vars) (ρ : Config) (hcov : Covers vs ρ) {c : Cond}
    (hc : WellFormed vs c) : evalPartial ρ c = .known (eval vs ρ c) := by
  induction hc with
  | @var v i hl hk =>
    obtain ⟨r, hr, hρ⟩ := hcov _ _ hl
    simp only [regions, hk, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [evalPartial, eval, hρ]
  | and _ ih => simp only [evalPartial, eval]; exact (andPartial_known vs ρ _ ih).1
  | or _ ih => simp only [evalPartial, eval]; exact (andPartial_known vs ρ _ ih).2
  | not _ ih => simp [evalPartial, eval, ih]
  | @verL op v x y z i hl hk _ =>
    obtain ⟨r, hr, hρ⟩ := hcov _ _ hl
    simp only [regions, hk, List.mem_map] at hr
    obtain ⟨r', _, rfl⟩ := hr
    simp [evalPartial, eval, hρ]
  | @verR op v x y z i hl hk _ =>
    obtain ⟨r, hr, hρ⟩ := hcov _ _ hl
    simp only [regions, hk, List.mem_map] at hr
    obtain ⟨r', _, rfl⟩ := hr
    simp [evalPartial, eval, hρ]
  | @strL op v s i _ hl hk _ =>
    obtain ⟨r, hr, hρ⟩ := hcov _ _ hl
    simp only [regions, hk, List.mem_map] at hr
    obtain ⟨r', _, rfl⟩ := hr
    simp [evalPartial, eval, hρ]
  | @strR op v s i _ hl hk _ =>
    obtain ⟨r, hr, hρ⟩ := hcov _ _ hl
    simp only [regions, hk, List.mem_map] at hr
    obtain ⟨r', _, rfl⟩ := hr
    simp [evalPartial, eval, hρ]
  | verVer => simp [evalPartial, eval]
  | strStr _ => simp [evalPartial, eval]
  | @bool op a b _ ha hb _ _ iha ihb =>
    rw [evalPartial_nonLiteral ρ op ha hb, iha, ihb,
      Complete.eval_nonLiteral vs ρ op ha hb]

/-! ## Every numbered combination covers the variables -/

theorem lookup_append_one {β : Type} (l : List (String × β)) (x y : String) (b : β) :
    (l ++ [(y, b)]).lookup x = match l.lookup x with
      | some c => some c
      | none => if x = y then some b else none := by
  induction l with
  | nil =>
    by_cases h : x = y
    · subst h; simp
    · have : (x == y) = false := by simpa using h
      simp [List.lookup_cons, this, h]
  | cons p l ih =>
    obtain ⟨z, c⟩ := p
    by_cases h : x = z
    · subst h; simp
    · have : (x == z) = false := by simpa using h
      simp [List.lookup_cons, this, ih]

theorem regions_ne_nil (i : VarInfo) : 0 < (regions i).length := by
  obtain ⟨k, ss, vv⟩ := i
  cases k <;> simp [regions, stringRegions, versionRegions] <;> omega

/-- The invariant of `decode`'s fold: `acc` binds exactly the variables of `pre`, each to
one of its regions. -/
def Inv (pre : Vars) (acc : Config) : Prop :=
  ∀ x, (pre.lookup x = none → acc.lookup x = none) ∧
    ∀ i, pre.lookup x = some i → ∃ r ∈ regions i, acc.lookup x = some r

theorem Inv.push {pre : Vars} {acc : Config} (h : Inv pre acc) (y : String) (i0 : VarInfo)
    (r0 : Region) (hr0 : r0 ∈ regions i0) : Inv (pre ++ [(y, i0)]) (acc ++ [(y, r0)]) := by
  intro x
  rw [lookup_append_one, lookup_append_one]
  obtain ⟨hn, hs⟩ := h x
  cases hp : pre.lookup x with
  | some i =>
    obtain ⟨r, hr, ha⟩ := hs i hp
    refine ⟨fun h => by simp at h, fun i' hi' => ?_⟩
    simp only [Option.some.injEq] at hi'
    subst hi'
    exact ⟨r, hr, by simp [ha]⟩
  | none =>
    by_cases hxy : x = y
    · subst hxy
      refine ⟨fun h => by simp at h, fun i' hi' => ?_⟩
      simp only [ite_true, Option.some.injEq] at hi'
      subst hi'
      exact ⟨r0, hr0, by simp [hn hp]⟩
    · refine ⟨fun _ => by simp [hn hp, hxy], fun i' hi' => ?_⟩
      simp [hxy] at hi'

theorem decode_inv (vs : Vars) : ∀ (pre : Vars) (acc : Config) (k : Nat), Inv pre acc →
    Inv (pre ++ vs) (vs.foldl Complete.step (acc, k)).1 := by
  induction vs with
  | nil => intro pre acc k h; simpa using h
  | cons xi vs ih =>
    intro pre acc k h
    simp only [List.foldl_cons]
    have hlen := regions_ne_nil xi.2
    have hmem : (regions xi.2)[k % (regions xi.2).length]! ∈ regions xi.2 := by
      rw [getElem!_pos (regions xi.2) _ (Nat.mod_lt _ hlen)]
      exact List.getElem_mem _
    have := ih (pre ++ [xi]) _ (k / (regions xi.2).length) (h.push xi.1 xi.2 _ hmem)
    simpa [Complete.step] using this

/-- Every numbered combination binds every variable to one of its regions. -/
theorem decode_covers (vs : Vars) (k : Nat) : Covers vs (decode vs k) := by
  have := decode_inv vs [] [] k (fun x => ⟨fun _ => rfl, fun i h => by cases h⟩)
  intro x i h
  rw [Complete.decode_eq]
  exact (this x).2 i (by simpa using h)

theorem complete_decode (vs : Vars) (k : Nat) {c : Cond} (hc : WellFormed vs c) :
    evalPartial (decode vs k) c = .known (eval vs (decode vs k) c) :=
  complete vs _ (decode_covers vs k) hc

/-- On a numbered combination, the scanned conditions' outcomes are all fixed. -/
theorem fixedOutcomes_decode {conds : List Cond} {vs : Vars} (hscan : conds.foldlM scan [] = .ok vs)
    (k : Nat) : fixedOutcomes conds (decode vs k) = some (outcomes vs conds (decode vs k)) := by
  have hall : ∀ c ∈ conds, evalPartial (decode vs k) c = .known (eval vs (decode vs k) c) :=
    fun c hc => complete_decode vs k (Complete.wellFormed_of_scan hscan c hc)
  have hk : ((conds.map (evalPartial (decode vs k))).all Partial.isKnown) = true := by
    simp only [List.all_map, List.all_eq_true, Function.comp_apply]
    intro c hc
    simp [hall c hc, Partial.isKnown]
  simp only [fixedOutcomes, hk, ↓reduceIte, outcomes, List.map_map, Option.some.injEq]
  apply List.map_congr_left
  intro c hc
  simp [hall c hc, Partial.value!]

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.PartialEval
