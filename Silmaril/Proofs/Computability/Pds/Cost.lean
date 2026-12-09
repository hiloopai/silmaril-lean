module

public import Silmaril.Computability.Pds.Cost.Defs
public import Silmaril.Proofs.Computability.Pds.Solver
public import Silmaril.Proofs.Computability.Pds.Bridge

public section

namespace Silmaril.Proofs.Computability.Pds.Cost

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Obligation
open Silmaril.Computability.Pds.Solver
open Silmaril.Computability.Pds.Cost

universe u v w

variable {S : Type u} {Γ : Type v} {α : Type w}

@[simp] theorem tick_value (n : Nat) (c : Charged α) : (c.tick n).value = c.value := rfl

@[simp] theorem tick_cost (n : Nat) (c : Charged α) : (c.tick n).cost = c.cost + n := rfl

/-! ## Erasure of the primitives -/

section Primitives

variable [DecidableEq S]

theorem memC_value (cmp : Nat) (x : S) (l : List S) :
    (memC cmp x l).value = decide (x ∈ l) := by
  induction l with
  | nil => simp [memC]
  | cons y l ih =>
    rw [memC]
    by_cases h : x = y
    · simp [h]
    · simp [h, ih]

theorem eqListC_value (cmp : Nat) (l m : List S) :
    (eqListC cmp l m).value = decide (l = m) := by
  induction l generalizing m with
  | nil => cases m <;> simp [eqListC]
  | cons x l ih =>
    cases m with
    | nil => simp [eqListC]
    | cons y m =>
      rw [eqListC]
      by_cases h : x = y
      · simp [h, ih]
      · simp [h]

theorem memSetsC_value (cmp : Nat) (T : List S) (l : List (List S)) :
    (memSetsC cmp T l).value = decide (T ∈ l) := by
  induction l with
  | nil => simp [memSetsC]
  | cons U l ih =>
    rw [memSetsC]
    by_cases h : T = U
    · simp [eqListC_value, h]
    · simp [eqListC_value, h, ih]

theorem canonC_value (cmp : Nat) (T : List S) (states : List S) :
    (canonC cmp T states).value = canon states T := by
  induction states with
  | nil => simp [canonC, canon]
  | cons q rest ih =>
    rw [canonC, canon, List.filter_cons]
    by_cases h : q ∈ T
    · simp only [memC_value, h, decide_true, ite_true, ih, canon]
    · simp only [memC_value, h, decide_false, Bool.false_eq_true, ite_false, ih, canon]

theorem dedupC_value (cmp : Nat) (l : List (List S)) :
    (dedupC cmp l).value = l.dedup := by
  induction l with
  | nil => simp [dedupC]
  | cons T l ih =>
    rw [dedupC]
    by_cases h : T ∈ l
    · have : T ∈ l.dedup := List.mem_dedup.2 h
      simp only [memSetsC_value, ih, this, decide_true, ite_true]
      exact (List.dedup_cons_of_mem h).symm
    · have : T ∉ l.dedup := fun hc => h (List.mem_dedup.1 hc)
      simp only [memSetsC_value, ih, this, decide_false, Bool.false_eq_true, ite_false]
      exact (List.dedup_cons_of_notMem h).symm

end Primitives

/-! ## Erasure of the fold -/

section Fold

variable [DecidableEq S]

theorem joinStartC_value (cmp : Nat) (states : List S) :
    (joinStartC cmp states).value = joinStart states := by
  simp [joinStartC, joinStart, canonC_value]

theorem crossC_value (cmp : Nat) (states : List S) (a : List S) (os : List (List S)) :
    (crossC cmp states a os).value = os.map fun o => canon states (a ++ o) := by
  induction os with
  | nil => simp [crossC]
  | cons o os ih => simp [crossC, canonC_value, ih]

theorem flatCrossC_value (cmp : Nat) (states : List S) (opts acc : List (List S)) :
    (flatCrossC cmp states opts acc).value =
      acc.flatMap fun a => opts.map fun o => canon states (a ++ o) := by
  induction acc with
  | nil => simp [flatCrossC]
  | cons a acc ih => simp [flatCrossC, crossC_value, ih]

theorem joinStepC_value (cmp : Nat) (states : List S) (acc opts : List (List S)) :
    (joinStepC cmp states acc opts).value = joinStep states acc opts := by
  simp [joinStepC, joinStep, dedupC_value, flatCrossC_value]

theorem joinAllC_value (cmp : Nat) (states : List S) {optsC : α → Charged (List (List S))}
    {opts : α → List (List S)} (herase : ∀ a, (optsC a).value = opts a) :
    ∀ (as : List α) (acc : List (List S)),
      (joinAllC cmp states optsC as acc).value = joinAll states opts as acc := by
  intro as
  induction as with
  | nil => intro acc; simp [joinAllC, joinAll]
  | cons a as ih =>
    intro acc
    rw [joinAllC, joinAll]
    simp only [tick_value, ih, herase, joinStepC_value]

end Fold

/-! ## Erasure of the obligation table -/

section Table

variable [DecidableEq S] [DecidableEq Γ]

theorem tableLookupC_value (cmp : Nat) (q : S) (tab : Table S) :
    (tableLookupC cmp q tab).value = tableLookup tab q := by
  induction tab with
  | nil => simp [tableLookupC, tableLookup]
  | cons entry rest ih =>
    obtain ⟨p, Ts⟩ := entry
    rw [tableLookupC, tableLookup]
    by_cases h : p = q
    · simp [h]
    · simp [h, ih]

theorem edgesFromC_value (cmp : Nat) (q : S) (γ : Γ) (es : List (Edge S Γ)) :
    (edgesFromC cmp q γ es).value = es.filter fun e => e.source == q && e.letter == γ := by
  induction es with
  | nil => simp [edgesFromC]
  | cons e es ih =>
    rw [edgesFromC, List.filter_cons]
    by_cases h : (e.source == q && e.letter == γ) = true
    · simp [h, ih]
    · simp only [h, Bool.not_eq_true] at *
      simp [ih]

theorem edgesFromC_value_edges (cmp : Nat) (A : Automaton S Γ) (q : S) (γ : Γ) :
    (edgesFromC cmp q γ A.edges).value = edgesFrom A q γ := by
  rw [edgesFromC_value, edgesFrom]

omit [DecidableEq Γ] in
theorem edgeFoldsC_value (cmp : Nat) (states : List S) (tab : Table S)
    (es : List (Edge S Γ)) :
    (edgeFoldsC cmp states tab es).value =
      es.flatMap fun e => joinAll states (tableLookup tab) e.targets (joinStart states) := by
  induction es with
  | nil => simp [edgeFoldsC]
  | cons e es ih =>
    rw [edgeFoldsC]
    simp only [List.flatMap_cons, ih, joinStartC_value,
      joinAllC_value cmp states (fun t => tableLookupC_value cmp t tab)]

theorem layerEntryC_value (cmp : Nat) (states : List S) (A : Automaton S Γ) (tab : Table S)
    (γ : Γ) (q : S) :
    (layerEntryC cmp states A tab γ q).value =
      ((edgesFrom A q γ).flatMap fun e =>
        joinAll states (tableLookup tab) e.targets (joinStart states)).dedup := by
  rw [layerEntryC]
  simp only [dedupC_value, edgeFoldsC_value, edgesFromC_value_edges]

theorem layerListC_value (cmp : Nat) (states : List S) (A : Automaton S Γ) (tab : Table S)
    (γ : Γ) (qs : List S) :
    (layerListC cmp states A tab γ qs).value =
      qs.map fun q =>
        (q, ((edgesFrom A q γ).flatMap fun e =>
          joinAll states (tableLookup tab) e.targets (joinStart states)).dedup) := by
  induction qs with
  | nil => simp [layerListC]
  | cons q qs ih => simp [layerListC, layerEntryC_value, ih]

theorem layerListC_value_states (cmp : Nat) (states : List S) (A : Automaton S Γ)
    (tab : Table S) (γ : Γ) :
    (layerListC cmp states A tab γ states).value = layer states A tab γ := by
  rw [layerListC_value, layer]

theorem baseTableListC_value (cmp : Nat) (states qs : List S) :
    (baseTableListC cmp states qs).value = qs.map fun q => (q, [canon states [q]]) := by
  induction qs with
  | nil => simp [baseTableListC]
  | cons q qs ih => simp [baseTableListC, canonC_value, ih]

theorem leadTableC_value (cmp : Nat) (states : List S) (A : Automaton S Γ) (w : List Γ) :
    (leadTableC cmp states A w).value = leadTable states A w := by
  induction w with
  | nil =>
    rw [leadTableC, leadTable, baseTable, baseTableListC_value]
  | cons γ w ih =>
    rw [leadTableC, leadTable]
    simp only [ih, layerListC_value_states]

theorem leadSetsDpC_value (cmp : Nat) (states : List S) (A : Automaton S Γ) (q : S)
    (w : List Γ) :
    (leadSetsDpC cmp states A q w).value = leadSetsDp states A q w := by
  rw [leadSetsDpC, leadSetsDp]
  simp only [tableLookupC_value, leadTableC_value]

end Table

/-! ## Erasure of the round -/

section Round

variable {P : Type u} {X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

theorem ruleSetsC_value (cmp : Nat) (states : List (P ⊕ X)) (A : Automaton (P ⊕ X) Γ)
    (r : Rule P Γ) : (ruleSetsC cmp states A r).value = ruleSets states A r := by
  rw [ruleSetsC, ruleSets]
  simp only [joinStartC_value,
    joinAllC_value cmp states (fun tg =>
      leadSetsDpC_value cmp states A (Sum.inl (Target.location tg)) (Target.push tg))]

theorem satCandidatesDpListC_value (cmp : Nat) (states : List (P ⊕ X))
    (A : Automaton (P ⊕ X) Γ) (rs : List (Rule P Γ)) :
    (satCandidatesDpListC cmp states A rs).value =
      rs.flatMap fun r => (ruleSets states A r).map fun T =>
        (⟨Sum.inl r.source, r.pop, T⟩ : Edge (P ⊕ X) Γ) := by
  induction rs with
  | nil => simp [satCandidatesDpListC]
  | cons r rs ih => simp [satCandidatesDpListC, ruleSetsC_value, ih]

theorem satCandidatesDpListC_value_rules (cmp : Nat) (states : List (P ⊕ X))
    (s : System P Γ) (A : Automaton (P ⊕ X) Γ) :
    (satCandidatesDpListC cmp states A s.rules).value = satCandidatesDp states s A := by
  rw [satCandidatesDpListC_value, satCandidatesDp]

theorem eqEdgeC_value (cmp : Nat) (e e' : Edge (P ⊕ X) Γ) :
    (eqEdgeC cmp e e').value = decide (e = e') := by
  obtain ⟨p, γ, T⟩ := e
  obtain ⟨p', γ', T'⟩ := e'
  rw [eqEdgeC]
  by_cases hp : p = p'
  · by_cases hγ : γ = γ'
    · simp [hp, hγ, eqListC_value]
    · simp [hp, hγ]
  · simp [hp]

theorem memEdgesC_value (cmp : Nat) (e : Edge (P ⊕ X) Γ) (es : List (Edge (P ⊕ X) Γ)) :
    (memEdgesC cmp e es).value = decide (e ∈ es) := by
  induction es with
  | nil => simp [memEdgesC]
  | cons e' es ih =>
    rw [memEdgesC]
    by_cases h : e = e'
    · simp [eqEdgeC_value, h]
    · simp [eqEdgeC_value, h, ih]

theorem unionC_value (cmp : Nat) (m l : List (Edge (P ⊕ X) Γ)) :
    (unionC cmp m l).value = l ∪ m := by
  induction l with
  | nil => simp [unionC]
  | cons e l ih =>
    rw [unionC, List.cons_union]
    by_cases h : e ∈ l ∪ m
    · simp only [memEdgesC_value, ih, h, decide_true, ite_true]
      exact (List.insert_of_mem h).symm
    · simp only [memEdgesC_value, ih, h, decide_false, Bool.false_eq_true, ite_false]
      exact (List.insert_of_not_mem h).symm

theorem satStepDpC_value (cmp : Nat) (states : List (P ⊕ X)) (s : System P Γ)
    (A : Automaton (P ⊕ X) Γ) :
    (satStepDpC cmp states s A).value = satStepDp states s A := by
  rw [satStepDpC, satStepDp]
  simp only [unionC_value, satCandidatesDpListC_value_rules]

theorem allMemEdgesC_value (cmp : Nat) (m l : List (Edge (P ⊕ X) Γ)) :
    (allMemEdgesC cmp m l).value = l.all fun e => decide (e ∈ m) := by
  induction l with
  | nil => simp [allMemEdgesC]
  | cons e l ih =>
    rw [allMemEdgesC]
    by_cases h : e ∈ m
    · simp [memEdgesC_value, h, ih]
    · simp [memEdgesC_value, h]

theorem edgesCoveredC_value (cmp : Nat) (A' A : Automaton (P ⊕ X) Γ) :
    (edgesCoveredC cmp A' A).value = EdgesCovered A' A := by
  rw [edgesCoveredC, allMemEdgesC_value, EdgesCovered]
  simp

theorem saturateFixC_value (cmp : Nat) (states : List (P ⊕ X)) (s : System P Γ) :
    ∀ (n : Nat) (A : Automaton (P ⊕ X) Γ),
      (saturateFixC cmp states s A n).value = saturateFix states s A n := by
  intro n
  induction n with
  | zero => intro A; rfl
  | succ n ih =>
    intro A
    rw [saturateFixC, Solver.saturateFix_succ, satStableDp]
    by_cases h : EdgesCovered (satStepDp states s A) A = true
    · simp only [edgesCoveredC_value, satStepDpC_value, h, ite_true]
    · simp only [Bool.not_eq_true] at h
      simp only [edgesCoveredC_value, satStepDpC_value, h, Bool.false_eq_true, ite_false,
        tick_value, ih]

end Round

/-! ## Erasure of the final membership -/

section Accept

variable [DecidableEq S] [DecidableEq Γ]

theorem boolLookupC_value (cmp : Nat) (q : S) (tab : BoolTable S) :
    (boolLookupC cmp q tab).value = boolLookup tab q := by
  induction tab with
  | nil => simp [boolLookupC, boolLookup]
  | cons entry rest ih =>
    obtain ⟨p, b⟩ := entry
    rw [boolLookupC, boolLookup]
    by_cases h : p = q
    · simp [h]
    · simp [h, ih]

omit [DecidableEq Γ] in
theorem acceptBaseListC_value (cmp : Nat) (A : Automaton S Γ) (qs : List S) :
    (acceptBaseListC cmp A qs).value = qs.map fun q => (q, A.final.contains q) := by
  induction qs with
  | nil => simp [acceptBaseListC]
  | cons q qs ih => simp [acceptBaseListC, memC_value, ih]

theorem allTargetsC_value (cmp : Nat) (tab : BoolTable S) (ts : List S) :
    (allTargetsC cmp tab ts).value = ts.all fun t => boolLookup tab t := by
  induction ts with
  | nil => simp [allTargetsC]
  | cons t ts ih =>
    rw [allTargetsC]
    by_cases h : boolLookup tab t = true
    · simp [boolLookupC_value, h, ih]
    · simp only [Bool.not_eq_true] at h
      simp [boolLookupC_value, h]

omit [DecidableEq Γ] in
theorem anyEdgeC_value (cmp : Nat) (tab : BoolTable S) (es : List (Edge S Γ)) :
    (anyEdgeC cmp tab es).value =
      es.any fun e => e.targets.all fun t => boolLookup tab t := by
  induction es with
  | nil => simp [anyEdgeC]
  | cons e es ih =>
    rw [anyEdgeC]
    by_cases h : (e.targets.all fun t => boolLookup tab t) = true
    · simp [allTargetsC_value, h]
    · simp only [Bool.not_eq_true] at h
      simp [allTargetsC_value, h, ih]

theorem acceptLayerListC_value (cmp : Nat) (A : Automaton S Γ) (tab : BoolTable S) (γ : Γ)
    (qs : List S) :
    (acceptLayerListC cmp A tab γ qs).value =
      qs.map fun q =>
        (q, (edgesFrom A q γ).any fun e => e.targets.all fun t => boolLookup tab t) := by
  induction qs with
  | nil => simp [acceptLayerListC]
  | cons q qs ih =>
    rw [acceptLayerListC]
    simp only [anyEdgeC_value, edgesFromC_value_edges, ih, List.map_cons]

theorem acceptLayerListC_value_states (cmp : Nat) (states : List S) (A : Automaton S Γ)
    (tab : BoolTable S) (γ : Γ) :
    (acceptLayerListC cmp A tab γ states).value = acceptLayer states A tab γ := by
  rw [acceptLayerListC_value, acceptLayer]

theorem acceptTableC_value (cmp : Nat) (states : List S) (A : Automaton S Γ) (w : List Γ) :
    (acceptTableC cmp states A w).value = acceptTable states A w := by
  induction w with
  | nil => rw [acceptTableC, acceptTable, acceptBase, acceptBaseListC_value]
  | cons γ w ih =>
    rw [acceptTableC, acceptTable]
    simp only [ih, acceptLayerListC_value_states]

theorem acceptsCheckDpC_value (cmp : Nat) (states : List S) (A : Automaton S Γ) (q : S)
    (w : List Γ) :
    (acceptsCheckDpC cmp states A q w).value = acceptsCheckDp states A q w := by
  rw [acceptsCheckDpC, acceptsCheckDp]
  simp only [boolLookupC_value, acceptTableC_value]

end Accept

/-! ## Erasure of the whole path -/

section Whole

variable {P : Type u} {X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- **The charged path computes the fast solver's decision.** -/
theorem solveAndCheckC_value (cmp : Nat) (states : List (P ⊕ X)) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (fuel : Nat) (q : P ⊕ X) (stack : List Γ) :
    (solveAndCheckC cmp states s A₀ fuel q stack).value =
      acceptsCheckDp states (saturateFix states s A₀ fuel) q stack := by
  rw [solveAndCheckC]
  simp only [acceptsCheckDpC_value, saturateFixC_value]

end Whole

/-! ## Arithmetic for the charge bounds

Every bound below is of the shape `b ^ k * (cmp + 1)` for a budget `b ≥ 2`: a fixed power
of the budget, times the atom-comparison charge. These four lemmas are all the arithmetic
the composition needs. -/

section Arith

variable {b W x y z t k l j n K : Nat}

theorem one_le_pow_mul (hb : 2 ≤ b) (hW : 1 ≤ W) : 1 ≤ b ^ k * W := by
  have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  calc 1 = 1 * 1 := by omega
    _ ≤ b ^ k * W := Nat.mul_le_mul h1 hW

theorem le_pow_mul_self (hb : 2 ≤ b) (k x : Nat) : x ≤ b ^ k * x := by
  calc x = 1 * x := by omega
    _ ≤ b ^ k * x := Nat.mul_le_mul_right _ (Nat.one_le_pow k b (by omega))

theorem pow_mul_mono (hb : 2 ≤ b) (h : k ≤ l) : b ^ k * W ≤ b ^ l * W :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem pow_succ_mul (b k W : Nat) : b ^ (k + 1) * W = b * (b ^ k * W) := by
  rw [Nat.pow_succ, Nat.mul_comm (b ^ k) b, Nat.mul_assoc]

theorem add_le_pow_succ (hb : 2 ≤ b) (hx : x ≤ b ^ k * W) (hy : y ≤ b ^ k * W) :
    x + y ≤ b ^ (k + 1) * W := by
  rw [pow_succ_mul]
  calc x + y ≤ 2 * (b ^ k * W) := by omega
    _ ≤ b * (b ^ k * W) := Nat.mul_le_mul_right _ hb

theorem add3_le_pow (hb : 2 ≤ b) (hx : x ≤ b ^ k * W) (hy : y ≤ b ^ k * W)
    (hz : z ≤ b ^ k * W) : x + y + z ≤ b ^ (k + 2) * W := by
  rw [pow_succ_mul, pow_succ_mul]
  calc x + y + z ≤ 4 * (b ^ k * W) := by omega
    _ = 2 * (2 * (b ^ k * W)) := by omega
    _ ≤ b * (b * (b ^ k * W)) :=
        Nat.mul_le_mul hb (Nat.mul_le_mul_right _ hb)

theorem add4_le_pow (hb : 2 ≤ b) (hx : x ≤ b ^ k * W) (hy : y ≤ b ^ k * W)
    (hz : z ≤ b ^ k * W) (ht : t ≤ b ^ k * W) : x + y + z + t ≤ b ^ (k + 2) * W := by
  rw [pow_succ_mul, pow_succ_mul]
  calc x + y + z + t ≤ 4 * (b ^ k * W) := by omega
    _ = 2 * (2 * (b ^ k * W)) := by omega
    _ ≤ b * (b * (b ^ k * W)) :=
        Nat.mul_le_mul hb (Nat.mul_le_mul_right _ hb)

theorem succ_le_pow_succ (hb : 2 ≤ b) (hn : n ≤ b ^ j) : n + 1 ≤ b ^ (j + 1) := by
  have h : b ^ (j + 1) = b * b ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : 2 * b ^ j ≤ b * b ^ j := Nat.mul_le_mul_right _ hb
  have h3 : 1 ≤ b ^ j := Nat.one_le_pow j b (by omega)
  omega

/-- **The scan bound.** A recursion over a list of length at most `b ^ j` whose every step
costs at most `b ^ k * (cmp + 1)` costs at most `b ^ (j + 1 + k) * (cmp + 1)`. -/
theorem scan_le (hb : 2 ≤ b) (hn : n ≤ b ^ j) (hK : K ≤ b ^ k * W) :
    (n + 1) * K ≤ b ^ (j + 1 + k) * W := by
  calc (n + 1) * K ≤ b ^ (j + 1) * (b ^ k * W) :=
        Nat.mul_le_mul (succ_le_pow_succ hb hn) hK
    _ = b ^ (j + 1 + k) * W := by rw [← Nat.mul_assoc, ← Nat.pow_add]

end Arith

/-! ## The budget, and the charge of the primitives

Each bound is `b ^ k * (cmp + 1)` for a budget `b` that is at least two, at least the number
of ambient states, and at least `2 ^ |states|` — the number of canonical obligation sets,
which is what the solver's own cardinality bound gives. Lengths that can exceed the budget
(an edge list, the pairwise unions before deduplication) are carried as a power `b ^ j`. -/

section PrimitiveCosts

variable [DecidableEq S] {b cmp : Nat}

theorem canon_length_le (states T : List S) : (canon states T).length ≤ states.length := by
  rw [canon]
  exact List.length_filter_le _ _

theorem le_mul_left_self (n x : Nat) : x ≤ (n + 1) * x := by
  calc x = 1 * x := by omega
    _ ≤ (n + 1) * x := Nat.mul_le_mul_right _ (by omega)

theorem small_le {n c x : Nat} (h : x ≤ c + 1) : x ≤ (n + 1) * (c + 1) :=
  le_trans h (le_mul_left_self n (c + 1))

theorem pow_zero_mul (b x : Nat) : x ≤ b ^ 0 * x := by rw [Nat.pow_zero, Nat.one_mul]

theorem memC_cost (hb : 2 ≤ b) (cmp : Nat) (x : S) {j : Nat} {l : List S}
    (hl : l.length ≤ b ^ j) : (memC cmp x l).cost ≤ b ^ (j + 1) * (cmp + 1) := by
  have key : ∀ l : List S, (memC cmp x l).cost ≤ (l.length + 1) * (cmp + 1) := by
    intro l
    induction l with
    | nil => exact small_le (by simp [memC])
    | cons y l ih =>
      rw [memC]
      by_cases h : x = y
      · simp only [h, ite_true, List.length_cons]
        exact small_le (by omega)
      · simp only [h, ite_false, tick_cost, List.length_cons]
        rw [Nat.succ_mul]
        omega
  exact le_trans (key l) (scan_le hb hl (k := 0) (pow_zero_mul b (cmp + 1)))

theorem eqListC_cost (hb : 2 ≤ b) (cmp : Nat) {j : Nat} {l : List S}
    (hl : l.length ≤ b ^ j) (m : List S) :
    (eqListC cmp l m).cost ≤ b ^ (j + 1) * (cmp + 1) := by
  have key : ∀ (l m : List S), (eqListC cmp l m).cost ≤ (l.length + 1) * (cmp + 1) := by
    intro l
    induction l with
    | nil =>
      intro m
      cases m with
      | nil => exact small_le (by simp [eqListC])
      | cons y m => exact small_le (by simp [eqListC])
    | cons x l ih =>
      intro m
      cases m with
      | nil =>
        simp only [eqListC, List.length_cons]
        exact small_le (by omega)
      | cons y m =>
        rw [eqListC]
        by_cases h : x = y
        · simp only [h, ite_true, tick_cost, List.length_cons]
          rw [Nat.succ_mul]
          have := ih m
          omega
        · simp only [h, ite_false, List.length_cons]
          exact small_le (by omega)
  exact le_trans (key l m) (scan_le hb hl (k := 0) (pow_zero_mul b (cmp + 1)))

theorem memSetsC_cost (hb : 2 ≤ b) (cmp : Nat) {T : List S} (hT : T.length ≤ b) {j : Nat}
    {l : List (List S)} (hl : l.length ≤ b ^ j) :
    (memSetsC cmp T l).cost ≤ b ^ (j + 4) * (cmp + 1) := by
  have hstep : ∀ U : List S, (eqListC cmp T U).cost + 1 ≤ b ^ 3 * (cmp + 1) := by
    intro U
    refine add_le_pow_succ hb ?_ (one_le_pow_mul hb (by omega))
    exact eqListC_cost hb cmp (j := 1) (by simpa using hT) U
  have key : ∀ l : List (List S),
      (memSetsC cmp T l).cost ≤ (l.length + 1) * (b ^ 3 * (cmp + 1)) := by
    intro l
    induction l with
    | nil =>
      simp only [memSetsC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons U l ih =>
      rw [memSetsC]
      by_cases h : (eqListC cmp T U).value = true
      · simp only [h, ite_true, List.length_cons]
        exact le_trans (hstep U) (le_mul_left_self _ _)
      · simp only [h, Bool.false_eq_true, ite_false, tick_cost, List.length_cons]
        rw [Nat.succ_mul]
        have := hstep U
        omega
  exact le_trans (key l) (scan_le hb hl (le_refl _))

theorem canonC_cost (hb : 2 ≤ b) (cmp : Nat) {T : List S} (hT : T.length ≤ b ^ 2)
    {states : List S} (hstates : states.length ≤ b) :
    (canonC cmp T states).cost ≤ b ^ 6 * (cmp + 1) := by
  have hstep : ∀ q : S, (memC cmp q T).cost + 1 ≤ b ^ 4 * (cmp + 1) := by
    intro q
    refine add_le_pow_succ hb ?_ (one_le_pow_mul hb (by omega))
    exact memC_cost hb cmp q (j := 2) hT
  have key : ∀ states : List S,
      (canonC cmp T states).cost ≤ (states.length + 1) * (b ^ 4 * (cmp + 1)) := by
    intro states
    induction states with
    | nil =>
      simp only [canonC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons q rest ih =>
      rw [canonC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      have := hstep q
      omega
  exact le_trans (key states) (scan_le hb (j := 1) (by simpa using hstates) (le_refl _))

theorem dedupC_cost (hb : 2 ≤ b) (cmp : Nat) {j : Nat} {l : List (List S)}
    (hl : l.length ≤ b ^ j) (hel : ∀ T ∈ l, T.length ≤ b) :
    (dedupC cmp l).cost ≤ b ^ (2 * j + 6) * (cmp + 1) := by
  have key : ∀ l : List (List S), l.length ≤ b ^ j → (∀ T ∈ l, T.length ≤ b) →
      (dedupC cmp l).cost ≤ (l.length + 1) * (b ^ (j + 5) * (cmp + 1)) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp only [dedupC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons T l ih =>
      intro hlen hall
      have hlT : T.length ≤ b := hall T (by simp)
      have hsub : (dedupC cmp l).value.length ≤ b ^ j := by
        rw [dedupC_value]
        refine le_trans (List.Sublist.length_le (List.dedup_sublist l)) ?_
        refine le_trans ?_ hlen
        simp
      have hmem : (memSetsC cmp T (dedupC cmp l).value).cost + 1 ≤ b ^ (j + 5) * (cmp + 1) :=
        add_le_pow_succ hb (memSetsC_cost hb cmp hlT hsub) (one_le_pow_mul hb (by omega))
      have hih := ih (le_trans (by simp) hlen) fun U hU => hall U (by simp [hU])
      rw [dedupC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  refine le_trans (key l hl hel) ?_
  calc (l.length + 1) * (b ^ (j + 5) * (cmp + 1))
      ≤ b ^ (j + 1 + (j + 5)) * (cmp + 1) := scan_le hb hl (le_refl _)
    _ ≤ b ^ (2 * j + 6) * (cmp + 1) := pow_mul_mono hb (by omega)

end PrimitiveCosts

/-! ## The charge of the fold -/

section FoldCosts

variable [DecidableEq S] {b cmp : Nat}

theorem small_pow_le (hb : 2 ≤ b) {n j k W : Nat} (hn : n ≤ b ^ j) (hjk : j + 1 ≤ k)
    (hW : 1 ≤ W) : n + 1 ≤ b ^ k * W := by
  calc n + 1 ≤ b ^ (j + 1) := succ_le_pow_succ hb hn
    _ = b ^ (j + 1) * 1 := by omega
    _ ≤ b ^ (j + 1) * W := Nat.mul_le_mul_left _ hW
    _ ≤ b ^ k * W := pow_mul_mono hb hjk

theorem joinStartC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) : (joinStartC cmp states).cost ≤ b ^ 7 * (cmp + 1) := by
  rw [joinStartC]
  refine add_le_pow_succ hb ?_ (one_le_pow_mul hb (by omega))
  exact canonC_cost hb cmp (T := ([] : List S)) (by simp) hstates

theorem crossC_cost (hb : 2 ≤ b) (cmp : Nat) {states a : List S}
    (hstates : states.length ≤ b) (ha : a.length ≤ b) {os : List (List S)}
    (hos : os.length ≤ b) (hel : ∀ o ∈ os, o.length ≤ b) :
    (crossC cmp states a os).cost ≤ b ^ 9 * (cmp + 1) := by
  have hstep : ∀ o : List S, o.length ≤ b →
      (canonC cmp (a ++ o) states).cost + (a.length + 1) ≤ b ^ 7 * (cmp + 1) := by
    intro o ho
    refine add_le_pow_succ hb ?_ (small_pow_le hb (j := 1) (by simpa using ha) (by omega)
      (by omega))
    refine canonC_cost hb cmp ?_ hstates
    have : (a ++ o).length ≤ b + b := by simp only [List.length_append]; omega
    calc (a ++ o).length ≤ b + b := this
      _ ≤ b ^ 2 := by
          rw [Nat.pow_two]
          have h2 : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb
          omega
  have key : ∀ os : List (List S), (∀ o ∈ os, o.length ≤ b) →
      (crossC cmp states a os).cost ≤ (os.length + 1) * (b ^ 7 * (cmp + 1)) := by
    intro os
    induction os with
    | nil =>
      intro _
      simp only [crossC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons o os ih =>
      intro hall
      have h1 := hstep o (hall o (by simp))
      have h2 := ih fun o' ho' => hall o' (by simp [ho'])
      rw [crossC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key os hel) (scan_le hb (j := 1) (by simpa using hos) (le_refl _))

theorem crossC_value_length (cmp : Nat) (states a : List S) (os : List (List S)) :
    (crossC cmp states a os).value.length = os.length := by
  rw [crossC_value, List.length_map]

theorem flatCrossC_value_length (cmp : Nat) (states : List S) (opts acc : List (List S)) :
    (flatCrossC cmp states opts acc).value.length = acc.length * opts.length := by
  rw [flatCrossC_value, List.length_flatMap]
  have : (acc.map fun a => (opts.map fun o => canon states (a ++ o)).length)
      = acc.map fun _ => opts.length := by
    apply List.map_congr_left
    intro a _
    rw [List.length_map]
  rw [this, Saturation.sum_map_const]

theorem flatCrossC_value_el (cmp : Nat) (states : List S) (opts acc : List (List S)) :
    ∀ T ∈ (flatCrossC cmp states opts acc).value, T.length ≤ states.length := by
  intro T hT
  rw [flatCrossC_value, List.mem_flatMap] at hT
  obtain ⟨a, -, hT⟩ := hT
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hT
  exact canon_length_le states (a ++ o)

theorem flatCrossC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) {acc opts : List (List S)} (hacc : acc.length ≤ b)
    (haccEl : ∀ a ∈ acc, a.length ≤ b) (hopts : opts.length ≤ b)
    (hoptsEl : ∀ o ∈ opts, o.length ≤ b) :
    (flatCrossC cmp states opts acc).cost ≤ b ^ 12 * (cmp + 1) := by
  have key : ∀ acc : List (List S), (∀ a ∈ acc, a.length ≤ b) →
      (flatCrossC cmp states opts acc).cost ≤ (acc.length + 1) * (b ^ 10 * (cmp + 1)) := by
    intro acc
    induction acc with
    | nil =>
      intro _
      simp only [flatCrossC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons a acc ih =>
      intro hall
      have h1 : (crossC cmp states a opts).cost
          + ((crossC cmp states a opts).value.length + 1) ≤ b ^ 10 * (cmp + 1) := by
        refine add_le_pow_succ hb ?_ ?_
        · exact crossC_cost hb cmp hstates (hall a (by simp)) hopts hoptsEl
        · rw [crossC_value_length]
          exact small_pow_le hb (j := 1) (by simpa using hopts) (by omega) (by omega)
      have h2 := ih fun a' ha' => hall a' (by simp [ha'])
      rw [flatCrossC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key acc haccEl) (scan_le hb (j := 1) (by simpa using hacc) (le_refl _))

theorem joinStepC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) {acc opts : List (List S)} (hacc : acc.length ≤ b)
    (haccEl : ∀ a ∈ acc, a.length ≤ b) (hopts : opts.length ≤ b)
    (hoptsEl : ∀ o ∈ opts, o.length ≤ b) :
    (joinStepC cmp states acc opts).cost ≤ b ^ 13 * (cmp + 1) := by
  rw [joinStepC]
  refine add_le_pow_succ hb (flatCrossC_cost hb cmp hstates hacc haccEl hopts hoptsEl) ?_
  refine le_trans (dedupC_cost hb cmp (j := 2) ?_ ?_) (pow_mul_mono hb (by omega))
  · rw [flatCrossC_value_length]
    calc acc.length * opts.length ≤ b * b := Nat.mul_le_mul hacc hopts
      _ = b ^ 2 := by rw [Nat.pow_two]
  · intro T hT
    exact le_trans (flatCrossC_value_el cmp states opts acc T hT) hstates

theorem joinAllC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b)
    {optsC : α → Charged (List (List S))} {K : Nat} (hK : 13 ≤ K)
    {as : List α} (hoptsCost : ∀ a ∈ as, (optsC a).cost ≤ b ^ K * (cmp + 1))
    (hoptsLen : ∀ a ∈ as, ((optsC a).value).length ≤ b)
    (hoptsEl : ∀ a ∈ as, ∀ T ∈ (optsC a).value, T.length ≤ b)
    (has : as.length ≤ b) {acc : List (List S)} (hacc : acc.length ≤ b)
    (haccEl : ∀ T ∈ acc, T.length ≤ b) :
    (joinAllC cmp states optsC as acc).cost ≤ b ^ (K + 4) * (cmp + 1) := by
  have key : ∀ (as : List α), (∀ a ∈ as, (optsC a).cost ≤ b ^ K * (cmp + 1)) →
      (∀ a ∈ as, ((optsC a).value).length ≤ b) →
      (∀ a ∈ as, ∀ T ∈ (optsC a).value, T.length ≤ b) →
      ∀ (acc : List (List S)), acc.length ≤ b →
      (∀ T ∈ acc, T.length ≤ b) →
      (joinAllC cmp states optsC as acc).cost ≤ (as.length + 1) * (b ^ (K + 2) * (cmp + 1)) := by
    intro as
    induction as with
    | nil =>
      intro _ _ _ acc _ _
      simp only [joinAllC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons a as ih =>
      intro hcost hlen hel acc hacc haccEl
      have hjoin : (joinStepC cmp states acc (optsC a).value).cost ≤ b ^ K * (cmp + 1) :=
        le_trans (joinStepC_cost hb cmp hstates hacc haccEl (hlen a (by simp))
          (hel a (by simp))) (pow_mul_mono hb hK)
      have hstep : (optsC a).cost + (joinStepC cmp states acc (optsC a).value).cost + 1
          ≤ b ^ (K + 2) * (cmp + 1) :=
        add3_le_pow hb (hcost a (by simp)) hjoin (one_le_pow_mul hb (by omega))
      have hnew : ((joinStepC cmp states acc (optsC a).value).value).length ≤ b := by
        rw [joinStepC_value]
        exact le_trans Obligation.joinStep_length_le hsets
      have hnewEl : ∀ T ∈ (joinStepC cmp states acc (optsC a).value).value, T.length ≤ b := by
        intro T hT
        rw [joinStepC_value] at hT
        rw [Obligation.joinStep_canonical T hT]
        exact le_trans (canon_length_le states T) hstates
      have hih := ih (fun a' ha' => hcost a' (by simp [ha']))
        (fun a' ha' => hlen a' (by simp [ha'])) (fun a' ha' => hel a' (by simp [ha'])) _
        hnew hnewEl
      rw [joinAllC]
      simp only [tick_cost, List.length_cons]
      rw [Nat.succ_mul]
      omega
  refine le_trans (key as hoptsCost hoptsLen hoptsEl acc hacc haccEl) ?_
  exact le_trans (scan_le hb (j := 1) (by simpa using has) (le_refl _))
    (pow_mul_mono hb (by omega))

end FoldCosts

/-! ## The charge of the obligation table -/

section TableCosts

variable [DecidableEq S] [DecidableEq Γ] {b cmp : Nat}

omit [DecidableEq Γ] in
theorem tableLookupC_cost (hb : 2 ≤ b) (cmp : Nat) (q : S) {tab : Table S}
    (htab : tab.length ≤ b) : (tableLookupC cmp q tab).cost ≤ b ^ 2 * (cmp + 1) := by
  have key : ∀ tab : Table S,
      (tableLookupC cmp q tab).cost ≤ (tab.length + 1) * (cmp + 1) := by
    intro tab
    induction tab with
    | nil => exact small_le (by simp [tableLookupC])
    | cons entry rest ih =>
      obtain ⟨p, Ts⟩ := entry
      rw [tableLookupC]
      by_cases h : p = q
      · simp only [h, ite_true, List.length_cons]
        exact small_le (by omega)
      · simp only [h, ite_false, tick_cost, List.length_cons]
        rw [Nat.succ_mul]
        omega
  exact le_trans (key tab) (scan_le hb (j := 1) (by simpa using htab) (k := 0)
    (pow_zero_mul b (cmp + 1)))

theorem edgesFromC_cost (hb : 2 ≤ b) (cmp : Nat) (q : S) (γ : Γ) {j : Nat}
    {es : List (Edge S Γ)} (hes : es.length ≤ b ^ j) :
    (edgesFromC cmp q γ es).cost ≤ b ^ (j + 2) * (cmp + 1) := by
  have key : ∀ es : List (Edge S Γ),
      (edgesFromC cmp q γ es).cost ≤ (es.length + 1) * (b * (cmp + 1)) := by
    intro es
    induction es with
    | nil =>
      simp only [edgesFromC, List.length_nil, Nat.zero_add, Nat.one_mul]
      have : 1 * 1 ≤ b * (cmp + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    | cons e es ih =>
      rw [edgesFromC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      have hc : cmp + cmp + 1 ≤ b * (cmp + 1) := by
        have : 2 * (cmp + 1) ≤ b * (cmp + 1) := Nat.mul_le_mul_right _ hb
        omega
      omega
  refine le_trans (key es) ?_
  refine le_trans (scan_le hb hes (k := 1) ?_) (pow_mul_mono hb (by omega))
  rw [Nat.pow_one]

theorem joinAll_table_length (states : List S) (tab : Table S) (ts : List S) :
    (joinAll states (tableLookup tab) ts (joinStart states)).length ≤ 2 ^ states.length :=
  (Obligation.joinAll_nodup_length_le ts (joinStart states) Obligation.joinStart_nodup
    Obligation.joinStart_canonical Obligation.joinStart_length_le).2

theorem joinAll_table_el (states : List S) (tab : Table S) (ts : List S) :
    ∀ T ∈ joinAll states (tableLookup tab) ts (joinStart states), T.length ≤ states.length := by
  intro T hT
  rw [Obligation.joinAll_canonical ts (joinStart states) Obligation.joinStart_canonical T hT]
  exact canon_length_le states T

omit [DecidableEq Γ] in
theorem edgeFoldsC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {tab : Table S}
    (htab : tab.length ≤ b) (htabLen : ∀ q, (tableLookup tab q).length ≤ b)
    (htabEl : ∀ q, ∀ T ∈ tableLookup tab q, T.length ≤ b) {j : Nat}
    {es : List (Edge S Γ)} (hes : es.length ≤ b ^ j)
    (hdeg : ∀ e ∈ es, e.targets.length ≤ b) :
    (edgeFoldsC cmp states tab es).cost ≤ b ^ (j + 20) * (cmp + 1) := by
  have hjoin : ∀ ts : List S, ts.length ≤ b →
      (joinAllC cmp states (fun t => tableLookupC cmp t tab) ts
        (joinStartC cmp states).value).cost ≤ b ^ 17 * (cmp + 1) := by
    intro ts hts
    refine joinAllC_cost hb cmp hstates hsets (K := 13) (by omega)
      (fun t _ => le_trans (tableLookupC_cost hb cmp t htab) (pow_mul_mono hb (by omega)))
      (fun t _ => by rw [tableLookupC_value]; exact htabLen t)
      (fun t _ T hT => by rw [tableLookupC_value] at hT; exact htabEl t T hT) hts ?_ ?_
    · rw [joinStartC_value]
      exact le_trans Obligation.joinStart_length_le hsets
    · intro T hT
      rw [joinStartC_value] at hT
      rw [Obligation.joinStart_canonical T hT]
      exact le_trans (canon_length_le states T) hstates
  have hvalLen : ∀ ts : List S,
      (joinAllC cmp states (fun t => tableLookupC cmp t tab) ts
        (joinStartC cmp states).value).value.length ≤ b := by
    intro ts
    rw [joinAllC_value cmp states (fun t => tableLookupC_value cmp t tab), joinStartC_value]
    exact le_trans (joinAll_table_length states tab ts) hsets
  have key : ∀ es : List (Edge S Γ), (∀ e ∈ es, e.targets.length ≤ b) →
      (edgeFoldsC cmp states tab es).cost ≤ (es.length + 1) * (b ^ 19 * (cmp + 1)) := by
    intro es
    induction es with
    | nil =>
      intro _
      simp only [edgeFoldsC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons e es ih =>
      intro hall
      have h1 : (joinStartC cmp states).cost
          + (joinAllC cmp states (fun t => tableLookupC cmp t tab) e.targets
              (joinStartC cmp states).value).cost
          + ((joinAllC cmp states (fun t => tableLookupC cmp t tab) e.targets
              (joinStartC cmp states).value).value.length + 1) ≤ b ^ 19 * (cmp + 1) := by
        refine add3_le_pow hb
          (le_trans (joinStartC_cost hb cmp hstates) (pow_mul_mono hb (by omega)))
          (hjoin e.targets (hall e (by simp))) ?_
        exact small_pow_le hb (j := 1) (by simpa using hvalLen e.targets) (by omega)
          (by omega)
      have h2 := ih fun e' he' => hall e' (by simp [he'])
      rw [edgeFoldsC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key es hdeg) (scan_le hb hes (le_refl _))

omit [DecidableEq Γ] in
theorem edgeFoldsC_value_length (cmp : Nat) {b : Nat} (states : List S)
    (tab : Table S) (hsets : 2 ^ states.length ≤ b) {j : Nat} {es : List (Edge S Γ)}
    (hes : es.length ≤ b ^ j) :
    (edgeFoldsC cmp states tab es).value.length ≤ b ^ (j + 1) := by
  rw [edgeFoldsC_value, List.length_flatMap]
  refine le_trans (sum_map_le (c := b) ?_) ?_
  · intro e _
    exact le_trans (joinAll_table_length states tab e.targets) hsets
  · calc es.length * b ≤ b ^ j * b := Nat.mul_le_mul_right _ hes
      _ = b ^ (j + 1) := by rw [Nat.pow_succ]

omit [DecidableEq Γ] in
theorem edgeFoldsC_value_el (cmp : Nat) (states : List S) (tab : Table S)
    (es : List (Edge S Γ)) :
    ∀ T ∈ (edgeFoldsC cmp states tab es).value, T.length ≤ states.length := by
  intro T hT
  rw [edgeFoldsC_value, List.mem_flatMap] at hT
  obtain ⟨e, -, hT⟩ := hT
  exact joinAll_table_el states tab e.targets T hT

theorem layerEntryC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {A : Automaton S Γ}
    (hE : A.edges.length ≤ b ^ 3) (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b)
    {tab : Table S} (htab : tab.length ≤ b) (htabLen : ∀ q, (tableLookup tab q).length ≤ b)
    (htabEl : ∀ q, ∀ T ∈ tableLookup tab q, T.length ≤ b) (γ : Γ) (q : S) :
    (layerEntryC cmp states A tab γ q).cost ≤ b ^ 25 * (cmp + 1) := by
  have hesLen : (edgesFromC cmp q γ A.edges).value.length ≤ b ^ 3 := by
    rw [edgesFromC_value]
    exact le_trans (List.length_filter_le _ _) hE
  have hesDeg : ∀ e ∈ (edgesFromC cmp q γ A.edges).value, e.targets.length ≤ b := by
    intro e he
    rw [edgesFromC_value, List.mem_filter] at he
    exact hdeg e he.1
  rw [layerEntryC]
  refine add3_le_pow hb
    (le_trans (edgesFromC_cost hb cmp q γ (j := 3) hE) (pow_mul_mono hb (by omega)))
    (le_trans (edgeFoldsC_cost hb cmp hstates hsets htab htabLen htabEl (j := 3) hesLen
      hesDeg) (pow_mul_mono hb (by omega))) ?_
  refine le_trans (dedupC_cost hb cmp (j := 4) ?_ ?_) (pow_mul_mono hb (by omega))
  · exact edgeFoldsC_value_length cmp states tab hsets (j := 3) hesLen
  · intro T hT
    exact le_trans (edgeFoldsC_value_el cmp states tab _ T hT) hstates

theorem layerListC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {A : Automaton S Γ}
    (hE : A.edges.length ≤ b ^ 3) (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b)
    {tab : Table S} (htab : tab.length ≤ b) (htabLen : ∀ q, (tableLookup tab q).length ≤ b)
    (htabEl : ∀ q, ∀ T ∈ tableLookup tab q, T.length ≤ b) (γ : Γ) {qs : List S}
    (hqs : qs.length ≤ b) :
    (layerListC cmp states A tab γ qs).cost ≤ b ^ 28 * (cmp + 1) := by
  have key : ∀ qs : List S,
      (layerListC cmp states A tab γ qs).cost ≤ (qs.length + 1) * (b ^ 26 * (cmp + 1)) := by
    intro qs
    induction qs with
    | nil =>
      simp only [layerListC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons q qs ih =>
      have h1 : (layerEntryC cmp states A tab γ q).cost + 1 ≤ b ^ 26 * (cmp + 1) :=
        add_le_pow_succ hb (layerEntryC_cost hb cmp hstates hsets hE hdeg htab htabLen
          htabEl γ q) (one_le_pow_mul hb (by omega))
      rw [layerListC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key qs) (scan_le hb (j := 1) (by simpa using hqs) (le_refl _))

theorem baseTableListC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) {qs : List S} (hqs : qs.length ≤ b) :
    (baseTableListC cmp states qs).cost ≤ b ^ 9 * (cmp + 1) := by
  have key : ∀ qs : List S,
      (baseTableListC cmp states qs).cost ≤ (qs.length + 1) * (b ^ 7 * (cmp + 1)) := by
    intro qs
    induction qs with
    | nil =>
      simp only [baseTableListC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons q qs ih =>
      have h1 : (canonC cmp [q] states).cost + 1 ≤ b ^ 7 * (cmp + 1) := by
        refine add_le_pow_succ hb ?_ (one_le_pow_mul hb (by omega))
        refine canonC_cost hb cmp ?_ hstates
        have h2 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
        simpa using h2
      rw [baseTableListC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key qs) (scan_le hb (j := 1) (by simpa using hqs) (le_refl _))

/-! The invariants of the real table, which the charge bounds need of every intermediate
layer. They are the obligation table's own cardinality and canonicality results. -/

theorem length_leadTable (states : List S) (A : Automaton S Γ) (w : List Γ) :
    (leadTable states A w).length = states.length := by
  cases w with
  | nil => simp [leadTable, baseTable]
  | cons γ w => simp [leadTable, layer]

theorem leadTable_entry_length (states : List S) (A : Automaton S Γ) (w : List Γ) (q : S) :
    (tableLookup (leadTable states A w) q).length ≤ 2 ^ states.length :=
  Obligation.leadSetsDp_length_le w q

theorem leadTable_entry_el (states : List S) (A : Automaton S Γ) (w : List Γ) (q : S) :
    ∀ T ∈ tableLookup (leadTable states A w) q, T.length ≤ states.length := by
  intro T hT
  rw [Obligation.leadSetsDp_canonical w q T hT]
  exact canon_length_le states T

theorem leadTableC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {A : Automaton S Γ}
    (hE : A.edges.length ≤ b ^ 3) (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b)
    {w : List Γ} (hw : w.length ≤ b) :
    (leadTableC cmp states A w).cost ≤ b ^ 31 * (cmp + 1) := by
  have key : ∀ w : List Γ,
      (leadTableC cmp states A w).cost ≤ (w.length + 1) * (b ^ 29 * (cmp + 1)) := by
    intro w
    induction w with
    | nil =>
      rw [leadTableC]
      refine le_trans (baseTableListC_cost hb cmp hstates hstates) ?_
      refine le_trans (pow_mul_mono hb (show 9 ≤ 29 by omega)) ?_
      simp
    | cons γ w ih =>
      have h1 : (layerListC cmp states A (leadTableC cmp states A w).value γ states).cost
          ≤ b ^ 29 * (cmp + 1) := by
        refine le_trans (layerListC_cost hb cmp hstates hsets hE hdeg ?_ ?_ ?_ γ hstates)
          (pow_mul_mono hb (by omega))
        · rw [leadTableC_value, length_leadTable]
          exact hstates
        · intro q
          rw [leadTableC_value]
          exact le_trans (leadTable_entry_length states A w q) hsets
        · intro q T hT
          rw [leadTableC_value] at hT
          exact le_trans (leadTable_entry_el states A w q T hT) hstates
      rw [leadTableC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key w) (scan_le hb (j := 1) (by simpa using hw) (le_refl _))

theorem leadSetsDpC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {A : Automaton S Γ}
    (hE : A.edges.length ≤ b ^ 3) (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b) (q : S)
    {w : List Γ} (hw : w.length ≤ b) :
    (leadSetsDpC cmp states A q w).cost ≤ b ^ 32 * (cmp + 1) := by
  rw [leadSetsDpC]
  refine add_le_pow_succ hb (leadTableC_cost hb cmp hstates hsets hE hdeg hw) ?_
  refine le_trans (tableLookupC_cost hb cmp q ?_) (pow_mul_mono hb (by omega))
  rw [leadTableC_value, length_leadTable]
  exact hstates

end TableCosts

/-! ## The charge of one round -/

section RoundCosts

variable {P : Type u} {X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]
variable {b cmp : Nat}

theorem ruleSets_length (states : List (P ⊕ X)) (A : Automaton (P ⊕ X) Γ) (r : Rule P Γ) :
    (ruleSets states A r).length ≤ 2 ^ states.length :=
  (Obligation.joinAll_nodup_length_le r.targets (joinStart states)
    Obligation.joinStart_nodup Obligation.joinStart_canonical
    Obligation.joinStart_length_le).2

theorem ruleSets_el (states : List (P ⊕ X)) (A : Automaton (P ⊕ X) Γ) (r : Rule P Γ) :
    ∀ T ∈ ruleSets states A r, T.length ≤ states.length := by
  intro T hT
  rw [Obligation.joinAll_canonical r.targets (joinStart states)
    Obligation.joinStart_canonical T hT]
  exact canon_length_le states T

theorem ruleSetsC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List (P ⊕ X)}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b)
    {A : Automaton (P ⊕ X) Γ} (hE : A.edges.length ≤ b ^ 3)
    (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b) {r : Rule P Γ}
    (htargets : r.targets.length ≤ b) (hpush : ∀ tg ∈ r.targets, tg.push.length ≤ b) :
    (ruleSetsC cmp states A r).cost ≤ b ^ 37 * (cmp + 1) := by
  rw [ruleSetsC]
  refine add_le_pow_succ hb
    (le_trans (joinStartC_cost hb cmp hstates) (pow_mul_mono hb (by omega))) ?_
  refine joinAllC_cost hb cmp hstates hsets (K := 32) (by omega)
    (fun tg htg => leadSetsDpC_cost hb cmp hstates hsets hE hdeg _ (hpush tg htg))
    (fun tg _ => ?_) (fun tg _ T hT => ?_) htargets ?_ ?_
  · rw [leadSetsDpC_value]
    exact le_trans (Obligation.leadSetsDp_length_le (Target.push tg) _) hsets
  · rw [leadSetsDpC_value] at hT
    rw [Obligation.leadSetsDp_canonical (Target.push tg) _ T hT]
    exact le_trans (canon_length_le states T) hstates
  · rw [joinStartC_value]
    exact le_trans Obligation.joinStart_length_le hsets
  · intro T hT
    rw [joinStartC_value] at hT
    rw [Obligation.joinStart_canonical T hT]
    exact le_trans (canon_length_le states T) hstates

theorem satCandidatesDpListC_value_length (cmp : Nat) {b : Nat} (states : List (P ⊕ X))
    (hsets : 2 ^ states.length ≤ b) (A : Automaton (P ⊕ X) Γ) {rs : List (Rule P Γ)}
    (hrs : rs.length ≤ b) :
    (satCandidatesDpListC cmp states A rs).value.length ≤ b ^ 2 := by
  rw [satCandidatesDpListC_value, List.length_flatMap]
  refine le_trans (sum_map_le (c := b) ?_) ?_
  · intro r _
    rw [List.length_map]
    exact le_trans (ruleSets_length states A r) hsets
  · calc rs.length * b ≤ b * b := Nat.mul_le_mul_right _ hrs
      _ = b ^ 2 := by rw [Nat.pow_two]

theorem satCandidatesDpListC_value_deg (cmp : Nat) {b : Nat} (states : List (P ⊕ X))
    (hstates : states.length ≤ b) (A : Automaton (P ⊕ X) Γ) (rs : List (Rule P Γ)) :
    ∀ e ∈ (satCandidatesDpListC cmp states A rs).value, e.targets.length ≤ b := by
  intro e he
  rw [satCandidatesDpListC_value, List.mem_flatMap] at he
  obtain ⟨r, -, he⟩ := he
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 he
  exact le_trans (ruleSets_el states A r T hT) hstates

theorem satCandidatesDpListC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List (P ⊕ X)}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b)
    {A : Automaton (P ⊕ X) Γ} (hE : A.edges.length ≤ b ^ 3)
    (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b) {rs : List (Rule P Γ)}
    (hrs : rs.length ≤ b) (htargets : ∀ r ∈ rs, r.targets.length ≤ b)
    (hpush : ∀ r ∈ rs, ∀ tg ∈ r.targets, tg.push.length ≤ b) :
    (satCandidatesDpListC cmp states A rs).cost ≤ b ^ 41 * (cmp + 1) := by
  have key : ∀ rs : List (Rule P Γ), (∀ r ∈ rs, r.targets.length ≤ b) →
      (∀ r ∈ rs, ∀ tg ∈ r.targets, tg.push.length ≤ b) →
      (satCandidatesDpListC cmp states A rs).cost
        ≤ (rs.length + 1) * (b ^ 39 * (cmp + 1)) := by
    intro rs
    induction rs with
    | nil =>
      intro _ _
      simp only [satCandidatesDpListC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons r rs ih =>
      intro htg hpu
      have hlen : (ruleSetsC cmp states A r).value.length ≤ b := by
        rw [ruleSetsC_value]
        exact le_trans (ruleSets_length states A r) hsets
      have h1 : (ruleSetsC cmp states A r).cost
          + ((ruleSetsC cmp states A r).value.length + 1)
          + ((ruleSetsC cmp states A r).value.length + 1) ≤ b ^ 39 * (cmp + 1) := by
        refine add3_le_pow hb
          (ruleSetsC_cost hb cmp hstates hsets hE hdeg (htg r (by simp)) (hpu r (by simp)))
          ?_ ?_ <;>
        exact small_pow_le hb (j := 1) (by simpa using hlen) (by omega) (by omega)
      have h2 := ih (fun r' hr' => htg r' (by simp [hr']))
        fun r' hr' => hpu r' (by simp [hr'])
      rw [satCandidatesDpListC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key rs htargets hpush) (scan_le hb (j := 1) (by simpa using hrs)
    (le_refl _))

theorem eqEdgeC_cost (hb : 2 ≤ b) (cmp : Nat) {e : Edge (P ⊕ X) Γ}
    (he : e.targets.length ≤ b) (e' : Edge (P ⊕ X) Γ) :
    (eqEdgeC cmp e e').cost ≤ b ^ 3 * (cmp + 1) := by
  have hsmall : cmp + cmp ≤ b ^ 2 * (cmp + 1) := by
    have h1 : 2 * (cmp + 1) ≤ b ^ 2 * (cmp + 1) :=
      Nat.mul_le_mul_right _ (by
        calc 2 = 2 ^ 1 := by omega
          _ ≤ b ^ 1 := Nat.pow_le_pow_left hb 1
          _ ≤ b ^ 2 := Nat.pow_le_pow_right (by omega) (by omega))
    omega
  rw [eqEdgeC]
  by_cases hp : e.source = e'.source
  · by_cases hg : e.letter = e'.letter
    · simp only [hp, hg, ite_true, tick_cost]
      refine add_le_pow_succ hb ?_ hsmall
      exact le_trans (eqListC_cost hb cmp (j := 1) (by simpa using he) e'.targets)
        (pow_mul_mono hb (by omega))
    · simp only [hp, hg, ite_true, ite_false]
      exact le_trans hsmall (pow_mul_mono hb (by omega))
  · simp only [hp, ite_false]
    exact le_trans (by omega : cmp ≤ cmp + 1) (le_pow_mul_self hb 3 (cmp + 1))

theorem memEdgesC_cost (hb : 2 ≤ b) (cmp : Nat) {e : Edge (P ⊕ X) Γ}
    (he : e.targets.length ≤ b) {j : Nat} {es : List (Edge (P ⊕ X) Γ)}
    (hes : es.length ≤ b ^ j) :
    (memEdgesC cmp e es).cost ≤ b ^ (j + 5) * (cmp + 1) := by
  have key : ∀ es : List (Edge (P ⊕ X) Γ),
      (memEdgesC cmp e es).cost ≤ (es.length + 1) * (b ^ 4 * (cmp + 1)) := by
    intro es
    induction es with
    | nil =>
      simp only [memEdgesC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons e' es ih =>
      have h1 : (eqEdgeC cmp e e').cost + 1 ≤ b ^ 4 * (cmp + 1) :=
        add_le_pow_succ hb (eqEdgeC_cost hb cmp he e') (one_le_pow_mul hb (by omega))
      rw [memEdgesC]
      by_cases h : (eqEdgeC cmp e e').value = true
      · simp only [h, ite_true, List.length_cons]
        exact le_trans h1 (le_mul_left_self _ _)
      · simp only [h, Bool.false_eq_true, ite_false, tick_cost, List.length_cons]
        rw [Nat.succ_mul]
        omega
  exact le_trans (key es) (scan_le hb hes (le_refl _))

theorem length_union_le (l m : List (Edge (P ⊕ X) Γ)) :
    (l ∪ m).length ≤ l.length + m.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.cons_union]
    by_cases h : e ∈ l ∪ m
    · rw [List.insert_of_mem h]
      simp only [List.length_cons]
      omega
    · rw [List.insert_of_not_mem h]
      simp only [List.length_cons]
      omega

theorem unionC_cost (hb : 2 ≤ b) (cmp : Nat) {l m : List (Edge (P ⊕ X) Γ)}
    (hl : l.length ≤ b ^ 3) (hm : m.length ≤ b ^ 3)
    (hel : ∀ e ∈ l, e.targets.length ≤ b) :
    (unionC cmp m l).cost ≤ b ^ 14 * (cmp + 1) := by
  have hval : ∀ l' : List (Edge (P ⊕ X) Γ), l'.length ≤ b ^ 3 →
      (unionC cmp m l').value.length ≤ b ^ 4 := by
    intro l' hl'
    rw [unionC_value]
    refine le_trans (length_union_le l' m) ?_
    calc l'.length + m.length ≤ b ^ 3 + b ^ 3 := by omega
      _ ≤ b ^ 4 := by
          have h1 : b ^ 4 = b * b ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
          have h2 : 2 * b ^ 3 ≤ b * b ^ 3 := Nat.mul_le_mul_right _ hb
          omega
  have key : ∀ l : List (Edge (P ⊕ X) Γ), l.length ≤ b ^ 3 →
      (∀ e ∈ l, e.targets.length ≤ b) →
      (unionC cmp m l).cost ≤ (l.length + 1) * (b ^ 10 * (cmp + 1)) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp only [unionC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons e l ih =>
      intro hlen hall
      have hsub : l.length ≤ b ^ 3 := le_trans (by simp) hlen
      have h1 : (memEdgesC cmp e (unionC cmp m l).value).cost + 1
          ≤ b ^ 10 * (cmp + 1) := by
        refine add_le_pow_succ hb ?_ (one_le_pow_mul hb (by omega))
        exact le_trans (memEdgesC_cost hb cmp (hall e (by simp)) (j := 4) (hval l hsub))
          (pow_mul_mono hb (by omega))
      have h2 := ih hsub fun e' he' => hall e' (by simp [he'])
      rw [unionC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key l hl hel) (scan_le hb hl (le_refl _))

/-- **The charge of one optimized round**, in the budget. -/
theorem satStepDpC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List (P ⊕ X)}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {s : System P Γ}
    (hrs : s.rules.length ≤ b) (htargets : ∀ r ∈ s.rules, r.targets.length ≤ b)
    (hpush : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, tg.push.length ≤ b)
    {A : Automaton (P ⊕ X) Γ} (hE : A.edges.length ≤ b ^ 3)
    (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b) :
    (satStepDpC cmp states s A).cost ≤ b ^ 42 * (cmp + 1) := by
  rw [satStepDpC]
  refine add_le_pow_succ hb
    (le_trans (satCandidatesDpListC_cost hb cmp hstates hsets hE hdeg hrs htargets hpush)
      (pow_mul_mono hb (by omega))) ?_
  refine le_trans (unionC_cost hb cmp ?_ hE ?_) (pow_mul_mono hb (by omega))
  · refine le_trans (satCandidatesDpListC_value_length cmp states hsets A hrs) ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact satCandidatesDpListC_value_deg cmp states hstates A s.rules

end RoundCosts

/-! ## The charge of the fixed-point test and the loop -/

section LoopCosts

variable {P : Type u} {X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]
variable {b cmp : Nat}

theorem allMemEdgesC_cost (hb : 2 ≤ b) (cmp : Nat) {m : List (Edge (P ⊕ X) Γ)}
    (hm : m.length ≤ b ^ 3) {j : Nat} {l : List (Edge (P ⊕ X) Γ)} (hl : l.length ≤ b ^ j)
    (hel : ∀ e ∈ l, e.targets.length ≤ b) :
    (allMemEdgesC cmp m l).cost ≤ b ^ (j + 10) * (cmp + 1) := by
  have key : ∀ l : List (Edge (P ⊕ X) Γ), (∀ e ∈ l, e.targets.length ≤ b) →
      (allMemEdgesC cmp m l).cost ≤ (l.length + 1) * (b ^ 9 * (cmp + 1)) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [allMemEdgesC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons e l ih =>
      intro hall
      have h1 : (memEdgesC cmp e m).cost + 1 ≤ b ^ 9 * (cmp + 1) :=
        add_le_pow_succ hb
          (le_trans (memEdgesC_cost hb cmp (hall e (by simp)) (j := 3) hm)
            (pow_mul_mono hb (by omega))) (one_le_pow_mul hb (by omega))
      have h2 := ih fun e' he' => hall e' (by simp [he'])
      rw [allMemEdgesC]
      by_cases h : (memEdgesC cmp e m).value = true
      · simp only [h, ite_true, tick_cost, List.length_cons]
        rw [Nat.succ_mul]
        omega
      · simp only [h, Bool.false_eq_true, ite_false, List.length_cons]
        exact le_trans h1 (le_mul_left_self _ _)
  exact le_trans (key l hel) (scan_le hb hl (le_refl _))

/-- **The charge of the whole early-stop loop.** Every round is bounded, and the loop runs
at most `fuel` of them; the invariants the round bound needs — distinct candidate edges, so
at most `|states| · |letters| · 2 ^ |states|` of them, and obligation lists no longer than
the state list — are **preserved**, which is what makes the induction go through. -/
theorem saturateFixC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List (P ⊕ X)}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {letters : List Γ}
    (hletters : letters.length ≤ b) {s : System P Γ} (hrs : s.rules.length ≤ b)
    (htargets : ∀ r ∈ s.rules, r.targets.length ≤ b)
    (hpush : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, tg.push.length ≤ b)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) {A₀ : Automaton (P ⊕ X) Γ}
    (hnodup : A₀.edges.Nodup)
    (hcand : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hdeg : ∀ e ∈ A₀.edges, e.targets.length ≤ b) {fuel : Nat} (hfuel : fuel ≤ b) :
    (saturateFixC cmp states s A₀ fuel).cost ≤ b ^ 46 * (cmp + 1) := by
  have hbound : ∀ A : Automaton (P ⊕ X) Γ, A.edges.Nodup →
      (∀ e ∈ A.edges, e ∈ candidateEdges states letters) → A.edges.length ≤ b ^ 3 := by
    intro A hn hc
    refine le_trans (Saturation.length_edges_le hn hc) ?_
    calc states.length * (letters.length * 2 ^ states.length)
        ≤ b * (b * b) := Nat.mul_le_mul hstates (Nat.mul_le_mul hletters hsets)
      _ = b ^ 3 := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc]
  have key : ∀ (n : Nat) (A : Automaton (P ⊕ X) Γ), A.edges.Nodup →
      (∀ e ∈ A.edges, e ∈ candidateEdges states letters) →
      (∀ e ∈ A.edges, e.targets.length ≤ b) →
      (saturateFixC cmp states s A n).cost ≤ (n + 1) * (b ^ 44 * (cmp + 1)) := by
    intro n
    induction n with
    | zero =>
      intro A _ _ _
      simp only [saturateFixC, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | succ n ih =>
      intro A hn hc hd
      have hEA : A.edges.length ≤ b ^ 3 := hbound A hn hc
      have hvalue : (satStepDpC cmp states s A).value = satStepDp states s A :=
        satStepDpC_value cmp states s A
      have hnNext : (satStepDp states s A).edges.Nodup := Solver.satStepDp_nodup hn
      have hcNext : ∀ e ∈ (satStepDp states s A).edges,
          e ∈ candidateEdges states letters :=
        Solver.satStepDp_subset_candidateEdges hc hsource hpop
      have hdNext : ∀ e ∈ (satStepDp states s A).edges, e.targets.length ≤ b := by
        intro e he
        rcases List.mem_union_iff.1 he with he | he
        · exact satCandidatesDpListC_value_deg cmp states hstates A s.rules e
            (by rwa [satCandidatesDpListC_value_rules])
        · exact hd e he
      have hENext : (satStepDp states s A).edges.length ≤ b ^ 3 :=
        hbound _ hnNext hcNext
      have hcover : (edgesCoveredC cmp (satStepDpC cmp states s A).value A).cost
          ≤ b ^ 13 * (cmp + 1) := by
        rw [edgesCoveredC, hvalue]
        exact allMemEdgesC_cost hb cmp hEA (j := 3) hENext hdNext
      have hstep : (satStepDpC cmp states s A).cost
          + (edgesCoveredC cmp (satStepDpC cmp states s A).value A).cost + 1
          ≤ b ^ 44 * (cmp + 1) :=
        add3_le_pow hb
          (satStepDpC_cost hb cmp hstates hsets hrs htargets hpush hEA hd)
          (le_trans hcover (pow_mul_mono hb (by omega))) (one_le_pow_mul hb (by omega))
      have hih := ih (satStepDpC cmp states s A).value (by rw [hvalue]; exact hnNext)
        (by rw [hvalue]; exact hcNext) (by rw [hvalue]; exact hdNext)
      rw [saturateFixC]
      by_cases h : (edgesCoveredC cmp (satStepDpC cmp states s A).value A).value = true
      · simp only [h, ite_true]
        exact le_trans hstep (le_mul_left_self _ _)
      · simp only [h, Bool.false_eq_true, ite_false, tick_cost]
        rw [Nat.succ_mul]
        omega
  exact le_trans (key fuel A₀ hnodup hcand hdeg)
    (scan_le hb (j := 1) (by simpa using hfuel) (le_refl _))

end LoopCosts

/-! ## The charge of the final membership -/

section AcceptCosts

variable [DecidableEq S] [DecidableEq Γ] {b cmp : Nat}

omit [DecidableEq Γ] in
theorem boolLookupC_cost (hb : 2 ≤ b) (cmp : Nat) (q : S) {tab : BoolTable S}
    (htab : tab.length ≤ b) : (boolLookupC cmp q tab).cost ≤ b ^ 2 * (cmp + 1) := by
  have key : ∀ tab : BoolTable S,
      (boolLookupC cmp q tab).cost ≤ (tab.length + 1) * (cmp + 1) := by
    intro tab
    induction tab with
    | nil => exact small_le (by simp [boolLookupC])
    | cons entry rest ih =>
      obtain ⟨p, c⟩ := entry
      rw [boolLookupC]
      by_cases h : p = q
      · simp only [h, ite_true, List.length_cons]
        exact small_le (by omega)
      · simp only [h, ite_false, tick_cost, List.length_cons]
        rw [Nat.succ_mul]
        omega
  exact le_trans (key tab) (scan_le hb (j := 1) (by simpa using htab) (k := 0)
    (pow_zero_mul b (cmp + 1)))

omit [DecidableEq Γ] in
theorem acceptBaseListC_cost (hb : 2 ≤ b) (cmp : Nat) {A : Automaton S Γ}
    (hfinal : A.final.length ≤ b) {qs : List S} (hqs : qs.length ≤ b) :
    (acceptBaseListC cmp A qs).cost ≤ b ^ 5 * (cmp + 1) := by
  have key : ∀ qs : List S,
      (acceptBaseListC cmp A qs).cost ≤ (qs.length + 1) * (b ^ 3 * (cmp + 1)) := by
    intro qs
    induction qs with
    | nil =>
      simp only [acceptBaseListC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons q qs ih =>
      have h1 : (memC cmp q A.final).cost + 1 ≤ b ^ 3 * (cmp + 1) :=
        add_le_pow_succ hb
          (le_trans (memC_cost hb cmp q (j := 1) (by simpa using hfinal))
            (pow_mul_mono hb (by omega))) (one_le_pow_mul hb (by omega))
      rw [acceptBaseListC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key qs) (scan_le hb (j := 1) (by simpa using hqs) (le_refl _))

omit [DecidableEq Γ] in
theorem allTargetsC_cost (hb : 2 ≤ b) (cmp : Nat) {tab : BoolTable S}
    (htab : tab.length ≤ b) {ts : List S} (hts : ts.length ≤ b) :
    (allTargetsC cmp tab ts).cost ≤ b ^ 5 * (cmp + 1) := by
  have key : ∀ ts : List S,
      (allTargetsC cmp tab ts).cost ≤ (ts.length + 1) * (b ^ 3 * (cmp + 1)) := by
    intro ts
    induction ts with
    | nil =>
      simp only [allTargetsC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons t ts ih =>
      have h1 : (boolLookupC cmp t tab).cost + 1 ≤ b ^ 3 * (cmp + 1) :=
        add_le_pow_succ hb
          (le_trans (boolLookupC_cost hb cmp t htab) (pow_mul_mono hb (by omega)))
          (one_le_pow_mul hb (by omega))
      rw [allTargetsC]
      by_cases h : (boolLookupC cmp t tab).value = true
      · simp only [h, ite_true, tick_cost, List.length_cons]
        rw [Nat.succ_mul]
        omega
      · simp only [h, Bool.false_eq_true, ite_false, List.length_cons]
        exact le_trans h1 (le_mul_left_self _ _)
  exact le_trans (key ts) (scan_le hb (j := 1) (by simpa using hts) (le_refl _))

omit [DecidableEq Γ] in
theorem anyEdgeC_cost (hb : 2 ≤ b) (cmp : Nat) {tab : BoolTable S} (htab : tab.length ≤ b)
    {es : List (Edge S Γ)} (hes : es.length ≤ b ^ 3)
    (hdeg : ∀ e ∈ es, e.targets.length ≤ b) :
    (anyEdgeC cmp tab es).cost ≤ b ^ 10 * (cmp + 1) := by
  have key : ∀ es : List (Edge S Γ), (∀ e ∈ es, e.targets.length ≤ b) →
      (anyEdgeC cmp tab es).cost ≤ (es.length + 1) * (b ^ 6 * (cmp + 1)) := by
    intro es
    induction es with
    | nil =>
      intro _
      simp only [anyEdgeC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons e es ih =>
      intro hall
      have h1 : (allTargetsC cmp tab e.targets).cost + 1 ≤ b ^ 6 * (cmp + 1) :=
        add_le_pow_succ hb
          (le_trans (allTargetsC_cost hb cmp htab (hall e (by simp)))
            (pow_mul_mono hb (by omega))) (one_le_pow_mul hb (by omega))
      have h2 := ih fun e' he' => hall e' (by simp [he'])
      rw [anyEdgeC]
      by_cases h : (allTargetsC cmp tab e.targets).value = true
      · simp only [h, ite_true, List.length_cons]
        exact le_trans h1 (le_mul_left_self _ _)
      · simp only [h, Bool.false_eq_true, ite_false, tick_cost, List.length_cons]
        rw [Nat.succ_mul]
        omega
  exact le_trans (key es hdeg) (scan_le hb hes (le_refl _))

theorem acceptLayerListC_cost (hb : 2 ≤ b) (cmp : Nat) {A : Automaton S Γ}
    (hE : A.edges.length ≤ b ^ 3) (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b)
    {tab : BoolTable S} (htab : tab.length ≤ b) (γ : Γ) {qs : List S}
    (hqs : qs.length ≤ b) :
    (acceptLayerListC cmp A tab γ qs).cost ≤ b ^ 14 * (cmp + 1) := by
  have key : ∀ qs : List S,
      (acceptLayerListC cmp A tab γ qs).cost ≤ (qs.length + 1) * (b ^ 12 * (cmp + 1)) := by
    intro qs
    induction qs with
    | nil =>
      simp only [acceptLayerListC, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact one_le_pow_mul hb (by omega)
    | cons q qs ih =>
      have hesLen : (edgesFromC cmp q γ A.edges).value.length ≤ b ^ 3 := by
        rw [edgesFromC_value]
        exact le_trans (List.length_filter_le _ _) hE
      have hesDeg : ∀ e ∈ (edgesFromC cmp q γ A.edges).value, e.targets.length ≤ b := by
        intro e he
        rw [edgesFromC_value, List.mem_filter] at he
        exact hdeg e he.1
      have h1 : (edgesFromC cmp q γ A.edges).cost
          + (anyEdgeC cmp tab (edgesFromC cmp q γ A.edges).value).cost + 1
          ≤ b ^ 12 * (cmp + 1) :=
        add3_le_pow hb
          (le_trans (edgesFromC_cost hb cmp q γ (j := 3) hE) (pow_mul_mono hb (by omega)))
          (le_trans (anyEdgeC_cost hb cmp htab hesLen hesDeg) (pow_mul_mono hb (by omega)))
          (one_le_pow_mul hb (by omega))
      rw [acceptLayerListC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key qs) (scan_le hb (j := 1) (by simpa using hqs) (le_refl _))

theorem length_acceptTable (states : List S) (A : Automaton S Γ) (w : List Γ) :
    (acceptTable states A w).length = states.length := by
  cases w with
  | nil => simp [acceptTable, acceptBase]
  | cons γ w => simp [acceptTable, acceptLayer]

theorem acceptTableC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) {A : Automaton S Γ} (hE : A.edges.length ≤ b ^ 3)
    (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b) (hfinal : A.final.length ≤ b)
    {w : List Γ} (hw : w.length ≤ b) :
    (acceptTableC cmp states A w).cost ≤ b ^ 17 * (cmp + 1) := by
  have key : ∀ w : List Γ,
      (acceptTableC cmp states A w).cost ≤ (w.length + 1) * (b ^ 15 * (cmp + 1)) := by
    intro w
    induction w with
    | nil =>
      rw [acceptTableC]
      refine le_trans (acceptBaseListC_cost hb cmp hfinal hstates) ?_
      refine le_trans (pow_mul_mono hb (show 5 ≤ 15 by omega)) ?_
      simp
    | cons γ w ih =>
      have htab : (acceptTableC cmp states A w).value.length ≤ b := by
        rw [acceptTableC_value, length_acceptTable]
        exact hstates
      have h1 : (acceptLayerListC cmp A (acceptTableC cmp states A w).value γ states).cost
          ≤ b ^ 15 * (cmp + 1) :=
        le_trans (acceptLayerListC_cost hb cmp hE hdeg htab γ hstates)
          (pow_mul_mono hb (by omega))
      rw [acceptTableC]
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact le_trans (key w) (scan_le hb (j := 1) (by simpa using hw) (le_refl _))

/-- **The charge of the final membership question**: one Boolean per state per suffix. -/
theorem acceptsCheckDpC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) {A : Automaton S Γ} (hE : A.edges.length ≤ b ^ 3)
    (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b) (hfinal : A.final.length ≤ b) (q : S)
    {w : List Γ} (hw : w.length ≤ b) :
    (acceptsCheckDpC cmp states A q w).cost ≤ b ^ 18 * (cmp + 1) := by
  rw [acceptsCheckDpC]
  refine add_le_pow_succ hb (acceptTableC_cost hb cmp hstates hE hdeg hfinal hw) ?_
  refine le_trans (boolLookupC_cost hb cmp q ?_) (pow_mul_mono hb (by omega))
  rw [acceptTableC_value, length_acceptTable]
  exact hstates

end AcceptCosts

/-! ## The charge of the whole path -/

section WholeCosts

variable {P : Type u} {X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]
variable {b cmp : Nat}

/-- The loop preserves what the round bound needs of its automaton. -/
theorem saturateFix_invariants {states : List (P ⊕ X)} {letters : List Γ} {s : System P Γ}
    (hstates : states.length ≤ b)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ (n : Nat) (A : Automaton (P ⊕ X) Γ), A.edges.Nodup →
      (∀ e ∈ A.edges, e ∈ candidateEdges states letters) →
      (∀ e ∈ A.edges, e.targets.length ≤ b) →
      (saturateFix states s A n).edges.Nodup ∧
        (∀ e ∈ (saturateFix states s A n).edges, e ∈ candidateEdges states letters) ∧
        (∀ e ∈ (saturateFix states s A n).edges, e.targets.length ≤ b) := by
  intro n
  induction n with
  | zero => exact fun A hn hc hd => ⟨hn, hc, hd⟩
  | succ n ih =>
    intro A hn hc hd
    have hdNext : ∀ e ∈ (satStepDp states s A).edges, e.targets.length ≤ b := by
      intro e he
      rcases List.mem_union_iff.1 he with he | he
      · exact satCandidatesDpListC_value_deg 0 states hstates A s.rules e
          (by rwa [satCandidatesDpListC_value_rules])
      · exact hd e he
    rw [Solver.saturateFix_succ]
    by_cases h : satStableDp states s A = true
    · simp only [h, ite_true]
      exact ⟨hn, hc, hd⟩
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ite_false]
      exact ih _ (Solver.satStepDp_nodup hn)
        (Solver.satStepDp_subset_candidateEdges hc hsource hpop) hdNext

/-- **The charge of the whole optimized solver path**, in the budget: the early-stop loop
and then the tabulated acceptance check at the query configuration. -/
theorem solveAndCheckC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List (P ⊕ X)}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {letters : List Γ}
    (hletters : letters.length ≤ b) {s : System P Γ} (hrs : s.rules.length ≤ b)
    (htargets : ∀ r ∈ s.rules, r.targets.length ≤ b)
    (hpush : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, tg.push.length ≤ b)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) {A₀ : Automaton (P ⊕ X) Γ}
    (hnodup : A₀.edges.Nodup)
    (hcand : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hdeg : ∀ e ∈ A₀.edges, e.targets.length ≤ b) (hfinal : A₀.final.length ≤ b)
    {fuel : Nat} (hfuel : fuel ≤ b) (q : P ⊕ X) {stack : List Γ}
    (hstack : stack.length ≤ b) :
    (solveAndCheckC cmp states s A₀ fuel q stack).cost ≤ b ^ 47 * (cmp + 1) := by
  obtain ⟨hn', hc', hd'⟩ :=
    saturateFix_invariants (b := b) hstates hsource hpop fuel A₀ hnodup hcand hdeg
  have hE' : (saturateFix states s A₀ fuel).edges.length ≤ b ^ 3 := by
    refine le_trans (Saturation.length_edges_le hn' hc') ?_
    calc states.length * (letters.length * 2 ^ states.length)
        ≤ b * (b * b) := Nat.mul_le_mul hstates (Nat.mul_le_mul hletters hsets)
      _ = b ^ 3 := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc]
  rw [solveAndCheckC]
  refine add_le_pow_succ hb
    (le_trans (saturateFixC_cost hb cmp hstates hsets hletters hrs htargets hpush hsource
      hpop hnodup hcand hdeg hfuel) (pow_mul_mono hb (by omega))) ?_
  refine le_trans (acceptsCheckDpC_cost hb cmp hstates ?_ ?_ ?_ q hstack)
    (pow_mul_mono hb (by omega))
  · rw [saturateFixC_value]
    exact hE'
  · rw [saturateFixC_value]
    exact hd'
  · rw [saturateFixC_value, Solver.final_saturateFix]
    exact hfinal

end WholeCosts

/-! ## The size parameter, and the single-exponential bound -/

section Size

variable {P : Type u} {X : Type u}

theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp only [List.sum_cons]; omega
    · have := ih h
      simp only [List.sum_cons]
      omega

theorem length_le_sum {l : List Nat} (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have h1 := h y (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.length_cons, List.sum_cons]
    omega

theorem targets_length_le_ruleSize (r : Rule P Γ) : r.targets.length ≤ ruleSize r := by
  rw [ruleSize]
  have h : r.targets.length = (r.targets.map fun tg => 1 + tg.push.length).length := by simp
  refine le_trans (le_of_eq h) ?_
  have := length_le_sum (l := r.targets.map fun tg => 1 + tg.push.length) ?_
  · omega
  · intro x hx
    obtain ⟨tg, -, rfl⟩ := List.mem_map.1 hx
    omega

theorem push_length_le_ruleSize {r : Rule P Γ} {tg : Target P Γ} (htg : tg ∈ r.targets) :
    tg.push.length ≤ ruleSize r := by
  rw [ruleSize]
  have := le_sum_of_mem (l := r.targets.map fun t => 1 + t.push.length)
    (x := 1 + tg.push.length) (List.mem_map.2 ⟨tg, htg, rfl⟩)
  omega

theorem ruleSize_le_systemSize {s : System P Γ} {r : Rule P Γ} (hr : r ∈ s.rules) :
    ruleSize r ≤ systemSize s := by
  rw [systemSize]
  have := le_sum_of_mem (l := s.rules.map ruleSize) (x := ruleSize r)
    (List.mem_map.2 ⟨r, hr, rfl⟩)
  omega

theorem rules_length_le_systemSize (s : System P Γ) : s.rules.length ≤ systemSize s := by
  rw [systemSize]
  have h : s.rules.length = (s.rules.map ruleSize).length := by simp
  have := length_le_sum (l := s.rules.map ruleSize) ?_
  · omega
  · intro x hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    rw [ruleSize]
    omega

variable {S : Type u}

theorem final_length_le_automatonSize (A : Automaton S Γ) :
    A.final.length ≤ automatonSize A := by
  rw [automatonSize]
  omega

theorem edge_targets_le_automatonSize {A : Automaton S Γ} {e : Edge S Γ} (he : e ∈ A.edges) :
    e.targets.length ≤ automatonSize A := by
  rw [automatonSize]
  have := le_sum_of_mem (l := A.edges.map fun e' => 1 + e'.targets.length)
    (x := 1 + e.targets.length) (List.mem_map.2 ⟨e, he, rfl⟩)
  omega

end Size

section BudgetCosts

variable {P : Type u} {X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-! The budget dominates every quantity the charge bounds are stated in. -/

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
theorem two_le_budget (states : List (P ⊕ X)) (letters : List Γ) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (stack : List Γ) (fuel : Nat) :
    2 ≤ budget states letters s A₀ stack fuel := by
  have h : ∀ x p : Nat, 2 ≤ x + p + fuel + 2 := fun x p => by omega
  simpa only [budget] using h (size states letters s A₀ stack) (2 ^ states.length)

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
theorem size_le_budget (states : List (P ⊕ X)) (letters : List Γ) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (stack : List Γ) (fuel : Nat) :
    size states letters s A₀ stack ≤ budget states letters s A₀ stack fuel := by
  have h : ∀ x p : Nat, x ≤ x + p + fuel + 2 := fun x p => by omega
  simpa only [budget] using h (size states letters s A₀ stack) (2 ^ states.length)

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
theorem pow_le_budget (states : List (P ⊕ X)) (letters : List Γ) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (stack : List Γ) (fuel : Nat) :
    2 ^ states.length ≤ budget states letters s A₀ stack fuel := by
  have h : ∀ x p : Nat, p ≤ x + p + fuel + 2 := fun x p => by omega
  simpa only [budget] using h (size states letters s A₀ stack) (2 ^ states.length)

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
theorem fuel_le_budget (states : List (P ⊕ X)) (letters : List Γ) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (stack : List Γ) (fuel : Nat) :
    fuel ≤ budget states letters s A₀ stack fuel := by
  have h : ∀ x p : Nat, fuel ≤ x + p + fuel + 2 := fun x p => by omega
  simpa only [budget] using h (size states letters s A₀ stack) (2 ^ states.length)

/-- **The charge of the whole optimized solver path, in the size parameter.** The budget is
`size + 2 ^ |states| + fuel + 2`, so this is a fixed power of the size and the fuel times a
single exponential in the number of ambient states, times the atom-comparison charge. The
exponent is not optimized. -/
theorem solveAndCheckC_cost_budget (cmp : Nat) {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A₀ : Automaton (P ⊕ X) Γ} {stack : List Γ} {fuel : Nat}
    (hletters : letters.length ≤ size states letters s A₀ stack)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (hnodup : A₀.edges.Nodup)
    (hcand : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters) (q : P ⊕ X) :
    (solveAndCheckC cmp states s A₀ fuel q stack).cost
      ≤ budget states letters s A₀ stack fuel ^ 47 * (cmp + 1) := by
  have hsize := size_le_budget states letters s A₀ stack fuel
  have hb := two_le_budget states letters s A₀ stack fuel
  have hsets := pow_le_budget states letters s A₀ stack fuel
  have hfuel := fuel_le_budget states letters s A₀ stack fuel
  have hstates : states.length ≤ budget states letters s A₀ stack fuel := by
    refine le_trans ?_ hsize
    simp only [size]; omega
  have hlet : letters.length ≤ budget states letters s A₀ stack fuel :=
    le_trans hletters hsize
  have hstack : stack.length ≤ budget states letters s A₀ stack fuel := by
    refine le_trans ?_ hsize
    simp only [size]; omega
  have hsys : systemSize s ≤ budget states letters s A₀ stack fuel := by
    refine le_trans ?_ hsize
    simp only [size]; omega
  have hauto : automatonSize A₀ ≤ budget states letters s A₀ stack fuel := by
    refine le_trans ?_ hsize
    simp only [size]; omega
  exact solveAndCheckC_cost hb cmp hstates hsets hlet
    (le_trans (rules_length_le_systemSize s) hsys)
    (fun r hr => le_trans (le_trans (targets_length_le_ruleSize r)
      (ruleSize_le_systemSize hr)) hsys)
    (fun r hr tg htg => le_trans (le_trans (push_length_le_ruleSize htg)
      (ruleSize_le_systemSize hr)) hsys)
    hsource hpop hnodup hcand
    (fun e he => le_trans (edge_targets_le_automatonSize he) hauto)
    (le_trans (final_length_le_automatonSize A₀) hauto) hfuel q hstack

/-- **Single-exponential, spelled out**: a fixed power of the size and the fuel, times
`2 ^ (47 · (|states| + 1))`, times the atom-comparison charge. -/
theorem solveAndCheckC_cost_single_exponential (cmp : Nat) {states : List (P ⊕ X)}
    {letters : List Γ} {s : System P Γ} {A₀ : Automaton (P ⊕ X) Γ} {stack : List Γ}
    {fuel : Nat} (hletters : letters.length ≤ size states letters s A₀ stack)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (hnodup : A₀.edges.Nodup)
    (hcand : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters) (q : P ⊕ X) :
    (solveAndCheckC cmp states s A₀ fuel q stack).cost
      ≤ (size states letters s A₀ stack + fuel + 2) ^ 47
          * 2 ^ (47 * (states.length + 1)) * (cmp + 1) := by
  refine le_trans (solveAndCheckC_cost_budget cmp hletters hsource hpop hnodup hcand q) ?_
  refine Nat.mul_le_mul_right _ ?_
  have hgen : ∀ p : Nat, 1 ≤ p →
      size states letters s A₀ stack + p + fuel + 2
        ≤ 2 * ((size states letters s A₀ stack + fuel + 2) * p) := by
    intro p hp
    have h2 : size states letters s A₀ stack + fuel + 2
        ≤ (size states letters s A₀ stack + fuel + 2) * p :=
      Nat.le_mul_of_pos_right _ hp
    have h3 : p ≤ (size states letters s A₀ stack + fuel + 2) * p :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hle : budget states letters s A₀ stack fuel
      ≤ (size states letters s A₀ stack + fuel + 2) * 2 ^ (states.length + 1) := by
    have h1 : (2 : Nat) ^ (states.length + 1) = 2 * 2 ^ states.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h4 : (size states letters s A₀ stack + fuel + 2) * (2 * 2 ^ states.length)
        = 2 * ((size states letters s A₀ stack + fuel + 2) * 2 ^ states.length) := by
      rw [Nat.mul_comm 2 (2 ^ states.length), ← Nat.mul_assoc,
        Nat.mul_comm ((size states letters s A₀ stack + fuel + 2) * 2 ^ states.length) 2]
    rw [h1, h4, budget]
    exact hgen (2 ^ states.length) (Nat.one_le_pow _ _ (by omega))
  calc budget states letters s A₀ stack fuel ^ 47
      ≤ ((size states letters s A₀ stack + fuel + 2) * 2 ^ (states.length + 1)) ^ 47 :=
        Nat.pow_le_pow_left hle 47
    _ = (size states letters s A₀ stack + fuel + 2) ^ 47
          * (2 ^ (states.length + 1)) ^ 47 := by rw [Nat.mul_pow]
    _ = (size states letters s A₀ stack + fuel + 2) ^ 47
          * 2 ^ (47 * (states.length + 1)) := by
        rw [← Nat.pow_mul, Nat.mul_comm (states.length + 1) 47]

end BudgetCosts

/-! ## The charged path on a supplied word

The bridge's decision is this path's value, and the bridge's own hypotheses discharge the
charge bound's. Compiling the machine and the word into the system and the target automaton
is **not** charged: the charged path takes them as inputs, and `size` measures them. -/

section BridgeCharge

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds.Bridge

variable {Q T Γ' : Type}

/-- **The charged path computes the bridge's decision** on a supplied word. -/
theorem solveAndCheckC_value_decideAcceptsFast [DecidableEq Q] [DecidableEq T]
    [DecidableEq Γ'] (cmp : Nat) (m : Alternating.Machine Q T Γ') (w : List T)
    (A₀ : Automaton ((Q × Nat) ⊕ Unit) Γ') (fuel : Nat) :
    (solveAndCheckC cmp (solverStates m w) (ofMachine m w) A₀ fuel
        (Sum.inl (m.start, 0)) m.initialStack).value
      = decideAcceptsFast m w A₀ fuel := by
  rw [solveAndCheckC_value]
  rfl

/-- **The charge of deciding a supplied word**, on the compiled target automaton of any of
the three acceptance modes: a fixed power of the size and the fuel, times a single
exponential in the number of the solver's states, times the atom-comparison charge. -/
theorem decideAcceptsFast_charge [DecidableEq Q] [DecidableEq T] [DecidableEq Γ']
    (cmp : Nat) (m : Alternating.Machine Q T Γ') (w : List T) (letters : List Γ')
    (nilRoots anyRoots : List (Q × Nat)) (fuel : Nat)
    (hcover : ∀ γ : Γ', γ ∈ letters)
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hletters : letters.length ≤ size (solverStates m w) letters (ofMachine m w)
      (targetAutomatonOf letters nilRoots anyRoots) m.initialStack) :
    (solveAndCheckC cmp (solverStates m w) (ofMachine m w)
        (targetAutomatonOf letters nilRoots anyRoots) fuel (Sum.inl (m.start, 0))
        m.initialStack).cost
      ≤ (size (solverStates m w) letters (ofMachine m w)
            (targetAutomatonOf letters nilRoots anyRoots) m.initialStack + fuel + 2) ^ 47
          * 2 ^ (47 * ((solverStates m w).length + 1)) * (cmp + 1) :=
  solveAndCheckC_cost_single_exponential cmp hletters Bridge.rule_source_mem_solverStates
    (Bridge.rule_pop_mem_letters hcover) Bridge.edges_nodup_targetAutomatonOf
    (Bridge.edges_mem_candidateEdges hany) _

end BridgeCharge

end Silmaril.Proofs.Computability.Pds.Cost
