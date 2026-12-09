module

public import Silmaril.Computability.Pds.Normalize.Defs
public import Silmaril.Computability.Pds.Checker.Thms
public import Silmaril.Computability.Pds.Saturation.Thms
public import Silmaril.Computability.Pds.Encode.Thms
public import Silmaril.Computability.Pds.Store.Uniform.Thms

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Normalize

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Normalize

/-! ## Stable deduplication -/

section Dedup

variable {α : Type} [DecidableEq α]

/-- The append-if-absent step. -/
def ddStep (acc : List α) (x : α) : List α := if x ∈ acc then acc else acc ++ [x]

theorem ddStep_pos {acc : List α} {x : α} (h : x ∈ acc) : ddStep acc x = acc := by
  simp [ddStep, h]

theorem ddStep_neg {acc : List α} {x : α} (h : x ∉ acc) : ddStep acc x = acc ++ [x] := by
  simp [ddStep, h]

theorem declDedup_eq (xs : List α) : declDedup xs = xs.foldl ddStep [] := rfl

theorem foldl_mem : ∀ (l acc : List α) (x : α), x ∈ l.foldl ddStep acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc, x => by simp
  | y :: l, acc, x => by
    rw [List.foldl_cons, foldl_mem l]
    unfold ddStep
    by_cases hy : y ∈ acc
    · simp only [hy, ↓reduceIte]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl hy
          · exact Or.inr h
    · simp only [hy, ↓reduceIte, List.mem_append, List.mem_cons]
      simp only [List.not_mem_nil, or_false]
      tauto

theorem foldl_nodup : ∀ (l acc : List α), acc.Nodup → (l.foldl ddStep acc).Nodup
  | [], _, h => h
  | y :: l, acc, h => by
    rw [List.foldl_cons]
    apply foldl_nodup l
    unfold ddStep
    split
    · exact h
    · exact List.nodup_append.mpr ⟨h, List.nodup_singleton y,
        fun a ha b hb hab => by simp at hb; subst hb; subst hab; contradiction⟩

theorem foldl_sublist : ∀ (l acc : List α), List.Sublist (l.foldl ddStep acc) (acc ++ l)
  | [], acc => by simp
  | y :: l, acc => by
    rw [List.foldl_cons]
    by_cases hy : y ∈ acc
    · rw [ddStep_pos hy]
      exact (foldl_sublist l acc).trans (List.Sublist.append_left (List.sublist_cons_self y l) acc)
    · rw [ddStep_neg hy]
      simpa using foldl_sublist l (acc ++ [y])

theorem foldl_filter (p : α → Bool) :
    ∀ (l acc : List α), (l.filter p).foldl ddStep (acc.filter p) = (l.foldl ddStep acc).filter p
  | [], acc => rfl
  | y :: l, acc => by
    rw [List.foldl_cons]
    by_cases hp : p y = true
    · rw [List.filter_cons_of_pos hp, List.foldl_cons]
      by_cases hy : y ∈ acc
      · have hy' : y ∈ acc.filter p := List.mem_filter.mpr ⟨hy, hp⟩
        rw [ddStep_pos hy, ddStep_pos hy']
        exact foldl_filter p l acc
      · have hy' : y ∉ acc.filter p := fun h => hy (List.mem_filter.mp h).1
        rw [ddStep_neg hy, ddStep_neg hy', ← foldl_filter p l (acc ++ [y]), List.filter_append,
          List.filter_singleton, hp]
        rfl
    · have hp' : p y = false := by simpa using hp
      rw [List.filter_cons_of_neg (by simpa using hp)]
      by_cases hy : y ∈ acc
      · rw [ddStep_pos hy]
        exact foldl_filter p l acc
      · rw [ddStep_neg hy, ← foldl_filter p l (acc ++ [y]), List.filter_append,
          List.filter_singleton, hp']
        simp

theorem mem_declDedup {xs : List α} {x : α} : x ∈ declDedup xs ↔ x ∈ xs := by
  rw [declDedup_eq, foldl_mem]
  simp

theorem nodup_declDedup (xs : List α) : (declDedup xs).Nodup :=
  foldl_nodup xs [] List.nodup_nil

theorem declDedup_sublist (xs : List α) : List.Sublist (declDedup xs) xs := by
  rw [declDedup_eq]
  simpa using foldl_sublist xs []

theorem declDedup_filter (p : α → Bool) (xs : List α) :
    declDedup (xs.filter p) = (declDedup xs).filter p := by
  simpa [declDedup_eq] using foldl_filter p xs []

/-! ## Canonical obligation lists -/

theorem mem_canon {S T : List α} {x : α} : x ∈ canon S T ↔ x ∈ S ∧ x ∈ T := by
  simp [canon]

theorem canon_congr {S T T' : List α} (h : ∀ x ∈ S, x ∈ T ↔ x ∈ T') : canon S T = canon S T' :=
  List.filter_congr fun x hx => by simp [h x hx]

theorem canon_canon (S T : List α) : canon S (canon S T) = canon S T :=
  canon_congr fun x hx => by simp [mem_canon, hx]

theorem canon_sublist (S T : List α) : List.Sublist (canon S T) S := List.filter_sublist

theorem canon_sublist_left {S S' : List α} (h : List.Sublist S' S) (T : List α) :
    List.Sublist (canon S' T) (canon S T) := h.filter _

end Dedup

/-! ## One edge -/

theorem mem_of_canonical {S T : List (Nat ⊕ Nat)} (hT : T = canon S T) {x : Nat ⊕ Nat}
    (hx : x ∈ T) : x ∈ S := by
  rw [hT] at hx
  exact (mem_canon.mp hx).1

theorem canon_declDedup {S T : List (Nat ⊕ Nat)} (hT : T = canon S T) :
    canon (declDedup S) T = declDedup T := by
  conv_rhs => rw [hT]
  rw [canon, canon, declDedup_filter]

theorem mem_normTargets {S T : List (Nat ⊕ Nat)} (hT : T = canon S T) {x : Nat ⊕ Nat} :
    x ∈ canon (declDedup S) T ↔ x ∈ T := by
  rw [mem_canon, mem_declDedup]
  exact ⟨fun h => h.2, fun h => ⟨mem_of_canonical hT h, h⟩⟩

theorem normEdge_inj {S : List (Nat ⊕ Nat)} {e e' : Edge (Nat ⊕ Nat) Nat}
    (he : e.targets = canon S e.targets) (he' : e'.targets = canon S e'.targets)
    (h : normEdge (declDedup S) e = normEdge (declDedup S) e') : e = e' := by
  obtain ⟨a, b, T⟩ := e
  obtain ⟨a', b', T'⟩ := e'
  simp only [normEdge, Edge.mk.injEq] at h he he' ⊢
  obtain ⟨rfl, rfl, hT⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  rw [he, he']
  exact canon_congr fun x _ => by rw [← mem_normTargets he, hT, mem_normTargets he']

/-! ## Validity, unpacked -/

theorem valid_iff (q : Query) :
    Checker.valid q = true ↔
      q.edges.Nodup ∧
      (∀ e ∈ q.edges, e.source ∈ q.states ∧ e.letter ∈ q.letters ∧
        e.targets = canon q.states e.targets ∧ ∀ t ∈ e.targets, t.isRight = true) ∧
      (∀ x ∈ q.final, x ∈ q.states) ∧
      (∀ r ∈ q.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ q.states ∧ r.pop ∈ q.letters ∧
        ∀ tg ∈ r.targets, (Sum.inl tg.location : Nat ⊕ Nat) ∈ q.states) ∧
      q.queryState.isLeft = true ∧ q.queryState ∈ q.states := by
  simp only [Checker.valid, Checker.edgeOk, Checker.edgeNoRoot, Checker.ruleOk, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, and_assoc]

/-! ## The normalized query -/

theorem normQuery_final (q : Query) : (normQuery q).automaton.final = q.automaton.final := rfl

theorem normQuery_autEdges (q : Query) :
    (normQuery q).automaton.edges = q.edges.map (normEdge (declDedup q.states)) := rfl

theorem normQuery_edges_nodup {q : Query} (h : Checker.valid q = true) :
    (normQuery q).edges.Nodup := by
  obtain ⟨hnd, he, -⟩ := (valid_iff q).mp h
  exact List.Nodup.map_on (fun e he1 e' he2 heq =>
    normEdge_inj (he e he1).2.2.1 (he e' he2).2.2.1 heq) hnd

theorem valid_normQuery {q : Query} (h : Checker.valid q = true) :
    Checker.valid (normQuery q) = true := by
  obtain ⟨-, he, hf, hr, hl, hm⟩ := (valid_iff q).mp h
  refine (valid_iff _).mpr ⟨normQuery_edges_nodup h, ?_, ?_, ?_, hl, mem_declDedup.mpr hm⟩
  · intro e' he'
    obtain ⟨e, he1, rfl⟩ := List.mem_map.mp he'
    obtain ⟨hs, hlt, hc, hright⟩ := he e he1
    exact ⟨mem_declDedup.mpr hs, hlt, (canon_canon _ _).symm,
      fun t ht => hright t ((mem_normTargets hc).mp ht)⟩
  · exact fun x hx => mem_declDedup.mpr (hf x hx)
  · intro r hr'
    obtain ⟨a, b, c⟩ := hr r hr'
    exact ⟨mem_declDedup.mpr a, b, fun tg htg => mem_declDedup.mpr (c tg htg)⟩

/-- A valid query with duplicate-free declarations is a prepared valid one. -/
theorem preparedValid_of_valid {q : Query} (h : Checker.valid q = true) (hnd : q.states.Nodup) :
    PreparedValid q.states q.letters q.system q.automaton q.queryState where
  nodup := hnd
  q0_mem := ((valid_iff q).mp h).2.2.2.2.2
  edges_nodup := Checker.valid_nodup h
  univ := Checker.valid_cand h
  source_mem r hr := ((Checker.valid_rule h) r hr).1.1
  pop_mem r hr := ((Checker.valid_rule h) r hr).1.2
  roots r hr := ((Checker.valid_rule h) r hr).2

theorem preparedValid_normQuery {q : Query} (h : Checker.valid q = true) :
    PreparedValid (normQuery q).states q.letters q.system (normQuery q).automaton q.queryState :=
  preparedValid_of_valid (valid_normQuery h) (nodup_declDedup _)

/-! ## Acceptance, through membership only -/

theorem accepts_map {S Γ : Type} {A : Automaton S Γ} (f : Edge S Γ → Edge S Γ)
    (hf : ∀ e ∈ A.edges, (f e).source = e.source ∧ (f e).letter = e.letter ∧
      ∀ x, x ∈ (f e).targets ↔ x ∈ e.targets)
    {q : S} {w : List Γ} : Automaton.Accepts ⟨A.edges.map f, A.final⟩ q w ↔ A.Accepts q w := by
  constructor
  · intro h
    induction h with
    | nil hq => exact .nil hq
    | cons e' he' hs hl _ ih =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      obtain ⟨h1, h2, h3⟩ := hf e he
      exact .cons e he (h1.symm.trans hs) (h2.symm.trans hl) fun s hs' => ih s ((h3 s).mpr hs')
  · intro h
    induction h with
    | nil hq => exact .nil hq
    | cons e he hs hl _ ih =>
      obtain ⟨h1, h2, h3⟩ := hf e he
      exact .cons (f e) (List.mem_map_of_mem he) (h1.trans hs) (h2.trans hl)
        fun s hs' => ih s ((h3 s).mp hs')

theorem accepts_normQuery {q : Query} (h : Checker.valid q = true) {s : Nat ⊕ Nat}
    {w : List Nat} : (normQuery q).automaton.Accepts s w ↔ q.automaton.Accepts s w := by
  obtain ⟨-, he, -⟩ := (valid_iff q).mp h
  exact accepts_map (A := q.automaton) (normEdge (declDedup q.states))
    fun e he' => ⟨rfl, rfl, fun _ => mem_normTargets (he e he').2.2.1⟩

theorem configSet_normQuery {q : Query} (h : Checker.valid q = true) :
    configSet (normQuery q).automaton = configSet q.automaton := by
  funext c
  exact propext (accepts_normQuery h)

theorem reaches_normQuery {q : Query} (h : Checker.valid q = true) :
    (normQuery q).system.Reaches (configSet (normQuery q).automaton) (Checker.queryConfig (normQuery q))
      ↔ q.system.Reaches (configSet q.automaton) (Checker.queryConfig q) := by
  rw [configSet_normQuery h]
  rfl

/-! ## Sizes -/

theorem flatMap_length_le_of_sublist {β γ : Type} (f : β → List γ) :
    ∀ {l₁ l₂ : List β}, List.Sublist l₁ l₂ → (l₁.flatMap f).length ≤ (l₂.flatMap f).length
  | _, _, .slnil => le_rfl
  | _, _, .cons a h => by
    have := flatMap_length_le_of_sublist f h
    simp only [List.flatMap_cons, List.length_append]
    omega
  | _, _, .cons_cons a h => by
    have := flatMap_length_le_of_sublist f h
    simp only [List.flatMap_cons, List.length_append]
    omega

theorem storeSyms_length_le {β : Type} (f g : β → List Tok) :
    ∀ (l : List β), (∀ x ∈ l, (f x).length ≤ (g x).length) →
      (storeSyms (l.map f)).length ≤ (storeSyms (l.map g)).length
  | [], _ => le_rfl
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    have h2 := storeSyms_length_le f g l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [storeSyms, recSyms, List.map_cons, List.flatMap_cons, List.length_append,
      List.length_map, List.length_singleton] at h2 ⊢
    omega

theorem stateStore_length_le {xs ys : List (Nat ⊕ Nat)} (h : List.Sublist xs ys) :
    (stateStore xs).length ≤ (stateStore ys).length :=
  flatMap_length_le_of_sublist _ (h.map _)

theorem encListWith_length_le {β : Type} (f : β → List Tok) {l₁ l₂ : List β}
    (h : List.Sublist l₁ l₂) : (encListWith f l₁).length ≤ (encListWith f l₂).length := by
  have h1 := flatMap_length_le_of_sublist f h
  have h2 := h.length_le
  simp only [encListWith, List.length_append, length_encNat]
  omega

theorem encEdge_normEdge_length_le {S : List (Nat ⊕ Nat)} {e : Edge (Nat ⊕ Nat) Nat}
    (he : e.targets = canon S e.targets) :
    (encEdge (normEdge (declDedup S) e)).length ≤ (encEdge e).length := by
  have hs : List.Sublist (canon (declDedup S) e.targets) e.targets := by
    have := canon_sublist_left (declDedup_sublist S) e.targets
    rwa [← he] at this
  have := encListWith_length_le encState hs
  simp only [encEdge, normEdge, List.length_append]
  omega

theorem edgeStore_normQuery_le {q : Query} (h : Checker.valid q = true) :
    (edgeStore (normQuery q).automaton.edges).length ≤ (edgeStore q.automaton.edges).length := by
  obtain ⟨-, he, -⟩ := (valid_iff q).mp h
  show (storeSyms ((q.edges.map (normEdge (declDedup q.states))).map encEdge)).length ≤
    (storeSyms (q.edges.map encEdge)).length
  rw [List.map_map]
  exact storeSyms_length_le _ _ q.edges fun e he' => encEdge_normEdge_length_le (he e he').2.2.1

/-- **The normalized frame is no longer than the original.** -/
theorem queryFrame_normQuery_le {q : Query} (h : Checker.valid q = true) (q0 : Nat ⊕ Nat)
    (word : List Nat) (trailer : List WSym) :
    (queryFrame (normQuery q).states q.system (normQuery q).automaton q.letters q0 word
        trailer).length ≤
      (queryFrame q.states q.system q.automaton q.letters q0 word trailer).length := by
  have h1 := stateStore_length_le (declDedup_sublist q.states)
  have h2 := edgeStore_normQuery_le h
  simp only [queryFrame, genFrame, List.length_append, List.length_cons, normQuery_final]
  change (stateStore (declDedup q.states)).length + _ ≤ _ at *
  omega

/-! ## The prepared machine on the normalized frame -/

open Silmaril.Computability.Pds.Stage in
/-- **The prepared machine, run on the normalized frame, decides the original query.** Its
bound is in the original frame's length. -/
theorem normalized_reaches {q : Query} (h : Checker.valid q = true) (trailer : List WSym)
    (w : WSt) :
    ∃ (j : Nat) (w' : WSt) (b : Bool),
      j ≤ 2 ^ (129 * ((queryFrame q.states q.system q.automaton q.letters q.queryState q.stack
        trailer).length + 1)) ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] [] (queryFrame (normQuery q).states q.system
          (normQuery q).automaton q.letters q.queryState q.stack trailer) [] [] [] [] []))
        (whlt w' (wska [bitSym b] [] (stateStore q.final) [] trailer [] [] [] [] [])) ∧
      (b = true ↔ q.system.Reaches (configSet q.automaton) (Checker.queryConfig q)) := by
  have hq := Checker.valid_queryState h
  have hle := queryFrame_normQuery_le h q.queryState q.stack trailer
  have V := preparedValid_normQuery h
  rw [hq] at V hle ⊢
  have C := preparedCaps_of_frame (normQuery q).states q.letters q.system (normQuery q).automaton
    (Sum.inl (Checker.queryConfig q).location) (Checker.queryConfig q).stack trailer
  obtain ⟨j, w', b, hj, hrun, hb⟩ := query_reaches_uniform (normQuery q).states q.letters q.system
    (normQuery q).automaton (configSet q.automaton) (Checker.queryConfig q) _ trailer w C V
    (Checker.valid_noRootTargets (valid_normQuery h))
    (fun d hd => by rwa [configSet_normQuery h] at hd)
    (fun d hd => by rwa [configSet_normQuery h])
  refine ⟨j, w', b, ?_, hrun, hb⟩
  refine hj.trans ((queryCostU_le _).trans (Nat.pow_le_pow_right (by decide) ?_))
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hle 1)

end Silmaril.Proofs.Computability.Pds.Normalize

end
