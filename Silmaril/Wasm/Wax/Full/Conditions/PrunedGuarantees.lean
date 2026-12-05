module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs

@[expose] public section

/-! # Contracts for pruned representative search

The search contract is parameterized over a sound fixed-outcome predicate. The
proofs here concern actual configuration representatives, before connecting the
predicate to `evalPartial` or to the recursive visitor. -/

namespace Silmaril.Wasm.Wax.Full.Conditions

abbrev Vector (α : Type) (β : Type) := α → β

def FixedOutcome {α β : Type} (outcome : Vector α β) (block : List α) (v : β) : Prop :=
  block ≠ [] ∧ ∀ x ∈ block, outcome x = v

theorem fixedOutcome_head {α β : Type} (outcome : Vector α β) {block : List α} {v : β}
    (h : FixedOutcome outcome block v) : outcome (block.head h.1) = v := by
  exact h.2 _ (List.head_mem h.1)

def FixedSound {α β : Type} (outcome : Vector α β)
    (block : List α) (v : β) : Prop :=
  ∀ x ∈ block, outcome x = v

theorem fixedSound_first {α β : Type} (outcome : Vector α β)
    {block : List α} {v : β} (hne : block ≠ [])
    (hfixed : FixedSound outcome block v) :
    outcome (block.head hne) = v :=
  hfixed _ (List.head_mem hne)

def greedyFrom {α β : Type} [BEq β] (key : α → β)
    (seen : List β) : List α → List β × List α
  | [] => (seen, [])
  | x :: xs =>
    if seen.contains (key x) then
      greedyFrom key seen xs
    else
      let (seen', out) := greedyFrom key (key x :: seen) xs
      (seen', x :: out)

def greedyFirst {α β : Type} [BEq β] (key : α → β) (xs : List α) : List α :=
  (greedyFrom key [] xs).2

theorem greedyFrom_single_key {α β : Type} [BEq β] [ReflBEq β] (key : α → β)
    (seen : List β) {x : α} {xs : List α}
    (hseen : (key x :: seen).contains (key x) = true)
    (hconst : ∀ y ∈ xs, key y = key x) :
    (greedyFrom key (key x :: seen) xs).2 = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : key y = key x := hconst y (by simp)
    have hys : ∀ z ∈ ys, key z = key x := by
      intro z hz
      exact hconst z (by simp [hz])
    have hyseen : (key x :: seen).contains (key y) = true := by simp [hy, hseen]
    simp only [greedyFrom, hyseen, ↓reduceIte]
    exact ih hys

theorem greedyFirst_constant_block {α β : Type} [BEq β] [ReflBEq β] (key : α → β)
    {x : α} {xs : List α} (hconst : ∀ y ∈ xs, key y = key x) :
    greedyFirst key (x :: xs) = [x] := by
  have hseen : (key x :: ([] : List β)).contains (key x) = true := by simp
  have hrest := greedyFrom_single_key key [] hseen hconst
  simp [greedyFirst, greedyFrom, hrest]

theorem greedyFrom_seen {α β : Type} [BEq β] [ReflBEq β] (key : α → β)
    (seen : List β) {x : α} {xs : List α}
    (hconst : ∀ y ∈ xs, key y = key x) :
    (greedyFrom key (key x :: seen) xs).2 = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : key y = key x := hconst y (by simp)
    have hys : ∀ z ∈ ys, key z = key x := by
      intro z hz
      exact hconst z (by simp [hz])
    have hcontains : (key x :: seen).contains (key y) = true := by simp [hy]
    simp only [greedyFrom, hcontains, ↓reduceIte]
    exact ih hys

theorem greedyFrom_seen_block {α β : Type} [BEq β] [ReflBEq β]
    (key : α → β) (seen : List β) {x : α} {xs : List α}
    (hseen : seen.contains (key x) = true)
    (hconst : ∀ y ∈ xs, key y = key x) :
    greedyFrom key seen (x :: xs) = (seen, []) := by
  simp only [greedyFrom, hseen, ↓reduceIte]
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : key y = key x := hconst y (by simp)
    have hys : ∀ z ∈ ys, key z = key x := by
      intro z hz
      exact hconst z (by simp [hz])
    have hyseen : seen.contains (key y) = true := by simp [hy, hseen]
    simp [greedyFrom, hyseen, ih hys]

theorem greedyFrom_seen_prefix_append {α β : Type} [BEq β] [ReflBEq β]
    (key : α → β) (seen : List β) {k : β} {xs suffix : List α}
    (hseen : seen.contains k = true)
    (hconst : ∀ y ∈ xs, key y = k) :
    greedyFrom key seen (xs ++ suffix) = greedyFrom key seen suffix := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : key x = k := hconst x (by simp)
    have hxs : ∀ y ∈ xs, key y = k := by
      intro y hy
      exact hconst y (by simp [hy])
    have hxseen : seen.contains (key x) = true := by simp [hx, hseen]
    simp only [List.cons_append, greedyFrom, hxseen, ↓reduceIte]
    exact ih hxs

theorem greedyFrom_block_append {α β : Type} [BEq β] [ReflBEq β]
    (key : α → β) (seen : List β) {x : α} {xs suffix : List α}
    (hconst : ∀ y ∈ xs, key y = key x) :
    greedyFrom key seen ((x :: xs) ++ suffix) =
      greedyFrom key seen (x :: suffix) := by
  by_cases hseen : seen.contains (key x) = true
  · have hdrop := greedyFrom_seen_prefix_append key seen hseen
      (xs := xs) (suffix := suffix) hconst
    simp only [List.cons_append, greedyFrom, hseen, ↓reduceIte]
    exact hdrop
  · have hnew : (key x :: seen).contains (key x) = true := by simp
    have hdrop := greedyFrom_seen_prefix_append key (key x :: seen) hnew
      (xs := xs) (suffix := suffix) hconst
    have hseenFalse : seen.contains (key x) = false := by simp [hseen]
    simpa [greedyFrom, hseenFalse] using
      congrArg (fun p : List β × List α => (p.1, x :: p.2)) hdrop

def blockHeads {α : Type} : List (List α) → List α :=
  List.filterMap List.head?

def BlocksConstant {α β : Type} (key : α → β) (blocks : List (List α)) : Prop :=
  ∀ block ∈ blocks, ∃ x xs, block = x :: xs ∧ ∀ y ∈ xs, key y = key x

def OrderedBlocks {α : Type} (blocks : List (List α)) : Prop :=
  blocks.all (· ≠ [])

theorem greedyFrom_flatten_blocks {α β : Type} [BEq β] [ReflBEq β]
    (key : α → β) (seen : List β) (blocks : List (List α))
    (hblocks : OrderedBlocks blocks)
    (hconstant : BlocksConstant key blocks) :
    greedyFrom key seen blocks.flatten =
      greedyFrom key seen (blockHeads blocks) := by
  induction blocks generalizing seen with
  | nil => rfl
  | cons block rest ih =>
    simp only [OrderedBlocks, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hblocks
    have hrest : OrderedBlocks rest := hblocks.2
    have hconstantRest : BlocksConstant key rest := by
      intro b hb
      exact hconstant b (by simp [hb])
    obtain ⟨x, xs, rfl, hconst⟩ := hconstant block (by simp)
    have hstep := greedyFrom_block_append key seen (xs := xs)
      (suffix := rest.flatten) hconst
    change greedyFrom key seen ((x :: xs) ++ rest.flatten) =
      greedyFrom key seen (x :: blockHeads rest)
    rw [hstep]
    by_cases hseen : seen.contains (key x) = true
    · simp only [greedyFrom, hseen, ↓reduceIte]
      exact ih seen hrest hconstantRest
    · have hnew : (key x :: seen).contains (key x) = true := by simp
      have hseenFalse : seen.contains (key x) = false := by simp [hseen]
      simpa [greedyFrom, hseenFalse] using
        congrArg (fun p : List β × List α => (p.1, x :: p.2))
          (ih (key x :: seen) hrest hconstantRest)

theorem nonempty_blocks_le_flatten_length {α : Type} {blocks : List (List α)}
    (hblocks : OrderedBlocks blocks) : blocks.length ≤ blocks.flatten.length := by
  induction blocks with
  | nil => simp
  | cons block rest ih =>
    simp only [OrderedBlocks, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hblocks
    have hlen : 0 < block.length := List.length_pos_iff.mpr hblocks.1
    simp only [List.length_flatten] at ih
    have hrest := ih hblocks.2
    simp only [List.length_cons, List.length_flatten, List.map_cons, List.sum_cons]
    omega

end Silmaril.Wasm.Wax.Full.Conditions
