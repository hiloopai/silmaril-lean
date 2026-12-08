module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs

@[expose] public section

/-! # Proofs: export order

Generic facts about grouping a list by a key in the order of a list of keys
(`T.flatMap fun x => E.filter (key · == x)`, the shape of `Convert.loweredExports`), then the
necessity of the export check for `Convert.decompile` and its instances on `fieldTargets`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ExportOrder

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder

/-! ## Grouping a list by a key, in the order of a list of keys -/

section Generic

variable {α β : Type} [DecidableEq β] (key : α → β)

theorem mem_blocks (T : List β) (E : List α) (e : α) :
    e ∈ T.flatMap (fun x => E.filter fun a => key a == x) ↔ e ∈ E ∧ key e ∈ T := by
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, he, rfl⟩
    exact ⟨he, hx⟩
  · rintro ⟨he, hk⟩
    exact ⟨key e, hk, he, rfl⟩

/-- Dropping the elements of key `x` changes no block of a key list that does not contain `x`. -/
theorem blocks_filter_ne (x : β) (T : List β) (hx : x ∉ T) (E : List α) :
    T.flatMap (fun y => E.filter fun a => key a == y) =
      T.flatMap (fun y => (E.filter fun a => !(key a == x)).filter fun a => key a == y) := by
  induction T with
  | nil => rfl
  | cons y T ih =>
    have hy : y ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
    have hT : x ∉ T := fun h => hx (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons, List.flatMap_cons, ih hT, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro a _
    by_cases h : key a = y
    · subst h
      simp [hy]
    · simp [h]

theorem blocks_perm : ∀ (T : List β) (E : List α), T.Nodup → (∀ e ∈ E, key e ∈ T) →
    (T.flatMap fun x => E.filter fun a => key a == x).Perm E
  | [], E, _, hE => by
    cases E with
    | nil => exact List.Perm.refl _
    | cons e _ => exact absurd (hE e (List.mem_cons_self ..)) (List.not_mem_nil)
  | x :: T, E, hT, hE => by
    rw [List.nodup_cons] at hT
    rw [List.flatMap_cons, blocks_filter_ne key x T hT.1]
    have ih := blocks_perm T (E.filter fun a => !(key a == x)) hT.2 (by
      intro e he
      rw [List.mem_filter] at he
      have := hE e he.1
      rw [List.mem_cons] at this
      rcases this with h | h
      · simp [h] at he
      · exact h)
    exact (ih.append_left _).trans (List.filter_append_perm _ E)

/-- Up to reordering: `T.Nodup` makes grouping a permutation exactly when every key is in `T`. -/
theorem blocks_perm_iff (T : List β) (E : List α) (hT : T.Nodup) :
    (T.flatMap fun x => E.filter fun a => key a == x).Perm E ↔ ∀ e ∈ E, key e ∈ T := by
  exact ⟨fun h e he => ((mem_blocks key T E e).mp (h.mem_iff.mpr he)).2,
    blocks_perm key T E hT⟩

theorem flatMap_ite_self (L : List α) (x : β) :
    ∀ T : List β, T.Nodup → x ∈ T → (T.flatMap fun y => if y = x then L else []) = L
  | [], _, h => absurd h List.not_mem_nil
  | y :: T, hT, hx => by
    rw [List.nodup_cons] at hT
    rw [List.flatMap_cons]
    by_cases hy : y = x
    · subst hy
      have : (T.flatMap fun z => if z = y then L else []) = [] := by
        simp only [List.flatMap_eq_nil_iff, ite_eq_right_iff]
        intro z hz hzy
        exact absurd (hzy ▸ hz) hT.1
      simp [this]
    · have hx' : x ∈ T := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hy
        · exact h
      simp [hy, flatMap_ite_self L x T hT.2 hx']

/-- Grouping is idempotent: a grouped list is already grouped. -/
theorem blocks_blocks (T : List β) (E : List α) (hT : T.Nodup) :
    (T.flatMap fun x => (T.flatMap fun y => E.filter fun a => key a == y).filter
        fun a => key a == x) =
      T.flatMap fun x => E.filter fun a => key a == x := by
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  rw [List.filter_flatMap]
  have : ∀ y, (E.filter fun a => key a == y).filter (fun a => key a == x) =
      if y = x then E.filter (fun a => key a == x) else [] := by
    intro y
    rw [List.filter_filter]
    by_cases hy : y = x
    · subst hy
      simp
    · simp only [hy, ↓reduceIte, List.filter_eq_nil_iff, Bool.and_eq_true, beq_iff_eq, not_and]
      intro a _ h1 h2
      exact hy (h2 ▸ h1)
  simp only [this]
  exact flatMap_ite_self _ x T hT hx

theorem pairwise_idxOf : ∀ T : List β, T.Nodup → T.Pairwise fun x y => T.idxOf x < T.idxOf y
  | [], _ => List.Pairwise.nil
  | x :: T, hT => by
    rw [List.nodup_cons] at hT
    have hne : ∀ y ∈ T, (x == y) = false := fun y hy => by
      simp only [beq_eq_false_iff_ne]
      rintro rfl
      exact hT.1 hy
    refine List.Pairwise.cons ?_ ((pairwise_idxOf T hT.2).imp_of_mem ?_)
    · intro y hy
      simp [List.idxOf_cons, hne y hy]
    · intro a b ha hb h
      simp only [List.idxOf_cons, hne a ha, hne b hb, Bool.false_eq_true, ↓reduceIte]
      omega

/-- A list whose `p`-elements all precede its other elements splits into the two filters. -/
theorem filter_append_filter_of_pairwise (p : α → Bool) :
    ∀ E : List α, E.Pairwise (fun a b => p b = true → p a = true) →
      E.filter p ++ E.filter (fun a => !p a) = E
  | [], _ => rfl
  | a :: E, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : p a = true
    · simp [ha, filter_append_filter_of_pairwise p E h.2]
    · have hn : ∀ b ∈ E, p b = false := fun b hb => by
        cases hpb : p b
        · rfl
        · exact absurd (h.1 b hb hpb) ha
      have h1 : E.filter p = [] := List.filter_eq_nil_iff.mpr (fun b hb => by simp [hn b hb])
      have h2 : E.filter (fun a => !p a) = E :=
        List.filter_eq_self.mpr (fun b hb => by simp [hn b hb])
      simp [ha, h1, h2]

/-- **Sortedness characterization.** For `T` without duplicates, a list is grouped by `T` iff
every key is in `T` and keys appear in `T`-order (positions nondecreasing). -/
theorem blocks_eq_iff (T : List β) (E : List α) (hT : T.Nodup) :
    (T.flatMap fun x => E.filter fun a => key a == x) = E ↔
      (∀ e ∈ E, key e ∈ T) ∧ E.Pairwise fun a b => T.idxOf (key a) ≤ T.idxOf (key b) := by
  constructor
  · intro h
    refine ⟨fun e he => ((mem_blocks key T E e).mp (by rw [h]; exact he)).2, ?_⟩
    rw [← h, List.pairwise_flatMap]
    refine ⟨fun x _ => ?_, (pairwise_idxOf T hT).imp fun hlt a ha b hb => ?_⟩
    · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_
        (List.pairwise_of_forall (fun _ _ => trivial))
      intro a b ha hb _
      simp only [List.mem_filter, beq_iff_eq] at ha hb
      rw [ha.2, hb.2]
    · simp only [List.mem_filter, beq_iff_eq] at ha hb
      rw [ha.2, hb.2]
      exact Nat.le_of_lt hlt
  · rintro ⟨hE, hs⟩
    induction T generalizing E with
    | nil =>
      cases E with
      | nil => rfl
      | cons e _ => exact absurd (hE e (List.mem_cons_self ..)) List.not_mem_nil
    | cons x T ih =>
      rw [List.nodup_cons] at hT
      have hidx : ∀ e : α, key e ≠ x → (x :: T).idxOf (key e) = T.idxOf (key e) + 1 := by
        intro e he
        simp only [List.idxOf_cons]
        have : (x == key e) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun h => he h.symm
        simp [this]
      rw [List.flatMap_cons, blocks_filter_ne key x T hT.1]
      have hE' : ∀ e ∈ E.filter (fun a => !(key a == x)), key e ∈ T := by
        intro e he
        rw [List.mem_filter] at he
        rcases List.mem_cons.mp (hE e he.1) with h | h
        · simp [h] at he
        · exact h
      have hs' : (E.filter fun a => !(key a == x)).Pairwise
          fun a b => T.idxOf (key a) ≤ T.idxOf (key b) := by
        refine (hs.sublist List.filter_sublist).imp_of_mem ?_
        intro a b ha hb hab
        simp only [List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at ha hb
        rw [hidx a ha.2, hidx b hb.2] at hab
        omega
      rw [ih _ hT.2 hE' hs']
      refine filter_append_filter_of_pairwise (fun a => key a == x) E
        (hs.imp fun {a b} hab hb => ?_)
      simp only [beq_iff_eq] at hb ⊢
      have h0 : (x :: T).idxOf (key b) = 0 := by simp [hb]
      rw [h0] at hab
      by_contra hne
      rw [hidx a hne] at hab
      omega

end Generic

theorem fieldOrder_of_decompile{m : Wasm.Module} {d : Wax.Full.Module Wax.Full.Loc}
    (h : Convert.decompile m = .ok d) : ExportsInFieldOrder m := by
  unfold ExportsInFieldOrder
  by_contra hne
  simp only [Convert.decompile] at h
  rcases hI : Input.ofModule m with e | v <;> rcases hF : Stack.foldModule? m with _ | bodies <;>
    simp only [hI, hF] at h
  · cases h
  · cases h
  · cases h
  · split at h
    · rename_i hc
      exact hne (beq_iff_eq.mp hc)
    · cases h

/-! ## The export section -/

theorem loweredExports_eq (m : Wasm.Module) :
    Convert.loweredExports m (nfi m) (ngi m) =
      (fieldTargets m).flatMap fun x => m.exports.filter fun e => e.index == x := rfl

theorem exportKey_injective (a b : Export) (h : exportKey a = exportKey b) : a = b := by
  cases a
  cases b
  simp only [exportKey, Prod.mk.injEq] at h
  rw [h.1, h.2]

theorem exportsInFieldOrder_iff (m : Wasm.Module) :
    ExportsInFieldOrder m ↔ Convert.loweredExports m (nfi m) (ngi m) = m.exports :=
  List.map_inj_right exportKey_injective

theorem loweredExports_perm_iff (m : Wasm.Module) (hT : (fieldTargets m).Nodup) :
    (Convert.loweredExports m (nfi m) (ngi m)).Perm m.exports ↔
      ∀ e ∈ m.exports, e.index ∈ fieldTargets m :=
  blocks_perm_iff Export.index (fieldTargets m) m.exports hT

theorem exportsInFieldOrder_iff_sorted (m : Wasm.Module) (hT : (fieldTargets m).Nodup) :
    ExportsInFieldOrder m ↔ (∀ e ∈ m.exports, e.index ∈ fieldTargets m) ∧
      m.exports.Pairwise fun a b => targetRank m a.index ≤ targetRank m b.index := by
  rw [exportsInFieldOrder_iff]
  exact blocks_eq_iff Export.index (fieldTargets m) m.exports hT

theorem withFieldOrderExports_inFieldOrder (m : Wasm.Module) (hT : (fieldTargets m).Nodup) :
    ExportsInFieldOrder (withFieldOrderExports m) := by
  rw [exportsInFieldOrder_iff]
  exact blocks_blocks Export.index (fieldTargets m) m.exports hT

theorem withFieldOrderExports_eq_self_iff (m : Wasm.Module) :
    withFieldOrderExports m = m ↔ ExportsInFieldOrder m := by
  rw [exportsInFieldOrder_iff]
  constructor
  · intro h
    exact (congrArg Wasm.Module.exports h : _)
  · intro h
    cases m
    simp only [withFieldOrderExports] at h ⊢
    rw [h]

/-! ## Index-space bounds

`fieldTargets m` is, up to reordering, the function targets `idx 0, …, idx (nfi m + F - 1)`
followed by the global targets `idx 0, …, idx (ngi m + G - 1)`, where `F` and `G` count the
defined functions and globals (`fieldTargets_perm`). It has no duplicates exactly when both
counts are at most `2^32`, so that `Convert.idx` does not wrap. -/

/-- The function target of a raw index. -/
abbrev funcT (n : Nat) : ExternIdx := .func ⟨Convert.idx n⟩

/-- The global target of a raw index. -/
abbrev globalT (n : Nat) : ExternIdx := .global ⟨Convert.idx n⟩

/-- The memory target of a raw index. -/
abbrev memT (n : Nat) : ExternIdx := .memory ⟨Convert.idx n⟩

/-- The step of the `importTargets` fold. -/
def importStep (acc : List ExternIdx × Nat × Nat) (im : Import) : List ExternIdx × Nat × Nat :=
  let (xs, nf, ng) := acc
  match im.type with
  | .func _ => (xs ++ [.func ⟨Convert.idx nf⟩], nf + 1, ng)
  | .global _ => (xs ++ [.global ⟨Convert.idx ng⟩], nf, ng + 1)
  | _ => (xs, nf, ng)

/-- Whether an import is a function import. -/
def isFuncImport (im : Import) : Bool := match im.type with | .func _ => true | _ => false

/-- Whether an import is a global import (the predicate `ngi` counts). -/
def isGlobalImport (im : Import) : Bool := match im.type with | .global _ => true | _ => false

theorem importTargets_eq (m : Wasm.Module) :
    importTargets m = (m.imports.foldl importStep ([], 0, 0)).1 := rfl

/-- `nfi` counts exactly the function imports, the imports the fold numbers as functions. -/
theorem nfi_eq (m : Wasm.Module) : nfi m = (m.imports.filter isFuncImport).length := by
  unfold nfi Wasm.Module.importedFunctions
  induction m.imports with
  | nil => rfl
  | cons im l ih =>
    rcases im with ⟨_, _, t⟩
    cases t <;> simp [List.filter_cons, isFuncImport, ih]

theorem ngi_eq (m : Wasm.Module) : ngi m = (m.imports.filter isGlobalImport).length := rfl

theorem foldl_importStep : ∀ (l : List Import) (xs : List ExternIdx) (nf ng : Nat),
    ∃ ys, l.foldl importStep (xs, nf, ng) =
        (xs ++ ys, nf + (l.filter isFuncImport).length, ng + (l.filter isGlobalImport).length) ∧
      ys.Perm ((List.range' nf (l.filter isFuncImport).length).map funcT ++
        (List.range' ng (l.filter isGlobalImport).length).map globalT)
  | [], xs, nf, ng => ⟨[], by simp⟩
  | im :: l, xs, nf, ng => by
    rcases im with ⟨mn, nm, t⟩
    cases t with
    | func t =>
      obtain ⟨ys, h, hp⟩ := foldl_importStep l (xs ++ [funcT nf]) (nf + 1) ng
      refine ⟨funcT nf :: ys, ?_, ?_⟩
      · simp only [List.foldl_cons, importStep, List.filter_cons, isFuncImport, isGlobalImport,
          ↓reduceIte, List.length_cons] at h ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [h]
        simp only [List.append_assoc, List.cons_append, List.nil_append, Prod.mk.injEq,
          true_and, and_true]
        omega
      · simp only [List.filter_cons, isFuncImport, isGlobalImport, ↓reduceIte,
          Bool.false_eq_true, List.length_cons, List.range'_succ, List.map_cons,
          List.cons_append] at hp ⊢
        exact hp.cons _
    | global t =>
      obtain ⟨ys, h, hp⟩ := foldl_importStep l (xs ++ [globalT ng]) nf (ng + 1)
      refine ⟨globalT ng :: ys, ?_, ?_⟩
      · simp only [List.foldl_cons, importStep, List.filter_cons, isFuncImport, isGlobalImport,
          ↓reduceIte, List.length_cons] at h ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [h]
        simp only [List.append_assoc, List.cons_append, List.nil_append, Prod.mk.injEq,
          true_and]
        omega
      · simp only [List.filter_cons, isFuncImport, isGlobalImport, ↓reduceIte,
          Bool.false_eq_true, List.length_cons, List.range'_succ, List.map_cons] at hp ⊢
        exact (hp.cons _).trans List.perm_middle.symm
    | tag t | memory t | table t =>
      obtain ⟨ys, h, hp⟩ := foldl_importStep l xs nf ng
      exact ⟨ys, by simpa [importStep, isFuncImport, isGlobalImport] using h,
        by simpa [isFuncImport, isGlobalImport] using hp⟩

theorem importTargets_perm (m : Wasm.Module) :
    (importTargets m).Perm
      ((List.range (nfi m)).map funcT ++ (List.range (ngi m)).map globalT) := by
  obtain ⟨ys, h, hp⟩ := foldl_importStep m.imports [] 0 0
  rw [importTargets_eq, h, nfi_eq, ngi_eq, List.range_eq_range', List.range_eq_range']
  simpa using hp

/-- The function and global targets, without the memory block. -/
def fgTargets (m : Wasm.Module) : List ExternIdx :=
  importTargets m ++
    (List.range m.globals.length).map (fun i => ExternIdx.global ⟨Convert.idx (ngi m + i)⟩) ++
    (List.range m.funcs.length).map (fun i => ExternIdx.func ⟨Convert.idx (nfi m + i)⟩)

theorem fgTargets_perm (m : Wasm.Module) :
    (fgTargets m).Perm ((List.range (nfi m + m.funcs.length)).map funcT ++
      (List.range (ngi m + m.globals.length)).map globalT) := by
  have hf : (List.range (nfi m + m.funcs.length)).map funcT =
      (List.range (nfi m)).map funcT ++
        (List.range m.funcs.length).map fun i => funcT (nfi m + i) := by
    rw [List.range_add, List.map_append, List.map_map]
    rfl
  have hg : (List.range (ngi m + m.globals.length)).map globalT =
      (List.range (ngi m)).map globalT ++
        (List.range m.globals.length).map fun i => globalT (ngi m + i) := by
    rw [List.range_add, List.map_append, List.map_map]
    rfl
  rw [hf, hg]
  unfold fgTargets
  refine (((importTargets_perm m).append_right _).append_right _).trans ?_
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  refine (List.perm_append_comm.append_left _).trans ?_
  simp only [← List.append_assoc]
  exact List.perm_append_comm.append_right _

/-- `fieldTargets m` up to reordering: all function targets, then all global targets, then all
memory targets. -/
theorem fieldTargets_perm (m : Wasm.Module) :
    (fieldTargets m).Perm ((List.range (nfi m + m.funcs.length)).map funcT ++
      (List.range (ngi m + m.globals.length)).map globalT ++
      (List.range m.memories.length).map memT) := by
  have h := fgTargets_perm m
  have he : fieldTargets m = importTargets m ++ memTargets m ++
      ((List.range m.globals.length).map (fun i => ExternIdx.global ⟨Convert.idx (ngi m + i)⟩) ++
        (List.range m.funcs.length).map (fun i => ExternIdx.func ⟨Convert.idx (nfi m + i)⟩)) := by
    simp only [fieldTargets, List.append_assoc]
  have hm : memTargets m = (List.range m.memories.length).map memT := rfl
  rw [he, hm]
  unfold fgTargets at h
  rw [List.perm_iff_count] at h ⊢
  intro a
  have := h a
  simp only [List.count_append] at this ⊢
  omega

/-- Raw indices `0, …, n - 1` stay distinct under `Convert.idx` exactly when `n ≤ 2^32`. -/
theorem nodup_map_range_iff {k : Nat → ExternIdx}
    (hk : ∀ a b, k a = k b ↔ a % 2 ^ 32 = b % 2 ^ 32) (n : Nat) :
    ((List.range n).map k).Nodup ↔ n ≤ 2 ^ 32 := by
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  simp only [List.mem_range, hk]
  constructor
  · intro h
    by_contra hn
    have := h 0 (by omega) (2 ^ 32) (by omega) (by simp)
    omega
  · intro h a ha b hb hab
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab

theorem funcT_eq_iff (a b : Nat) : funcT a = funcT b ↔ a % 2 ^ 32 = b % 2 ^ 32 := by
  simp [funcT, Convert.idx, Fin.ext_iff, Idx.mk.injEq]

theorem globalT_eq_iff (a b : Nat) : globalT a = globalT b ↔ a % 2 ^ 32 = b % 2 ^ 32 := by
  simp [globalT, Convert.idx, Fin.ext_iff, Idx.mk.injEq]

theorem memT_eq_iff (a b : Nat) : memT a = memT b ↔ a % 2 ^ 32 = b % 2 ^ 32 := by
  simp [memT, Convert.idx, Fin.ext_iff, Idx.mk.injEq]

theorem fieldTargets_nodup_iff (m : Wasm.Module) :
    (fieldTargets m).Nodup ↔
      nfi m + m.funcs.length ≤ 2 ^ 32 ∧ ngi m + m.globals.length ≤ 2 ^ 32 ∧
        m.memories.length ≤ 2 ^ 32 := by
  rw [(fieldTargets_perm m).nodup_iff, List.nodup_append, List.nodup_append,
    nodup_map_range_iff funcT_eq_iff, nodup_map_range_iff globalT_eq_iff,
    nodup_map_range_iff memT_eq_iff]
  constructor
  · exact fun h => ⟨h.1.1, h.1.2.1, h.2.1⟩
  · refine fun h => ⟨⟨h.1, h.2.1, ?_⟩, h.2.2, ?_⟩
    · simp
    · intro a ha b hb hab
      subst hab
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with ha | ha <;> obtain ⟨_, _, h⟩ := List.mem_map.mp ha <;>
        cases h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ExportOrder
