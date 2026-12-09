module

public import Silmaril.Prelude.BinTree.Thms
public import Silmaril.Prelude.SegmentMap.TaggedScope.Thms
public import Silmaril.Prelude.SegmentMap.TaggedScope.Tree.Defs
public meta import Silmaril.Prelude.SegmentMap.TaggedScope.Tree.Defs

@[expose] public section

namespace Silmaril.SegmentMap

open Silmaril.Footprint Silmaril.Interval

universe u

variable {Tag : Type u}

namespace TaggedScope.Tree

theorem sorted_perm (table : TaggedScope Tag) :
    (sorted table).Perm table.leaves :=
  List.mergeSort_perm table.leaves _

theorem sorted_pairwise_start (table : TaggedScope Tag) :
    List.Pairwise (fun left right : Leaf Tag => left.span.start ≤ right.span.start) (sorted table) := by
  unfold sorted
  apply List.Pairwise.imp (R := fun a b : Leaf Tag => decide (a.span.start ≤ b.span.start) = true)
  · simp
  · apply List.pairwise_mergeSort
    · intro a b c hab hbc
      simp_all
      omega
    · intro a b
      simp_all
      omega

theorem materialize_map_range (leaves : List (Leaf Tag)) (fallback : Leaf Tag)
    (_nonempty : leaves ≠ []) :
    (List.range' 0 leaves.length).map (materialize leaves fallback) = leaves := by
  have hget : ∀ (xs : List (Leaf Tag)) (index), (hi : index < xs.length) →
      materialize xs fallback index = xs[index]'hi := by
    intro xs
    induction xs with
    | nil => intro index hi; simp at hi
    | cons head tail ih =>
        intro index hi
        cases index with
        | zero => rfl
        | succ index =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
            exact ih index hi
  have hmap : ∀ n, n ≤ leaves.length →
      (List.range' 0 n).map (materialize leaves fallback) = leaves.take n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        intro hn
        rw [List.range'_concat, List.map_append, ih (by omega)]
        simp only [List.map_singleton, Nat.zero_add, Nat.one_mul]
        rw [hget leaves n (by omega)]
        exact List.take_append_getElem (l := leaves) (i := n) (by omega)
  rw [hmap leaves.length (by rfl), List.take_length]

theorem leaves_balanced_materialize (leaves : List (Leaf Tag)) (fallback : Leaf Tag)
    (nonempty : leaves ≠ []) :
    (BinTree.balanced (materialize leaves fallback) leaves.length).leaves = leaves := by
  exact (BinTree.leaves_balanced (materialize leaves fallback) leaves.length
    (List.length_pos_iff.mpr nonempty) 0).trans (materialize_map_range leaves fallback nonempty)

theorem build_forget (table : TaggedScope Tag) {tree : ATree Nat (Leaf Tag)}
    (h : build table = some tree) : tree.forget.leaves = sorted table := by
  cases hs : sorted table with
  | nil => simp [build, hs] at h
  | cons fallback rest =>
      simp [build, hs] at h
      subst tree
      rw [BinTree.forget_annotate]
      simpa [List.length_cons] using
        leaves_balanced_materialize (fallback :: rest) fallback (by simp)

theorem leaves_perm (table : TaggedScope Tag) {tree : ATree Nat (Leaf Tag)}
    (h : build table = some tree) : tree.leaves.Perm table.leaves := by
  change tree.forget.leaves.Perm table.leaves
  rw [build_forget table h]
  exact sorted_perm table

theorem measured (table : TaggedScope Tag) {tree : ATree Nat (Leaf Tag)}
    (h : build table = some tree) : tree.Measured measure combine := by
  cases hs : sorted table with
  | nil => simp [build, hs] at h
  | cons fallback rest =>
      simp [build, hs] at h
      subst tree
      exact BinTree.measured_annotate measure combine _

theorem leftBalanced (table : TaggedScope Tag) {tree : ATree Nat (Leaf Tag)}
    (h : build table = some tree) : tree.forget.LeftBalanced := by
  cases hs : sorted table with
  | nil => simp [build, hs] at h
  | cons fallback rest =>
      simp [build, hs] at h
      subst tree
      rw [BinTree.forget_annotate]
      exact BinTree.leftBalanced_balanced _ _ _

private def Ordered (leaves : List (Leaf Tag)) : Prop :=
  leaves.Pairwise (fun left right => left.span.stop ≤ right.span.start)

private theorem ordered_of_sorted {xs : List (Leaf Tag)}
    (starts : List.Pairwise (fun left right : Leaf Tag => left.span.start ≤ right.span.start) xs)
    (disjoint : List.Pairwise (fun left right : Leaf Tag => Disjoint left.scope right.scope) xs) :
    Ordered xs := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons head tail ih =>
      rw [List.pairwise_cons] at starts disjoint
      apply List.pairwise_cons.mpr
      constructor
      · intro right hr
        by_contra hstop
        have hright : right.span.start < right.span.stop := by
          simpa [Span.Absolute.stop] using right.positive
        have hleft : head.covers right.span.start := ⟨starts.1 right hr, by omega⟩
        have hright' : right.covers right.span.start := ⟨by omega, hright⟩
        have hd := disjoint.1 right hr
        exact (Footprint.disjoint_iff_forall_mem.mp hd) right.span.start
          (by simpa [Leaf.scope, Leaf.covers, Interval.ofAbsolute] using hleft)
          (by simpa [Leaf.scope, Leaf.covers, Interval.ofAbsolute] using hright')
      · exact ih starts.2 disjoint.2

private theorem sorted_ordered (table : TaggedScope Tag) : Ordered (sorted table) := by
  apply ordered_of_sorted (sorted_pairwise_start table)
  · apply List.Perm.pairwise (sorted_perm table).symm table.disjoint
    intro left right h
    exact h.symm

theorem flattened_perm (view : View Tag) :
    view.flattenedLeaves.Perm view.source.leaves := by
  cases hdata : view.data with
  | none =>
      have hbuild : build view.source = none := by
        rw [← view.valid, hdata]
      have hs : sorted view.source = [] := by
        cases hs : sorted view.source with
        | nil => rfl
        | cons fallback rest => simp [build, hs] at hbuild
      simp only [View.flattenedLeaves, hdata]
      exact hs ▸ sorted_perm view.source
  | some tree =>
      have hbuild : build view.source = some tree := by
        rw [← view.valid, hdata]
      simp only [View.flattenedLeaves, hdata]
      exact leaves_perm view.source hbuild

theorem flattened_ordered (view : View Tag) :
    List.Pairwise (fun left right : Leaf Tag => left.span.stop ≤ right.span.start)
      view.flattenedLeaves := by
  cases hdata : view.data with
  | none => simp [View.flattenedLeaves, hdata]
  | some tree =>
      have hbuild : build view.source = some tree := by
        rw [← view.valid, hdata]
      simp only [View.flattenedLeaves, hdata]
      change Ordered tree.forget.leaves
      rw [build_forget view.source hbuild]
      exact sorted_ordered view.source

private theorem maxStop_eq_fold {tree : ATree Nat (Leaf Tag)}
    (measured : tree.Measured measure combine) :
    maxStop tree = tree.forget.fold measure combine := by
  induction tree with
  | leaf leaf => rfl
  | node cached left right ihLeft ihRight =>
      rcases measured with ⟨hcache, hleft, hright⟩
      simp [maxStop, ATree.forget, BinTree.fold, hcache]

private theorem maxStop_mem {tree : ATree Nat (Leaf Tag)}
    (measured : tree.Measured measure combine) {leaf : Leaf Tag}
    (mem : leaf ∈ tree.leaves) : leaf.span.stop ≤ maxStop tree := by
  induction tree with
  | leaf value => change leaf ∈ [value] at mem; simp at mem; subst value; rfl
  | node cached left right ihLeft ihRight =>
      change leaf ∈ left.forget.leaves ++ right.forget.leaves at mem
      rw [List.mem_append] at mem
      rcases measured with ⟨hcache, hleft, hright⟩
      rcases mem with mem | mem
      · rw [hcache]
        exact le_max_of_le_left ((maxStop_eq_fold hleft) ▸ ihLeft hleft mem)
      · rw [hcache]
        exact le_max_of_le_right ((maxStop_eq_fold hright) ▸ ihRight hright mem)

private theorem maxStop_le_of_forall {tree : ATree Nat (Leaf Tag)}
    (measured : tree.Measured measure combine) {bound : Nat}
    (all : ∀ leaf ∈ tree.leaves, leaf.span.stop ≤ bound) :
    maxStop tree ≤ bound := by
  induction tree with
  | leaf leaf => exact all leaf (by change leaf ∈ [leaf]; simp)
  | node cached left right ihLeft ihRight =>
      rcases measured with ⟨hcache, hleft, hright⟩
      have left_le := ihLeft hleft (fun leaf mem =>
        all leaf (List.mem_append.mpr (Or.inl mem)))
      have right_le := ihRight hright (fun leaf mem =>
        all leaf (List.mem_append.mpr (Or.inr mem)))
      have left_fold : left.forget.fold measure combine ≤ bound :=
        (maxStop_eq_fold hleft).symm ▸ left_le
      have right_fold : right.forget.fold measure combine ≤ bound :=
        (maxStop_eq_fold hright).symm ▸ right_le
      simp [maxStop, hcache, combine, max_le_iff, left_fold, right_fold]

private theorem left_max_le_right_member {left right : ATree Nat (Leaf Tag)}
    (cross : ∀ a ∈ left.leaves, ∀ b ∈ right.leaves,
      a.span.stop ≤ b.span.start)
    (measured : left.Measured measure combine) {leaf : Leaf Tag}
    (mem : leaf ∈ right.leaves) : maxStop left ≤ leaf.span.start := by
  apply maxStop_le_of_forall measured
  intro candidate candidate_mem
  exact cross candidate candidate_mem leaf mem

private theorem lookupATree_some_iff {tree : ATree Nat (Leaf Tag)}
    (ordered : Ordered tree.leaves) (measured : tree.Measured measure combine)
    {address : Nat} {leaf : Leaf Tag} :
    lookupATree address tree = some leaf ↔ leaf ∈ tree.leaves ∧ leaf.covers address := by
  induction tree generalizing address leaf with
  | leaf value =>
      simp only [lookupATree, ATree.leaves, ATree.forget, BinTree.leaves]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hcover : value.covers address
      · simp only [hcover, ite_true]
        constructor
        · intro eq
          cases eq
          exact ⟨rfl, hcover⟩
        · rintro ⟨mem, cover⟩
          subst leaf
          rfl
      · simp only [hcover, ite_false]
        constructor
        · intro eq
          cases eq
        · rintro ⟨mem, cover⟩
          subst leaf
          exact False.elim (hcover cover)
  | node cached left right ihLeft ihRight =>
      rcases measured with ⟨hcache, hleft, hright⟩
      have hparts := List.pairwise_append.mp ordered
      by_cases route : address < maxStop left
      · simp only [lookupATree, route, ↓reduceIte]
        constructor
        · intro found
          have hl := (ihLeft hparts.1 hleft).mp found
          exact ⟨List.mem_append.mpr (Or.inl hl.1), hl.2⟩
        · rintro ⟨mem, cover⟩
          rcases List.mem_append.mp mem with mem | mem
          · exact (ihLeft hparts.1 hleft).mpr ⟨mem, cover⟩
          · have upper := left_max_le_right_member hparts.2.2 hleft mem
            exact False.elim ((Nat.not_lt_of_ge (upper.trans cover.1)) route)
      · simp only [lookupATree, route, ↓reduceIte]
        constructor
        · intro found
          have hr := (ihRight hparts.2.1 hright).mp found
          exact ⟨List.mem_append.mpr (Or.inr hr.1), hr.2⟩
        · rintro ⟨mem, cover⟩
          rcases List.mem_append.mp mem with mem | mem
          · have upper := maxStop_mem hleft mem
            exact False.elim (route (Nat.lt_of_lt_of_le cover.2 upper))
          · exact (ihRight hparts.2.1 hright).mpr ⟨mem, cover⟩

theorem lookup_eq_source (table : TaggedScope Tag) (address : Nat) :
    View.lookup (ofTaggedScope table) address = table.lookup address := by
  cases hbuild : build table with
  | none =>
      have hs : sorted table = [] := by
        cases hs : sorted table with
        | nil =>
            rfl
        | cons fallback rest => simp [build, hs] at hbuild
      have htable : table.leaves = [] := by
        have hperm : [].Perm table.leaves := hs ▸ sorted_perm table
        exact List.Perm.eq_nil hperm.symm
      simp [ofTaggedScope, View.lookup, build, hs, htable, TaggedScope.lookup, scan]
  | some tree =>
      have hmeasured := measured table hbuild
      have hordered : Ordered tree.leaves := by
        change Ordered tree.forget.leaves
        rw [build_forget table hbuild]
        exact sorted_ordered table
      have hperm := leaves_perm table hbuild
      have hraw {leaf : Leaf Tag} :=
        lookupATree_some_iff (address := address) (leaf := leaf) hordered hmeasured
      cases hsource : table.lookup address with
      | none =>
          cases ht : View.lookup (ofTaggedScope table) address with
          | none => rfl
          | some found =>
              have hfound : lookupATree address tree = some found := by
                simpa [View.lookup, ofTaggedScope, hbuild] using ht
              have hf := hraw.mp hfound
              have hsourceMem := hperm.mem_iff.mp hf.1
              have hs := (TaggedScope.lookup_eq_some_iff).mpr ⟨hsourceMem, hf.2⟩
              rw [hsource] at hs
              cases hs
      | some sourceLeaf =>
          have hs := (TaggedScope.lookup_eq_some_iff).mp hsource
          have htreeMem := hperm.mem_iff.mpr hs.1
          have htree := hraw.mpr ⟨htreeMem, hs.2⟩
          simp [ofTaggedScope, View.lookup, hbuild, htree]

theorem scope_eq_source (table : TaggedScope Tag) :
    View.scope (ofTaggedScope table) = table.scope := by
  cases hbuild : build table with
  | none =>
      have hs : sorted table = [] := by
        cases hs : sorted table with
        | nil => rfl
        | cons fallback rest => simp [build, hs] at hbuild
      have htable : table.leaves = [] := by
        have hperm : [].Perm table.leaves := hs ▸ sorted_perm table
        exact List.Perm.eq_nil hperm.symm
      simp [View.scope, View.dataScope, ofTaggedScope, hbuild, htable, scope, union]
  | some tree =>
      have hperm := leaves_perm table hbuild
      ext address
      change address ∈ View.dataScope (build table) ↔ address ∈ table.scope
      rw [hbuild, View.dataScope.eq_def, union_mem_iff,
        scope_mem_iff_exists_cover]
      constructor
      · rintro ⟨footprint, hfootprint, haddress⟩
        rcases List.mem_map.mp hfootprint with ⟨leaf, hleaf, rfl⟩
        exact ⟨leaf, hperm.mem_iff.mp hleaf, by
          simpa [Leaf.scope, Leaf.covers, Interval.ofAbsolute] using haddress⟩
      · rintro ⟨leaf, hleaf, hcover⟩
        refine ⟨leaf.scope, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨leaf, hperm.mem_iff.mpr hleaf, rfl⟩
        · simpa [Leaf.scope, Leaf.covers, Interval.ofAbsolute] using hcover

/-! ## Executable fixtures -/

private def fixture : TaggedScope Nat :=
  { leaves := [⟨20, ⟨8, 2⟩, by decide⟩, ⟨10, ⟨0, 3⟩, by decide⟩,
      ⟨10, ⟨3, 2⟩, by decide⟩]
    disjoint := by
      simp only [List.pairwise_cons]
      constructor
      · intro leaf hleaf
        simp at hleaf
        rcases hleaf with rfl | rfl
        · simpa [Leaf.scope, Interval.ofAbsolute, Span.Absolute.stop] using
            Footprint.disjoint_ofInterval_of_separated (i := ⟨8, 10⟩) (j := ⟨0, 3⟩)
              (Or.inr (by decide))
        · simpa [Leaf.scope, Interval.ofAbsolute, Span.Absolute.stop] using
            Footprint.disjoint_ofInterval_of_separated (i := ⟨8, 10⟩) (j := ⟨3, 5⟩)
              (Or.inr (by decide))
      · constructor
        · intro leaf hleaf
          simp at hleaf
          rcases hleaf with rfl
          simpa [Leaf.scope, Interval.ofAbsolute, Span.Absolute.stop] using
            Footprint.disjoint_ofInterval_of_adjacent (i := ⟨0, 3⟩) (j := ⟨3, 5⟩)
              (Or.inl rfl)
        · simp }

private def emptyFixture : TaggedScope Nat := ⟨[], by simp⟩

example : (ofTaggedScope fixture).flattenedLeaves.Perm fixture.leaves :=
  flattened_perm _

private def leftLeaf : Leaf Nat := ⟨10, ⟨0, 3⟩, by decide⟩
private def rightLeaf : Leaf Nat := ⟨10, ⟨3, 2⟩, by decide⟩
private def laterLeaf : Leaf Nat := ⟨20, ⟨8, 2⟩, by decide⟩

private def directTree : ATree Nat (Leaf Nat) :=
  .node 10 (.node 5 (.leaf leftLeaf) (.leaf rightLeaf)) (.leaf laterLeaf)

private theorem sorted_fixture : sorted fixture = [leftLeaf, rightLeaf, laterLeaf] := by
  let R : Leaf Nat → Leaf Nat → Prop := fun left right =>
    left.span.start < right.span.start ∨ left = right
  apply List.Perm.eq_of_pairwise (le := R)
  · intro a b ha hb hab hba
    rcases hab with hab | rfl
    · rcases hba with hba | hba
      · omega
      · exact hba.symm
    · rfl
  · apply List.Pairwise.imp (R := fun left right : Leaf Nat =>
      left.span.stop ≤ right.span.start)
    · intro left right h
      exact Or.inl (by
        have hpositive : left.span.start < left.span.stop := by
          simpa [Span.Absolute.stop] using left.positive
        omega)
    · exact sorted_ordered fixture
  · simp [R, leftLeaf, rightLeaf, laterLeaf]
  · have p0 : [laterLeaf, leftLeaf, rightLeaf].Perm [leftLeaf, rightLeaf, laterLeaf] :=
      (List.Perm.swap leftLeaf laterLeaf [rightLeaf]).trans
        (List.Perm.cons leftLeaf (List.Perm.swap rightLeaf laterLeaf []))
    exact (sorted_perm fixture).trans (by
      convert p0 using 1
      simp [fixture, leftLeaf, rightLeaf, laterLeaf])

private def builtTree : ATree Nat (Leaf Nat) :=
  (BinTree.balanced (materialize [leftLeaf, rightLeaf, laterLeaf] leftLeaf) 3).annotate
    measure combine

private theorem build_fixture : build fixture = some builtTree := by
  rw [build, sorted_fixture]
  rfl

private def observed (leaf : Leaf Nat) : Nat × Nat × Nat :=
  (leaf.tag, leaf.span.start, leaf.span.length)

#guard ((View.lookup (ofTaggedScope fixture) 2).map observed == some (10, 0, 3))
#guard ((View.lookup (ofTaggedScope fixture) 3).map observed == some (10, 3, 2))
#guard ((View.lookup (ofTaggedScope fixture) 6).map observed == none)
#guard ((View.lookup (ofTaggedScope fixture) 10).map observed == none)

example : View.lookup (ofTaggedScope emptyFixture) 0 = none := by
  simp [View.lookup, ofTaggedScope, build, sorted, emptyFixture]

example : lookupATree 2 directTree = some leftLeaf := by rfl

example : lookupATree 3 directTree = some rightLeaf := by rfl

example : ¬ leftLeaf.covers 3 := by decide

example : lookupATree 6 directTree = none := by rfl

example : lookupATree 10 directTree = none := by rfl

example : build emptyFixture = none := by
  simp [build, sorted, emptyFixture]

end TaggedScope.Tree

end Silmaril.SegmentMap
