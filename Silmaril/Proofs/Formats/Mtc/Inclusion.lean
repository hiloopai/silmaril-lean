module

public import Silmaril.Formats.Mtc.Defs
public import Silmaril.Proofs.Formats.Mtc.Tree

/-! Inclusion proofs and subtree containment proofs: completeness, soundness up to a hash
collision, exact lengths and composition. -/

public section

set_option autoImplicit false

namespace Silmaril.Proofs.Formats.Mtc

open Silmaril.Formats.Mtc

/-! ## `climb` -/

theorem climb_cons {H : HashFn} {n lo hi : Nat} {node sibling : Digest} {rest : List Digest} :
    climb H n lo hi node (sibling :: rest) =
      if n ≤ 1 then none
      else if hi ≤ splitPoint n then
        (climb H (splitPoint n) lo hi node rest).map (hashNode H · sibling)
      else if splitPoint n ≤ lo then
        (climb H (n - splitPoint n) (lo - splitPoint n) (hi - splitPoint n) node rest).map
          (hashNode H sibling ·)
      else none := rfl

theorem climb_bounds {H : HashFn} {node root : Digest} :
    ∀ {proof : List Digest} {n lo hi : Nat}, climb H n lo hi node proof = some root →
      lo ≤ hi ∧ hi ≤ n ∧ (hi = 0 → n = 0)
  | [], n, lo, hi, accepted => by
    simp only [climb] at accepted
    split at accepted
    · omega
    · cases accepted
  | sibling :: rest, n, lo, hi, accepted => by
    rw [climb_cons] at accepted
    have pos := splitPoint_pos n
    split at accepted
    · cases accepted
    have spec := splitPoint_spec (n := n) (by omega)
    split at accepted
    · obtain ⟨r, inner, -⟩ := Option.map_eq_some_iff.mp accepted
      have := climb_bounds inner
      omega
    split at accepted
    · obtain ⟨r, inner, -⟩ := Option.map_eq_some_iff.mp accepted
      have := climb_bounds inner
      omega
    · cases accepted

/-- Accepted proofs for one node of one tree all have the same length. -/
theorem climb_length {H : HashFn} :
    ∀ {proof proof' : List Digest} {n lo hi : Nat} {node node' root root' : Digest},
      climb H n lo hi node proof = some root → climb H n lo hi node' proof' = some root' →
        proof.length = proof'.length
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, n, lo, hi, _, _, _, _, accepted, accepted' => by
    simp only [climb] at accepted
    split at accepted
    · rw [climb_cons] at accepted'
      have := splitPoint_spec (n := n)
      have := splitPoint_pos n
      split at accepted' <;> try cases accepted'
      split at accepted' <;> try omega
      split at accepted' <;> first | omega | cases accepted'
    · cases accepted
  | _ :: _, [], n, lo, hi, _, _, _, _, accepted, accepted' => by
    simp only [climb] at accepted'
    split at accepted'
    · rw [climb_cons] at accepted
      have := splitPoint_spec (n := n)
      have := splitPoint_pos n
      split at accepted <;> try cases accepted
      split at accepted <;> try omega
      split at accepted <;> first | omega | cases accepted
    · cases accepted'
  | _ :: rest, _ :: rest', n, lo, hi, _, _, _, _, accepted, accepted' => by
    rw [climb_cons] at accepted accepted'
    split at accepted
    · cases accepted
    split at accepted
    · rw [ite_eq_right (by assumption), ite_eq_left (by assumption)] at accepted'
      obtain ⟨_, inner, -⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨_, inner', -⟩ := Option.map_eq_some_iff.mp accepted'
      simp [climb_length inner inner']
    split at accepted
    · rw [ite_eq_right (by assumption), ite_eq_right (by assumption), ite_eq_left (by assumption)] at accepted'
      obtain ⟨_, inner, -⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨_, inner', -⟩ := Option.map_eq_some_iff.mp accepted'
      simp [climb_length inner inner']
    · cases accepted

/-- If the siblings lead from `node` to the root hash of `entries`, then `node` is the hash of
`entries[lo:hi]`, or `H` has a collision. -/
theorem climb_sound {H : HashFn} {node : Digest} :
    ∀ {proof : List Digest} {entries : List Bytes} {n lo hi : Nat}, entries.length = n →
      climb H n lo hi node proof = some (mth H entries) →
        node = mth H (seg entries lo hi) ∨ HashCollision H
  | [], entries, n, lo, hi, length, accepted => by
    simp only [climb] at accepted
    split at accepted
    · rename_i root
      obtain ⟨rfl, rfl⟩ := root
      cases accepted
      exact .inl (by rw [← length, seg_root])
    · cases accepted
  | sibling :: rest, entries, n, lo, hi, length, accepted => by
    subst length
    rw [climb_cons] at accepted
    split at accepted
    · cases accepted
    have two : 2 ≤ entries.length := by omega
    have spec := splitPoint_spec two
    rw [mth_split H two] at accepted
    split at accepted
    · rename_i left
      obtain ⟨r, inner, same⟩ := Option.map_eq_some_iff.mp accepted
      rcases hashNode_eq_or_collision same with ⟨rfl, -⟩ | collision
      · rcases climb_sound (by simp; omega) inner with found | collision
        · exact .inl (found.trans (by rw [seg_left left]))
        · exact .inr collision
      · exact .inr collision
    split at accepted
    · rename_i right
      obtain ⟨r, inner, same⟩ := Option.map_eq_some_iff.mp accepted
      rcases hashNode_eq_or_collision same with ⟨-, rfl⟩ | collision
      · rcases climb_sound (by simp) inner with found | collision
        · exact .inl (found.trans (by rw [seg_right right]))
        · exact .inr collision
      · exact .inr collision
    · cases accepted

theorem nodePathFuel_cons {H : HashFn} {fuel : Nat} {entries : List Bytes} {lo hi : Nat} :
    nodePathFuel H (fuel + 1) entries lo hi =
      if entries.length ≤ 1 ∨ (lo = 0 ∧ hi = entries.length) then []
      else if hi ≤ splitPoint entries.length then
        mth H (entries.drop (splitPoint entries.length)) ::
          nodePathFuel H fuel (entries.take (splitPoint entries.length)) lo hi
      else mth H (entries.take (splitPoint entries.length)) ::
          nodePathFuel H fuel (entries.drop (splitPoint entries.length))
            (lo - splitPoint entries.length) (hi - splitPoint entries.length) := rfl

theorem IsNode.bounds {n lo hi : Nat} (node : IsNode n lo hi) :
    lo ≤ hi ∧ hi ≤ n ∧ (hi = 0 → n = 0) := by
  induction node with
  | root => omega
  | @left n lo hi two le _ ih => have := splitPoint_spec two; have := splitPoint_pos n; omega
  | @right n lo hi two ge _ ih => have := splitPoint_spec two; omega

/-- The honest siblings lead from the hash of a node to the root. -/
theorem climb_nodePath {H : HashFn} {n lo hi : Nat} (node : IsNode n lo hi) :
    ∀ {fuel : Nat} {entries : List Bytes}, entries.length = n → n ≤ fuel →
      climb H n lo hi (mth H (seg entries lo hi)) (nodePathFuel H fuel entries lo hi) =
        some (mth H entries) := by
  induction node with
  | root n =>
    intro fuel entries length _
    cases fuel with
    | zero => subst length; simp [climb, nodePathFuel, seg_root]
    | succ fuel =>
      subst length
      rw [nodePathFuel_cons, ite_eq_left (.inr ⟨rfl, rfl⟩)]
      simp [climb, seg_root]
  | @left n lo hi two le _ ih =>
    intro fuel entries length enough
    have spec := splitPoint_spec two
    cases fuel with
    | zero => omega
    | succ fuel =>
      subst length
      rw [nodePathFuel_cons, ite_eq_right (by omega), ite_eq_left le, climb_cons, ite_eq_right (by omega),
        ite_eq_left le, ← seg_left (entries := entries) le,
        ih (fuel := fuel) (by simp; omega) (by omega), mth_split H two]
      rfl
  | @right n lo hi two ge _ ih =>
    intro fuel entries length enough
    have spec := splitPoint_spec two
    cases fuel with
    | zero => omega
    | succ fuel =>
      subst length
      have bounds := IsNode.bounds ‹IsNode _ _ _›
      have notLeft : ¬ hi ≤ splitPoint entries.length := by omega
      have length : (entries.drop (splitPoint entries.length)).length =
          entries.length - splitPoint entries.length := by simp
      rw [nodePathFuel_cons, ite_eq_right (by omega), ite_eq_right notLeft, climb_cons, ite_eq_right (by omega),
        ite_eq_right notLeft, ite_eq_left ge, ← seg_right (entries := entries) ge,
        ih (fuel := fuel) length (by omega), mth_split H two]
      rfl

/-- Climbing to a node `[a, b)` and then from it to the root is one climb. -/
theorem climb_compose {H : HashFn} {node mid : Digest} {lo hi : Nat} {inner : List Digest} :
    ∀ {outer : List Digest} {n a b : Nat} {root : Digest},
      climb H (b - a) lo hi node inner = some mid → climb H n a b mid outer = some root →
        climb H n (a + lo) (a + hi) node (outer ++ inner) = some root
  | [], n, a, b, root, below, above => by
    simp only [climb] at above
    split at above
    · rename_i at_root
      obtain ⟨rfl, rfl⟩ := at_root
      cases above
      simpa using below
    · cases above
  | sibling :: rest, n, a, b, root, below, above => by
    have innerBounds := climb_bounds below
    have outerBounds := climb_bounds above
    rw [List.cons_append, climb_cons]
    rw [climb_cons] at above
    split at above
    · cases above
    rename_i big
    rw [ite_eq_right big]
    have pos := splitPoint_pos n
    split at above
    · rename_i left
      rw [ite_eq_left (by omega)]
      obtain ⟨r, inner', same⟩ := Option.map_eq_some_iff.mp above
      rw [climb_compose below inner']
      simp [same]
    split at above
    · rename_i notLeft right
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      obtain ⟨r, inner', same⟩ := Option.map_eq_some_iff.mp above
      have shift := climb_compose (outer := rest) (a := a - splitPoint n) (b := b - splitPoint n)
        (by rw [show b - splitPoint n - (a - splitPoint n) = b - a by omega]; exact below) inner'
      rw [show a - splitPoint n + lo = a + lo - splitPoint n by omega,
        show a - splitPoint n + hi = a + hi - splitPoint n by omega] at shift
      rw [shift]
      simp [same]
    · cases above

/-! ## Inclusion proofs -/

theorem verifyInclusion_eq {H : HashFn} {sub : Subtree} {index : Nat} {entry : Bytes}
    {proof : List Digest} {root : Digest} (accepted : verifyInclusion H sub index entry proof = some root) :
    sub.Valid ∧ sub.Contains index ∧
      climb H sub.size (index - sub.start) (index - sub.start + 1) (hashLeaf H entry)
        proof.reverse = some root := by
  unfold verifyInclusion at accepted
  split at accepted
  · exact ⟨‹_ ∧ _›.1, ‹_ ∧ _›.2, accepted⟩
  · cases accepted

theorem verifyInclusion_complete (H : HashFn) {entries : List Bytes} {sub : Subtree}
    {index : Nat} {entry : Bytes} (valid : sub.Valid) (contains : sub.Contains index)
    (fits : sub.stop ≤ entries.length) (found : entries[index]? = some entry) :
    verifyInclusion H sub index entry (inclusionProof H entries sub index) =
      some (subtreeHash H entries sub) := by
  obtain ⟨first, last⟩ := contains
  have length := window_length (sub := sub) fits
  have node : IsNode sub.size (index - sub.start) (index - sub.start + 1) :=
    isNode_of_aligned _ _ _ 0 (by omega) (by simp [Subtree.size]; omega) (by simp)
      (Nat.one_dvd _) (.inl (by simp))
  have leaf : seg (window entries sub) (index - sub.start) (index - sub.start + 1) = [entry] := by
    apply seg_single
    rw [window, List.getElem?_take, ite_eq_left (by simp [Subtree.size]; omega), List.getElem?_drop,
      show sub.start + (index - sub.start) = index by omega, found]
  unfold verifyInclusion inclusionProof nodePath
  rw [ite_eq_left ⟨valid, first, last⟩, List.reverse_reverse, ← mth_singleton, ← leaf]
  exact climb_nodePath node length (Nat.le_of_eq length.symm)

/-- Soundness: a proof that evaluates to the subtree hash of `entries` proves the entry at
`index`, unless `H` has a collision. -/
theorem verifyInclusion_sound {H : HashFn} {entries : List Bytes} {sub : Subtree} {index : Nat}
    {entry : Bytes} {proof : List Digest}
    (accepted : verifyInclusion H sub index entry proof = some (subtreeHash H entries sub))
    (fits : sub.stop ≤ entries.length) : entries[index]? = some entry ∨ HashCollision H := by
  obtain ⟨_, ⟨first, last⟩, climbed⟩ := verifyInclusion_eq accepted
  have lt : index < entries.length := by omega
  rcases climb_sound (window_length fits) climbed with found | collision
  · have leaf : seg (window entries sub) (index - sub.start) (index - sub.start + 1) =
        [entries[index]] := by
      apply seg_single
      rw [window, List.getElem?_take, ite_eq_left (by simp [Subtree.size]; omega), List.getElem?_drop,
        show sub.start + (index - sub.start) = index by omega, List.getElem?_eq_getElem lt]
    rw [leaf, mth_singleton] at found
    rcases hashLeaf_eq_or_collision found with same | collision
    · exact .inl (by rw [same, List.getElem?_eq_getElem lt])
    · exact .inr collision
  · exact .inr collision

/-- Every accepted proof for one entry position has the same length. -/
theorem verifyInclusion_length {H : HashFn} {sub : Subtree} {index : Nat} {entry entry' : Bytes}
    {proof proof' : List Digest} {root root' : Digest}
    (accepted : verifyInclusion H sub index entry proof = some root)
    (accepted' : verifyInclusion H sub index entry' proof' = some root') :
    proof.length = proof'.length := by
  have := climb_length (verifyInclusion_eq accepted).2.2 (verifyInclusion_eq accepted').2.2
  simpa using this

/-- A proof of the wrong length is rejected. -/
theorem verifyInclusion_eq_none_of_length_ne {H : HashFn} {sub : Subtree} {index : Nat}
    {entry entry' : Bytes} {proof proof' : List Digest} {root : Digest}
    (accepted : verifyInclusion H sub index entry proof = some root)
    (length : proof'.length ≠ proof.length) : verifyInclusion H sub index entry' proof' = none := by
  cases other : verifyInclusion H sub index entry' proof' with
  | none => rfl
  | some _ => exact absurd (verifyInclusion_length other accepted) length

/-- Trailing hashes after an accepted proof are rejected. -/
theorem verifyInclusion_append_eq_none {H : HashFn} {sub : Subtree} {index : Nat} {entry : Bytes}
    {proof extra : List Digest} {root : Digest}
    (accepted : verifyInclusion H sub index entry proof = some root) (nonempty : extra ≠ []) :
    verifyInclusion H sub index entry (proof ++ extra) = none :=
  verifyInclusion_eq_none_of_length_ne accepted (by
    have := List.length_pos_iff.mpr nonempty
    simp; omega)

/-! ## Subtree containment -/

theorem verifySubtree_eq {H : HashFn} {inner outer : Subtree} {innerRoot root : Digest}
    {proof : List Digest} (accepted : verifySubtree H inner outer innerRoot proof = some root) :
    inner.Valid ∧ outer.Valid ∧ inner.Within outer ∧
      climb H outer.size (inner.start - outer.start) (inner.stop - outer.start) innerRoot
        proof.reverse = some root := by
  unfold verifySubtree at accepted
  split at accepted
  · rename_i guard; exact ⟨guard.1, guard.2.1, guard.2.2, accepted⟩
  · cases accepted

theorem isNode_of_subtree {inner outer : Subtree} (validIn : inner.Valid) (validOut : outer.Valid)
    (within : inner.Within outer) (shape : inner.IsFull ∨ inner.stop = outer.stop) :
    IsNode outer.size (inner.start - outer.start) (inner.stop - outer.start) := by
  obtain ⟨lt, aligned⟩ := validIn
  obtain ⟨-, alignedOut⟩ := validOut
  obtain ⟨first, last⟩ := within
  obtain ⟨e, eq, size⟩ := ceilPow2_spec inner.size
  obtain ⟨e', eq', size'⟩ := ceilPow2_spec outer.size
  have le : ceilPow2 inner.size ≤ ceilPow2 outer.size :=
    ceilPow2_mono (by simp only [Subtree.size]; omega)
  rw [eq, eq'] at le
  have dvdOuter : 2 ^ e ∣ outer.start :=
    Nat.dvd_trans (pow_dvd_pow_of_le le) (eq' ▸ Nat.dvd_of_mod_eq_zero alignedOut)
  have dvdInner : 2 ^ e ∣ inner.start := eq ▸ Nat.dvd_of_mod_eq_zero aligned
  simp only [Subtree.size] at *
  apply isNode_of_aligned _ _ _ e (by omega) (by omega) (by omega)
    (Nat.dvd_sub dvdInner dvdOuter)
  rcases shape with ⟨-, full⟩ | same
  · simp only [Subtree.size] at full; omega
  · omega

theorem verifySubtree_complete (H : HashFn) {entries : List Bytes} {inner outer : Subtree}
    (validIn : inner.Valid) (validOut : outer.Valid) (within : inner.Within outer)
    (shape : inner.IsFull ∨ inner.stop = outer.stop) (fits : outer.stop ≤ entries.length) :
    verifySubtree H inner outer (subtreeHash H entries inner) (subtreeProof H entries inner outer) =
      some (subtreeHash H entries outer) := by
  unfold verifySubtree subtreeProof nodePath subtreeHash
  rw [ite_eq_left ⟨validIn, validOut, within⟩, List.reverse_reverse,
    ← seg_window (entries := entries) within (Nat.le_of_lt validIn.1)]
  exact climb_nodePath (isNode_of_subtree validIn validOut within shape) (window_length fits)
    (Nat.le_of_eq (window_length fits).symm)

/-- Soundness: a containment proof that climbs to the hash of `outer` proves the hash of
`inner`, unless `H` has a collision. -/
theorem verifySubtree_sound {H : HashFn} {entries : List Bytes} {inner outer : Subtree}
    {innerRoot : Digest} {proof : List Digest}
    (accepted : verifySubtree H inner outer innerRoot proof = some (subtreeHash H entries outer))
    (fits : outer.stop ≤ entries.length) :
    innerRoot = subtreeHash H entries inner ∨ HashCollision H := by
  obtain ⟨validIn, -, within, climbed⟩ := verifySubtree_eq accepted
  rcases climb_sound (window_length fits) climbed with found | collision
  · exact .inl (found.trans (by rw [seg_window within (Nat.le_of_lt validIn.1)]; rfl))
  · exact .inr collision

/-- Composition: a leaf proof into `inner`, followed by a proof that `inner` is a node of
`outer`, is a leaf proof into `outer`. -/
theorem verifyInclusion_compose {H : HashFn} {inner outer : Subtree} {index : Nat}
    {entry : Bytes} {leafProof coalesceProof : List Digest} {innerRoot outerRoot : Digest}
    (leaf : verifyInclusion H inner index entry leafProof = some innerRoot)
    (coalesce : verifySubtree H inner outer innerRoot coalesceProof = some outerRoot) :
    verifyInclusion H outer index entry (composeInclusion leafProof coalesceProof) =
      some outerRoot := by
  obtain ⟨-, ⟨first, last⟩, below⟩ := verifyInclusion_eq leaf
  obtain ⟨-, validOut, ⟨within, within'⟩, above⟩ := verifySubtree_eq coalesce
  unfold verifyInclusion composeInclusion
  rw [ite_eq_left ⟨validOut, by omega, by omega⟩, List.reverse_append]
  have := climb_compose (a := inner.start - outer.start) (b := inner.stop - outer.start)
    (by rw [show inner.stop - outer.start - (inner.start - outer.start) = inner.size by
          simp only [Subtree.size]; omega]
        exact below) above
  rwa [show inner.start - outer.start + (index - inner.start) = index - outer.start by omega,
    show inner.start - outer.start + (index - inner.start + 1) = index - outer.start + 1 by
      omega] at this

/-- Containment composes: `inner` in `middle` and `middle` in `outer` give `inner` in `outer`. -/
theorem verifySubtree_trans {H : HashFn} {inner middle outer : Subtree}
    {proof proof' : List Digest} {innerRoot middleRoot outerRoot : Digest}
    (below : verifySubtree H inner middle innerRoot proof = some middleRoot)
    (above : verifySubtree H middle outer middleRoot proof' = some outerRoot) :
    verifySubtree H inner outer innerRoot (proof ++ proof') = some outerRoot := by
  obtain ⟨validIn, -, ⟨first, last⟩, below⟩ := verifySubtree_eq below
  obtain ⟨-, validOut, ⟨first', last'⟩, above⟩ := verifySubtree_eq above
  have lt := validIn.1
  unfold verifySubtree
  rw [ite_eq_left ⟨validIn, validOut, by omega, by omega⟩, List.reverse_append]
  have := climb_compose (a := middle.start - outer.start) (b := middle.stop - outer.start)
    (by rw [show middle.stop - outer.start - (middle.start - outer.start) = middle.size by
          simp only [Subtree.size]; omega]
        exact below) above
  rwa [show middle.start - outer.start + (inner.start - middle.start) =
      inner.start - outer.start by omega,
    show middle.start - outer.start + (inner.stop - middle.start) =
      inner.stop - outer.start by omega] at this

end Silmaril.Proofs.Formats.Mtc
