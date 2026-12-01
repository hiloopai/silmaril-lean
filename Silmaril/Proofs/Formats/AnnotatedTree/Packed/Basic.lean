module

public import Silmaril.Formats.AnnotatedTree.Packed.Defs
import Silmaril.Proofs.Formats.AnnotatedTree.Core

public section

namespace Silmaril.Proofs.Formats.AnnotatedTree.Packed

open Silmaril.Formats.AnnotatedTree

universe u v w

variable {Ann : Type u} {Tok : Type v} {Ann' : Type w}

/-! ## Encoding length and the span field -/

theorem flatten_length_eq_size (tree : NaryTree Ann Tok) :
    tree.flatten.length = tree.size := by
  induction tree using NaryTree.flatten.induct
    (motive_2 := fun ts => (NaryTree.flattenForest ts).length = NaryTree.sizeForest ts) with
  | case1 value => rfl
  | case2 annotation children ih =>
      simp [NaryTree.flatten, NaryTree.size, ih, Nat.add_comm]
  | case3 => rfl
  | case4 tree rest ihTree ihRest =>
      simp [NaryTree.flattenForest, NaryTree.sizeForest, ihTree, ihRest]

theorem flattenForest_length_eq_sizeForest (trees : List (NaryTree Ann Tok)) :
    (NaryTree.flattenForest trees).length = NaryTree.sizeForest trees := by
  induction trees with
  | nil => rfl
  | cons tree rest ih =>
      simp [NaryTree.flattenForest, NaryTree.sizeForest, flatten_length_eq_size, ih]

/-! ## Unfolding the decoder -/

@[simp] theorem decodeForest_nil :
    decodeForest ([] : List (Cell Ann Tok)) = some [] := by
  rw [decodeForest]

theorem decodeForest_token_cons (value : Tok) (rest : List (Cell Ann Tok)) :
    decodeForest (.token value :: rest) =
      (decodeForest rest).map (NaryTree.token value :: ·) := by
  rw [decodeForest]

theorem decodeForest_node_cons (annotation : Ann) (span : Nat) (rest : List (Cell Ann Tok)) :
    decodeForest (.node annotation span :: rest) =
      (if 0 < span ∧ span ≤ rest.length + 1 then
        (match decodeForest (rest.take (span - 1)), decodeForest (rest.drop (span - 1)) with
          | some children, some siblings => some (NaryTree.node annotation children :: siblings)
          | _, _ => none)
      else none) := by
  rw [decodeForest]
  rfl

/-! ## Decoding is a left inverse of encoding -/

/-- Decoding a tree's encoding followed by any suffix splits off the tree and
leaves the suffix to be decoded. -/
theorem decodeForest_flatten_append (tree : NaryTree Ann Tok)
    (rest : List (Cell Ann Tok)) :
    decodeForest (tree.flatten ++ rest) = (decodeForest rest).map (tree :: ·) := by
  induction tree using NaryTree.flatten.induct
    (motive_2 := fun ts => ∀ rest : List (Cell Ann Tok),
      decodeForest (NaryTree.flattenForest ts ++ rest) =
        (decodeForest rest).map (ts ++ ·)) generalizing rest with
  | case1 value =>
      simp [NaryTree.flatten, decodeForest_token_cons]
  | case2 annotation children ih =>
      rw [NaryTree.flatten, List.cons_append, decodeForest_node_cons]
      have hguard : 0 < 1 + (NaryTree.flattenForest children).length ∧
          1 + (NaryTree.flattenForest children).length ≤
            (NaryTree.flattenForest children ++ rest).length + 1 := by
        rw [List.length_append]; omega
      simp only [hguard, Nat.add_sub_cancel_left]
      rw [List.take_left, List.drop_left]
      have hchildren : decodeForest (NaryTree.flattenForest children) = some children := by
        have := ih []
        simpa using this
      rw [hchildren]
      cases hrest : decodeForest rest with
      | none => simp
      | some siblings => simp
  | case3 =>
      rename_i rest
      simp only [NaryTree.flattenForest, List.nil_append]
      cases decodeForest rest <;> rfl
  | case4 tree rest' ihTree ihRest =>
      rename_i rest
      rw [NaryTree.flattenForest, List.append_assoc, ihTree, ihRest]
      cases decodeForest rest <;> simp

theorem decodeForest_flatten (tree : NaryTree Ann Tok) :
    decodeForest tree.flatten = some [tree] := by
  have := decodeForest_flatten_append tree []
  simpa using this

/-- **Round-trip**: every tree decodes from its packed encoding. -/
theorem decode_flatten (tree : NaryTree Ann Tok) : decode tree.flatten = some tree := by
  rw [decode, decodeForest_flatten]

theorem flatten_injective :
    Function.Injective (NaryTree.flatten : NaryTree Ann Tok → List (Cell Ann Tok)) := by
  intro a b h
  have : decode a.flatten = decode b.flatten := by rw [h]
  rw [decode_flatten, decode_flatten] at this
  exact Option.some.inj this

/-- Decoding is also a right inverse where it succeeds: a sequence that decodes
to a forest is exactly that forest's encoding. The span guard is what rules out
the non-canonical sequences that would otherwise collapse here. -/
theorem flattenForest_decodeForest : ∀ (cells : List (Cell Ann Tok))
    (forest : List (NaryTree Ann Tok)),
    decodeForest cells = some forest → NaryTree.flattenForest forest = cells := by
  intro cells
  induction cells using decodeForest.induct with
  | case1 =>
      intro forest h
      rw [decodeForest_nil] at h
      rw [← Option.some.inj h, NaryTree.flattenForest]
  | case2 value rest ih =>
      intro forest h
      rw [decodeForest_token_cons] at h
      cases hr : decodeForest rest with
      | none => rw [hr] at h; simp at h
      | some forest' =>
          rw [hr, Option.map_some] at h
          rw [← Option.some.inj h, NaryTree.flattenForest, NaryTree.flatten, ih forest' hr]
          rfl
  | case3 annotation span rest hguard children siblings hs hc ihTake ihDrop =>
      intro forest h
      rw [decodeForest_node_cons] at h
      simp only [hguard, hc, hs] at h
      rw [← Option.some.inj h, NaryTree.flattenForest, NaryTree.flatten,
        ihTake children hc, ihDrop siblings hs]
      have htake : (rest.take (span - 1)).length = span - 1 := by
        rw [List.length_take]; omega
      have hspan : 1 + (span - 1) = span := by omega
      rw [htake, hspan, List.cons_append, List.take_append_drop]
  | case4 annotation span rest hguard _hfail _ihTake _ihDrop =>
      intro forest h
      rw [decodeForest_node_cons] at h
      simp only [hguard] at h
      simp at h
  | case5 annotation span rest hguard =>
      intro forest h
      rw [decodeForest_node_cons] at h
      simp only [hguard] at h
      simp at h

/-- **The well-formed sequences are exactly the `flatten` images.** Decoding a
sequence to a single tree succeeds iff the sequence is that tree's encoding, so
`flatten` is a bijection onto the decodable single-root sequences. -/
theorem decode_eq_some_iff {cells : List (Cell Ann Tok)} {tree : NaryTree Ann Tok} :
    decode cells = some tree ↔ tree.flatten = cells := by
  constructor
  · intro h
    rw [decode] at h
    cases hf : decodeForest cells with
    | none => rw [hf] at h; simp at h
    | some forest =>
        rw [hf] at h
        obtain ⟨tree', rfl⟩ : ∃ t, forest = [t] := by
          cases forest with
          | nil => simp at h
          | cons a tl => cases tl with
            | nil => exact ⟨a, rfl⟩
            | cons b tl => simp at h
        obtain rfl := Option.some.inj h
        have := flattenForest_decodeForest cells [tree'] hf
        rwa [NaryTree.flattenForest, NaryTree.flattenForest, List.append_nil] at this
  · intro h; rw [← h]; exact decode_flatten tree

/-! ## The span field supports O(1) subtree skipping -/

theorem flatten_take_size (tree : NaryTree Ann Tok) (rest : List (Cell Ann Tok)) :
    (tree.flatten ++ rest).take tree.size = tree.flatten := by
  rw [← flatten_length_eq_size, List.take_left]

theorem flatten_drop_size (tree : NaryTree Ann Tok) (rest : List (Cell Ann Tok)) :
    (tree.flatten ++ rest).drop tree.size = rest := by
  rw [← flatten_length_eq_size, List.drop_left]

/-! ## Token and annotation projections of the packed sequence -/

private theorem flatten_filterMap_token_append (tree : NaryTree Ann Tok)
    (suffix : List Tok) :
    tree.flatten.filterMap Cell.token? ++ suffix = tree.tokensAppend suffix := by
  induction tree using NaryTree.flatten.induct
    (motive_2 := fun ts => ∀ suffix : List Tok,
      (NaryTree.flattenForest ts).filterMap Cell.token? ++ suffix =
        NaryTree.tokensForestAppend ts suffix) generalizing suffix with
  | case1 value => simp [NaryTree.flatten, NaryTree.tokensAppend, Cell.token?]
  | case2 annotation children ih =>
      simp only [NaryTree.tokensAppend]
      exact ih suffix
  | case3 => rename_i suffix; simp [NaryTree.flattenForest, NaryTree.tokensForestAppend]
  | case4 tree rest' ihTree ihRest =>
      rename_i suffix
      rw [NaryTree.flattenForest, NaryTree.tokensForestAppend, List.filterMap_append,
        List.append_assoc, ihRest suffix, ihTree]

/-- The token projection of the packed sequence is the tree's tokens, in order:
`Packed`'s flat form agrees with `NaryTree.tokens`. -/
theorem flatten_filterMap_token? (tree : NaryTree Ann Tok) :
    tree.flatten.filterMap Cell.token? = tree.tokens := by
  have := flatten_filterMap_token_append tree []
  rwa [List.append_nil] at this

/-- The annotation projection of the packed sequence is the tree's node
annotations in pre-order: the CST's span projection survives serialization. -/
theorem flatten_filterMap_annotation? (tree : NaryTree Ann Tok) :
    tree.flatten.filterMap Cell.annotation? = tree.annotations := by
  induction tree using NaryTree.flatten.induct
    (motive_2 := fun ts => (NaryTree.flattenForest ts).filterMap Cell.annotation? =
      NaryTree.annotationsForest ts) with
  | case1 value => simp [NaryTree.flatten, NaryTree.annotations, Cell.annotation?]
  | case2 annotation children ih =>
      simp [NaryTree.flatten, NaryTree.annotations, Cell.annotation?, ih]
  | case3 => simp [NaryTree.flattenForest, NaryTree.annotationsForest]
  | case4 tree rest' ihTree ihRest =>
      rw [NaryTree.flattenForest, NaryTree.annotationsForest, List.filterMap_append,
        ihTree, ihRest]

/-! ## Tagged/untagged (CST/AST) adapter coherence -/

/-- Relabelling the annotation channel commutes with encoding: erasing or
re-tagging before or after `flatten` agree. -/
theorem flatten_mapAnn (f : Ann → Ann') (tree : NaryTree Ann Tok) :
    (tree.mapAnn f).flatten = tree.flatten.map (Cell.mapAnn f) := by
  induction tree using NaryTree.flatten.induct
    (motive_2 := fun ts => NaryTree.flattenForest (ts.map (NaryTree.mapAnn f)) =
      (NaryTree.flattenForest ts).map (Cell.mapAnn f)) with
  | case1 value => simp [NaryTree.mapAnn, NaryTree.flatten, Cell.mapAnn]
  | case2 annotation children ih =>
      simp only [NaryTree.mapAnn, NaryTree.flatten, Cell.mapAnn, List.map_cons, ih,
        List.length_map]
  | case3 => simp [NaryTree.flattenForest]
  | case4 tree rest' ihTree ihRest =>
      rw [List.map_cons, NaryTree.flattenForest, NaryTree.flattenForest, List.map_append,
        ihTree, ihRest]

/-- Decoding is coherent with re-tagging: a re-tagged encoding decodes to the
re-tagged tree. In particular erasing annotations (`eraseAnn`) commutes with the
round trip, relating a CST and its AST. -/
theorem decode_map_mapCellAnn (f : Ann → Ann') (tree : NaryTree Ann Tok) :
    decode (tree.flatten.map (Cell.mapAnn f)) = some (tree.mapAnn f) := by
  rw [← flatten_mapAnn, decode_flatten]

/-! ## Binary trees round-trip through the packed form -/

/-- A binary tree is recovered from its packed encoding: `flatten ∘ toNary`
followed by `decode` and `toBinary?` is the identity, relating the binary, n-ary
and flat views. -/
theorem decodeBinary_flatten (tree : BinaryTree Ann Tok) :
    decodeBinary tree.flatten = some tree := by
  rw [decodeBinary, BinaryTree.flatten, decode_flatten]
  exact Silmaril.Proofs.Formats.AnnotatedTree.toBinary?_toNary tree

end Silmaril.Proofs.Formats.AnnotatedTree.Packed
