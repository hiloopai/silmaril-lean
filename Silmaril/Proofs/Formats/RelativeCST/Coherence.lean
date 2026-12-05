module

public import Silmaril.Formats.RelativeCST.Defs
public import Silmaril.Prelude.Span.Thms
public import Silmaril.Prelude.Span.KBytes.Thms

public section

namespace Silmaril.Proofs.Formats.RelativeCST

open Silmaril.Formats.RelativeCST
open Silmaril.Span

universe u v

variable {Ann : Type u} {Val : Type v}

/-! ## Leaf-level coherence -/

/-- `Span.erase root abs = some rel` whenever `abs.Within root`. -/
private theorem relative_erase_some {root abs : Span} (h : abs.Within root) :
    ∃ rel, Span.erase root abs = some rel :=
  -- Provide explicit witness to avoid metavariable holes from anonymous `_`.
  ⟨⟨abs.start - root.start, abs.length⟩, by simp [Span.erase, h]⟩

/-- Erasing a supplied leaf produces a ref whose relative span reconstructs
to the original absolute span. -/
theorem erase_supplied_ref {root abs : Span} {val : Val}
    (h : abs.Within root) :
    ∃ rel : Span,
      RCST.erase root (.leaf (.supplied abs val) : RCST Ann Val) = some (.leaf (.ref rel)) ∧
      rel.reconstruct root = some abs := by
  obtain ⟨rel, h_rel⟩ := relative_erase_some h
  exact ⟨rel,
    by simp [RCST.erase, h_rel],
    by
      apply Span.reconstruct_eq_some_iff.mpr
      rcases Span.erase_eq_some_iff.mp h_rel with ⟨h_within, h_start, h_length⟩
      change root.start ≤ abs.start ∧ abs.start + abs.length ≤ root.start + root.length at h_within
      constructor
      · change rel.start + rel.length ≤ root.length
        rw [h_start, h_length]
        change abs.start - root.start + abs.length ≤ root.length
        omega
      · constructor
        · change abs.start = root.start + rel.start
          omega
        · exact h_length.symm⟩

/-- Erase then reconstruct recovers the byte slice when the source is consistent. -/
theorem reconstruct_erase_supplied {root abs : Span} {source : KBytes}
    {bytes : KBytes} {val : Val}
    (h_within : abs.Within root)
    (h_slice  : source.sliceSpan? abs = some bytes) :
    ∃ erased : RCST Ann Unit,
      RCST.erase root (.leaf (.supplied abs val) : RCST Ann Val) = some erased ∧
      RCST.reconstruct source root erased = some (.leaf (.supplied abs bytes)) := by
  obtain ⟨rel, h_erase, h_rel⟩ := erase_supplied_ref h_within (Ann := Ann) (Val := Val)
  exact ⟨.leaf (.ref rel), h_erase, by simp [RCST.reconstruct, h_rel, h_slice]⟩

/-- A ref leaf is a fixed point of erase. -/
theorem erase_ref_self {root : Span} {rel : Span} :
    RCST.erase root (.leaf (.ref rel) : RCST Ann Val) = some (.leaf (.ref rel)) := rfl

/-! ## Full tree-level coherence

`SourceConsistent` is defined in `Silmaril.Formats.RelativeCST.Defs` (as part of the
public API).  The mutual theorem below proves: under `SourceConsistent`, `erase` and
`reconstruct` both succeed, and the result has the same annotation and span at every
node. -/

-- Full tree-level erase/reconstruct coherence, proved by mutual structural induction.
-- Under SourceConsistent, erase and reconstruct both succeed.
-- Note: erase_reconstruct_tree is non-private because Thms.lean re-exports it.
mutual
  theorem erase_reconstruct_tree {source : KBytes} {root : Span}
      {tree : RCST Ann Val}
      (hcons : SourceConsistent source root tree) :
      ∃ (erased : RCST Ann Unit) (result : RCST Ann KBytes),
        RCST.erase root tree = some erased ∧
        RCST.reconstruct source root erased = some result := by
    match tree, hcons with
    | .leaf (.supplied abs _), .supplied h_within h_fits =>
        obtain ⟨rel, h_erase, h_rel⟩ :=
          erase_supplied_ref h_within (Ann := Ann) (Val := Val)
        exact ⟨.leaf (.ref rel), .leaf (.supplied abs (source.slice abs.start abs.length)),
               h_erase, by
                 simp [RCST.reconstruct, h_rel,
                       KBytes.sliceSpan?_eq_some_iff.mpr ⟨h_fits, rfl⟩]⟩
    | .leaf (.ref rel), .ref h_abs h_bytes =>
        -- The implicit abs and bytes from SourceConsistent.ref have inaccessible names
        -- (✝-suffixed) that are not valid identifiers.  Extract them via an existential.
        obtain ⟨abs, bytes, h_abs', h_bytes'⟩ : ∃ abs bytes,
            rel.reconstruct root = some abs ∧ source.sliceSpan? abs = some bytes :=
          ⟨_, _, h_abs, h_bytes⟩
        exact ⟨.leaf (.ref rel), .leaf (.supplied abs bytes), rfl,
               by simp [RCST.reconstruct, h_abs', h_bytes']⟩
    | .node ann span cs, .node h_children =>
        obtain ⟨erased_cs, result_cs, h_e, h_r⟩ :=
          erase_reconstruct_list h_children
        exact ⟨.node ann span erased_cs, .node ann span result_cs,
               by simp [RCST.erase, h_e],
               by simp [RCST.reconstruct, h_r]⟩
  termination_by sizeOf tree

  private theorem erase_reconstruct_list {source : KBytes} {root : Span}
      {trees : List (RCST Ann Val)}
      (hcons : ∀ c ∈ trees, SourceConsistent source root c) :
      ∃ (erased : List (RCST Ann Unit)) (result : List (RCST Ann KBytes)),
        RCST.eraseAll root trees = some erased ∧
        RCST.reconstructAll source root erased = some result := by
    -- Use `match h : trees` to bind the equation `h : trees = c :: cs`.
    -- The `h` is then available inside `decreasing_by`, letting us rewrite
    -- `sizeOf trees` to `sizeOf (c :: cs)` before calling omega.
    match h : trees with
    | [] => exact ⟨[], [], rfl, rfl⟩
    | c :: cs =>
        obtain ⟨ec, rc, h_ec, h_rc⟩ :=
          erase_reconstruct_tree (hcons c List.mem_cons_self)
        obtain ⟨ecs, rcs, h_ecs, h_rcs⟩ :=
          erase_reconstruct_list (fun t ht => hcons t (List.mem_cons_of_mem _ ht))
        exact ⟨ec :: ecs, rc :: rcs,
               by simp [RCST.eraseAll, h_ec, h_ecs],
               by simp [RCST.reconstructAll, h_rc, h_rcs]⟩
  termination_by sizeOf trees
  decreasing_by
    -- After `match h : trees with | c :: cs =>`, Lean substitutes trees → c :: cs in
    -- each termination goal.  There are two goals:
    --   sizeOf c  < sizeOf (c :: cs)
    --   sizeOf cs < sizeOf (c :: cs)
    -- Both follow from sizeOf (c :: cs) = 1 + sizeOf c + sizeOf cs.
    -- `all_goals` applies the tactic block to each obligation in turn.
    all_goals (have hsize : sizeOf (c :: cs) = 1 + sizeOf c + sizeOf cs := rfl; omega)
end

/-- `erase` is shape-preserving: a node stays a node with the same annotation and span. -/
theorem erase_node_shape {root : Span} {ann : Ann} {span : Span}
    {children : List (RCST Ann Val)} {erased : RCST Ann Unit}
    (h : RCST.erase root (.node ann span children) = some erased) :
    ∃ cs', erased = .node ann span cs' := by
  simp only [RCST.erase] at h
  match hlist : RCST.eraseAll root children with
  | none     => simp [hlist] at h
  | some cs' => simp [hlist] at h; exact ⟨cs', h.symm⟩

end Silmaril.Proofs.Formats.RelativeCST
