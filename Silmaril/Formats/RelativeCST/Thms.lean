module

public import Silmaril.Formats.RelativeCST.Defs
public import Silmaril.Prelude.Span.Thms
import Silmaril.Proofs.Formats.RelativeCST.Coherence

public section

namespace Silmaril.Formats.RelativeCST

open Silmaril.Proofs.Formats.RelativeCST

universe u v

variable {Ann : Type u} {Val : Type v}

/-! ## Leaf-level coherence -/

/-- Erasing a supplied leaf produces a ref whose relative span reconstructs
to the original absolute span. -/
theorem erase_supplied_ref {root abs : Span.Absolute} {val : Val}
    (h : abs.Within root) :
    ∃ rel : Span.Relative,
      RCST.erase root (.leaf (.supplied abs val) : RCST Ann Val) = some (.leaf (.ref rel)) ∧
      rel.reconstruct root = some abs :=
  Silmaril.Proofs.Formats.RelativeCST.erase_supplied_ref h

/-- Erase then reconstruct recovers the byte slice when the source is consistent. -/
theorem reconstruct_erase_supplied {root abs : Span.Absolute} {source : KBytes}
    {bytes : KBytes} {val : Val}
    (h_within : abs.Within root)
    (h_slice  : source.sliceSpan? abs = some bytes) :
    ∃ erased : RCST Ann Unit,
      RCST.erase root (.leaf (.supplied abs val) : RCST Ann Val) = some erased ∧
      RCST.reconstruct source root erased = some (.leaf (.supplied abs bytes)) :=
  Silmaril.Proofs.Formats.RelativeCST.reconstruct_erase_supplied h_within h_slice

/-- A ref leaf is a fixed point of erase. -/
@[simp] theorem erase_ref {root : Span.Absolute} {rel : Span.Relative} :
    RCST.erase root (.leaf (.ref rel) : RCST Ann Val) = some (.leaf (.ref rel)) :=
  Silmaril.Proofs.Formats.RelativeCST.erase_ref_self

/-- A node's shape (annotation and span) is preserved by erase. -/
theorem erase_node_shape {root : Span.Absolute} {ann : Ann} {span : Span.Absolute}
    {children : List (RCST Ann Val)} {erased : RCST Ann Unit}
    (h : RCST.erase root (.node ann span children) = some erased) :
    ∃ cs', erased = .node ann span cs' :=
  Silmaril.Proofs.Formats.RelativeCST.erase_node_shape h

/-! ## Full tree-level coherence -/

/-- **Full tree-level coherence**: under `SourceConsistent`, erasing and then
reconstructing a tree both succeed. The mutual inductive proof proceeds through
all children simultaneously. -/
theorem erase_reconstruct_tree {source : KBytes} {root : Span.Absolute}
    {tree : RCST Ann Val}
    (hcons : SourceConsistent source root tree) :
    ∃ (erased : RCST Ann Unit) (result : RCST Ann KBytes),
      RCST.erase root tree = some erased ∧
      RCST.reconstruct source root erased = some result :=
  Silmaril.Proofs.Formats.RelativeCST.erase_reconstruct_tree hcons

end Silmaril.Formats.RelativeCST
