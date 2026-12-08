module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
import Silmaril.Formats.Arrow.Body.Thms

public section

/-! Completeness of the typed column reader over expanded buffers. -/

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.Complete

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression

theorem readColumnsUsing_complete {Buffer : Type} {bytes : Buffer → KBytes} :
    ∀ {fields : List Field} {nodes : List FieldNode} {buffers : List Buffer}
      {columns : List Column} (index : Nat),
      ColumnsWireUsing bytes fields nodes buffers columns →
      Internal.readColumnsUsing bytes index fields nodes buffers = .ok columns
  | [], [], [], [], _, _ => rfl
  | field :: fields, node :: nodes, buffers, column :: columns, index, wire => by
    obtain ⟨physical, rest, next, columnWire, restWire⟩ := wire
    have read := (Body.readColumn_iff node physical column).mpr columnWire
    simp only [Internal.readColumnsUsing, next, read, Except.mapError,
      readColumnsUsing_complete (index + 1) restWire, bind, Except.bind, pure, Except.pure]
  | [], [], _ :: _, _, _, wire => wire.elim
  | [], [], [], _ :: _, _, wire => wire.elim
  | [], _ :: _, _, _, _, wire => wire.elim
  | _ :: _, [], _, _, _, wire => wire.elim
  | _ :: _, _ :: _, _, [], _, wire => wire.elim

end Silmaril.Proofs.Formats.Arrow.BodyCompression.Complete
