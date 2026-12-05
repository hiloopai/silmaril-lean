module

public import Silmaril.Computability.Pds.Raw.Defs
import Silmaril.Proofs.Computability.Pds.Raw

public section

namespace Silmaril.Computability.Pds.Raw

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Checker
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Store

/-- Canonical encodings survive the bit transport and query decoder exactly. -/
theorem rawQuery_encQuery (q : Query) :
    rawQuery (tokensBits (encQuery q)) = some q := by
  exact Proofs.Computability.Pds.Raw.rawQuery_encQuery q

/-- A valid canonical query packs to exactly the prepared frame used by `query_machine`. -/
theorem rawFrame_encQuery {q : Query} {trailer : List WSym}
    (hv : valid q = true) :
    rawFrame (tokensBits (encQuery q)) trailer =
      some (queryFrame q.states q.system q.automaton q.letters q.queryState q.stack trailer) := by
  exact Proofs.Computability.Pds.Raw.rawFrame_encQuery hv

/-- Raw acceptance is precisely complete decoding followed by the semantic validation checks. -/
theorem rawFrame_eq_some_iff {bs : List Bool} {trailer : List WSym} {frame : List WSym} :
    rawFrame bs trailer = some frame ↔
      ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧ frame = preparedRegions q trailer := by
  exact Proofs.Computability.Pds.Raw.rawFrame_eq_some_iff

/-- Odd, truncated, and trailing bit strings cannot produce a packed frame. -/
theorem rawFrame_none_of_rawQuery_none {bs : List Bool} {trailer : List WSym}
    (h : rawQuery bs = none) : rawFrame bs trailer = none := by
  exact Proofs.Computability.Pds.Raw.rawFrame_none_of_rawQuery_none h

/-- The frame is the generator frame followed by the query's word, root, finals, and trailer.
This is the region denotation consumed by the prepared machine. -/
theorem preparedRegions_eq_genFrame (q : Query) (trailer : List WSym) :
    preparedRegions q trailer =
      genFrame q.states q.system q.automaton q.letters
        (WSym.vmark :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
          :: (stateStore [q.queryState] ++ WSym.ssep
            :: (stateStore q.final ++ WSym.ssep :: trailer)))) := by
  exact Proofs.Computability.Pds.Raw.preparedRegions_eq_genFrame q trailer

end Silmaril.Computability.Pds.Raw

end
