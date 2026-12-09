module

public import Silmaril.Formats.Tokenization.BPE.Defs
import Silmaril.Proofs.Formats.Tokenization.BPE.Reference
import Silmaril.Proofs.Formats.Tokenization.BPE.Selection

public section

namespace Silmaril.Formats.Tokenization.BPE

/-- A chosen pair is eligible and has least rank. Every earlier eligible pair
has strictly greater rank. -/
theorem chooseMerge?_some {ranks : RankLookup} {chunks : List Bytes} {m : Merge}
    (h : chooseMerge? ranks chunks = some m) :
    rankAt? ranks chunks m.index = some m.rank ∧
      ∀ i rank, rankAt? ranks chunks i = some rank →
        m.rank ≤ rank ∧ (i < m.index → m.rank < rank) :=
  Proofs.Formats.Tokenization.BPE.chooseMerge?_some h

theorem chooseMerge?_none_iff {ranks : RankLookup} {chunks : List Bytes} :
    chooseMerge? ranks chunks = none ↔ ∀ i, rankAt? ranks chunks i = none :=
  Proofs.Formats.Tokenization.BPE.chooseMerge?_none_iff

/-- A merge removes one boundary and preserves the concatenated bytes. -/
theorem mergeStep?_some {ranks : RankLookup} {chunks : List Bytes}
    {next : {next : List Bytes // next.length < chunks.length}}
    (h : mergeStep? ranks chunks = some next) :
    next.val.length + 1 = chunks.length ∧ next.val.flatten = chunks.flatten :=
  Proofs.Formats.Tokenization.BPE.mergeStep?_some h

theorem segment_flatten (ranks : RankLookup) (piece : Bytes) :
    (segment ranks piece).flatten = piece :=
  Proofs.Formats.Tokenization.BPE.segment_flatten ranks piece

theorem segment_stopped (ranks : RankLookup) (piece : Bytes) (i : Nat) :
    rankAt? ranks (segment ranks piece) i = none :=
  Proofs.Formats.Tokenization.BPE.segment_stopped ranks piece i

/-- Coverage of the singleton bytes in this piece suffices for merge encoding. -/
theorem encodeMerges?_total {ranks : RankLookup} {piece : Bytes}
    (covered : ∀ byte ∈ piece, ∃ rank, ranks [byte] = some rank) :
    ∃ ids, encodeMerges? ranks piece = some ids :=
  Proofs.Formats.Tokenization.BPE.encodeMerges?_total covered

theorem encodePiece?_total {ranks : RankLookup} {piece : Bytes}
    (covered : ∀ byte ∈ piece, ∃ rank, ranks [byte] = some rank) :
    ∃ ids, encodePiece? ranks piece = some ids :=
  Proofs.Formats.Tokenization.BPE.encodePiece?_total covered

/-- The decoder must recover the spelling of each successful forward lookup. -/
theorem decode?_encodeMerges? {ranks : RankLookup} {spellings : ByteLookup}
    (agree : ∀ ⦃bytes rank⦄, ranks bytes = some rank → spellings rank = some bytes)
    {piece : Bytes} {ids : List UInt32} (h : encodeMerges? ranks piece = some ids) :
    decode? spellings ids = some piece :=
  Proofs.Formats.Tokenization.BPE.decode?_encodeMerges? agree h

theorem decode?_encodePiece? {ranks : RankLookup} {spellings : ByteLookup}
    (agree : ∀ ⦃bytes rank⦄, ranks bytes = some rank → spellings rank = some bytes)
    {piece : Bytes} {ids : List UInt32} (h : encodePiece? ranks piece = some ids) :
    decode? spellings ids = some piece :=
  Proofs.Formats.Tokenization.BPE.decode?_encodePiece? agree h

end Silmaril.Formats.Tokenization.BPE
