module

public import Silmaril.Computability.Pds.Raw.Defs
public import Silmaril.Computability.Pds.Machine.Thms
public import Silmaril.Computability.Pds.Encode.Thms
public import Silmaril.Computability.Pds.Checker.Thms

public section

namespace Silmaril.Proofs.Computability.Pds.Raw

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Checker
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Raw
open Silmaril.Computability.Pds.Store

theorem rawQuery_encQuery (q : Query) :
    rawQuery (tokensBits (encQuery q)) = some q := by
  simp [rawQuery, bitsToken_tokenBits, decQuery_encQuery]

theorem rawFrame_encQuery {q : Query} {trailer : List WSym}
    (hv : valid q = true) :
    rawFrame (tokensBits (encQuery q)) trailer =
      some (queryFrame q.states q.system q.automaton q.letters q.queryState q.stack trailer) := by
  simp [rawFrame, rawQuery, bitsToken_tokenBits, decQuery_encQuery, hv, preparedRegions]

theorem rawFrame_eq_some_iff {bs : List Bool} {trailer : List WSym} {frame : List WSym} :
    rawFrame bs trailer = some frame ↔
      ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧ frame = preparedRegions q trailer := by
  constructor
  · intro h
    unfold rawFrame at h
    cases hq : rawQuery bs with
    | none => simp [hq] at h
    | some q =>
      rw [hq] at h
      cases hv : valid q with
      | false => simp [hv] at h
      | true =>
        refine ⟨q, rfl, hv, ?_⟩
        simp [hv] at h
        exact h.symm
  · rintro ⟨q, hq, hv, rfl⟩
    simp [rawFrame, hq, hv]

theorem rawFrame_none_of_rawQuery_none {bs : List Bool} {trailer : List WSym}
    (h : rawQuery bs = none) : rawFrame bs trailer = none := by
  simp [rawFrame, h]

theorem preparedRegions_eq_genFrame (q : Query) (trailer : List WSym) :
    preparedRegions q trailer =
      genFrame q.states q.system q.automaton q.letters
        (WSym.vmark :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
          :: (stateStore [q.queryState] ++ WSym.ssep
            :: (stateStore q.final ++ WSym.ssep :: trailer)))) := by
  rfl

end Silmaril.Proofs.Computability.Pds.Raw

end
