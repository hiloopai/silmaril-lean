module

public import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Compiler.BoundedQuery
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms

public section

open Cslib (SKI)
open Nat.Partrec (Code)

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs

theorem evaln_hit (c : Code) (n : Nat) :
    (c.eval n).Dom ↔ ∃ k, (c.evaln k n).isSome = true := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hm
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨m, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨m, Code.evaln_complete.mpr ⟨k, hm⟩⟩

theorem compileWith_decodes (q c : Code) (n : Nat) :
    ∃ t, decode (compileWith q c n) = some t ∧ Closed t := by
  refine ⟨_, decode_encode _, ?_⟩
  exact closed_search (closed_ofSKI _) (closed_ofSKI _) (closed_ofSKI _)

theorem compileWith_exact {q : Code} (hq : TestCode q) (c : Code) (n : Nat) :
    (c.eval n).Dom ↔ Halts (compileWith q c n) := by
  let input := Nat.pair (Encodable.encode c) n
  let program := search (query q) (ofSKI (SKI.toChurch input)) (ofSKI (SKI.toChurch 0))
  have scope : Closed program := closed_search (closed_ofSKI _) (closed_ofSKI _) (closed_ofSKI _)
  have halt : Halts (compileWith q c n) ↔ Normalizes (toLambda program) := by
    constructor
    · rintro ⟨t, ht, _, h⟩
      have e : some program = some t := (decode_encode program).symm.trans ht
      simpa only [Option.some.inj e] using h
    · intro h
      exact ⟨program, decode_encode _, scope, h⟩
  have hSearch := search_normalizes (query q) (ofSKI (SKI.toChurch input))
    (fun k => ofSKI (SKI.toChurch k)) (fun k => boundedHit (Nat.pair input k))
    (closed_ofSKI _) (closed_ofSKI _) (fun _ => closed_ofSKI _) (fun _ => rfl)
    (fun k => query_correct hq input k)
  rw [halt, hSearch, evaln_hit]
  simp [boundedHit, input, Nat.unpair_pair, Denumerable.ofNat_encode]

theorem encode_numeral_computable :
    Computable (fun n : Nat => encode (ofSKI (SKI.toChurch n))) := by
  let leadingBits : List Bool := [false, true] ++ encode successor
  have append : Computable (fun xs : List Bool => leadingBits ++ xs) :=
    Computable.list_append.comp (Computable.const leadingBits) Computable.id
  have step : Computable₂ (fun (_ : Nat) (p : Nat × List Bool) => leadingBits ++ p.2) :=
    append.comp (Computable.snd.comp Computable.snd)
  refine (Computable.nat_rec Computable.id (Computable.const (encode (ofSKI (SKI.toChurch 0))))
    step).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change leadingBits ++ _ = _
    simp only [id_eq] at ih
    dsimp only
    rw [ih]
    rfl

theorem compileWith_computable (q : Code) : Computable₂ (compileWith q) := by
  let leadingBits : List Bool :=
    [false, true, false, true, false, true] ++ encode (round (query q)) ++ encode (round (query q))
  let suffix : List Bool := encode (ofSKI (SKI.toChurch 0))
  have input : Computable (fun p : Code × Nat => Nat.pair (Encodable.encode p.1) p.2) :=
    Primrec₂.natPair.to_comp.comp (Computable.encode.comp Computable.fst) Computable.snd
  have numeral := encode_numeral_computable.comp input
  refine (Computable.list_append.comp
    (Computable.list_append.comp (Computable.const leadingBits) numeral) (Computable.const suffix)).of_eq ?_
  rintro ⟨c, n⟩
  simp only [compileWith, search, encode, leadingBits, suffix, List.append_assoc, List.cons_append,
    List.nil_append]

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs
