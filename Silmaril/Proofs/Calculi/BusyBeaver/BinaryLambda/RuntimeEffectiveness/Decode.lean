module

import all Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Effectiveness.TermCode
import all Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Correctness
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms

/-! Bounded inversion of the certificate serialization gives primitive-recursive exact decoding. -/

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

open Encodable Denumerable Primrec

attribute [local instance] certificatePrimcodable

-- Mathlib's tree tags multiply the payload by four and add at most seven.
private def nextBound (n : Nat) : Nat := 4 * ((n + 1) * (n + 1)) + 8

private def codeBound (length : Nat) : Nat := nextBound^[length] 0

private theorem codeBound_succ (n : Nat) : codeBound (n + 1) = nextBound (codeBound n) :=
  Function.iterate_succ_apply' nextBound n 0

private theorem le_nextBound (n : Nat) : n + 1 ≤ nextBound n := by
  have square := Nat.le_mul_self (n + 1)
  unfold nextBound
  omega

private theorem le_codeBound (n : Nat) : n ≤ codeBound n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [codeBound_succ]
    exact (Nat.succ_le_succ ih).trans (le_nextBound _)

private theorem pair_lt_square {x y n : Nat} (hx : x ≤ n) (hy : y ≤ n) :
    Nat.pair x y < (n + 1) * (n + 1) := by
  simpa only [Nat.pow_two] using (Nat.pair_lt_max_add_one_sq x y).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hx hy)) _)

private theorem pack_le_codeBound (t : Term) (length : Nat) (hlen : (encode t).length ≤ length) :
    Encodable.encode (pack (toCSLib t)) ≤ codeBound length := by
  induction t generalizing length with
  | var i =>
    cases length with
    | zero => simp [encode] at hlen
    | succ n =>
      have hi : i ≤ n := by
        simp [encode] at hlen
        omega
      have hb := pair_lt_square (hi.trans (le_codeBound n)) (Nat.zero_le _)
      change Encodable.encode (Nat.Partrec.Code.comp (ofNat Code i) .zero) ≤ codeBound (n + 1)
      rw [Nat.Partrec.Code.encodeCode_eq, Nat.Partrec.Code.encodeCode]
      change 2 * (2 * Nat.pair (Encodable.encode (ofNat Code i)) 0 + 1) + 4 ≤ _
      rw [encode_ofNat, codeBound_succ, nextBound]
      omega
  | lam body ih =>
    cases length with
    | zero => simp [encode] at hlen
    | succ n =>
      have hbody : (encode body).length ≤ n := by
        simp [encode] at hlen
        omega
      have hb := ih n hbody
      have square := Nat.le_mul_self (codeBound n + 1)
      change Encodable.encode (Nat.Partrec.Code.rfind' (pack (toCSLib body))) ≤ codeBound (n + 1)
      rw [Nat.Partrec.Code.encodeCode_eq, Nat.Partrec.Code.encodeCode, codeBound_succ, nextBound]
      change 2 * (2 * Encodable.encode (pack (toCSLib body)) + 1) + 1 + 4 ≤ _
      omega
  | app fn arg ihFn ihArg =>
    cases length with
    | zero => simp [encode] at hlen
    | succ n =>
      have hf : (encode fn).length ≤ n := by
        simp [encode] at hlen
        omega
      have ha : (encode arg).length ≤ n := by
        simp [encode] at hlen
        omega
      have hpair := pair_lt_square (ihFn n hf) (ihArg n ha)
      change Encodable.encode (Nat.Partrec.Code.pair (pack (toCSLib fn)) (pack (toCSLib arg))) ≤
        codeBound (n + 1)
      rw [Nat.Partrec.Code.encodeCode_eq, Nat.Partrec.Code.encodeCode, codeBound_succ, nextBound]
      change 2 * (2 * Nat.pair (Encodable.encode (pack (toCSLib fn)))
        (Encodable.encode (pack (toCSLib arg)))) + 4 ≤ _
      omega

private def matchesWord (word : List Bool) (index : Nat) : Prop :=
  serialize (unpack (ofNat Code index)) = some word

private instance : DecidableRel matchesWord := fun word index =>
  inferInstanceAs (Decidable (serialize (unpack (ofNat Code index)) = some word))

private def decodeCandidate (word : List Bool) : Nat :=
  (codeBound word.length).findGreatest (matchesWord word)

-- findGreatest returns zero when there is no match, so check the candidate.
private def decodeTerm (word : List Bool) : Option LTerm :=
  let index := decodeCandidate word
  if matchesWord word index then some (unpack (ofNat Code index)) else none

private theorem primrec_decodeTerm : Primrec decodeTerm := by
  have bounds : Primrec (fun word : List Bool => codeBound word.length) :=
    nat_iterate list_length (const 0)
      (nat_add.comp (nat_mul.comp (const 4)
        (nat_mul.comp (succ.comp snd) (succ.comp snd))) (const 8)).to₂
  have checkWord : PrimrecRel matchesWord :=
    Primrec.eq.comp
      (primrec_serialize.comp (primrec_unpack.comp ((Primrec.ofNat Code).comp snd)))
      (option_some.comp fst)
  have index : Primrec decodeCandidate := nat_findGreatest bounds checkWord
  exact ite (checkWord.comp Primrec.id index)
    (option_some.comp (primrec_unpack.comp ((Primrec.ofNat Code).comp index))) (const none)

private theorem decodeTerm_eq_map (word : List Bool) :
    decodeTerm word = (decode word).map toCSLib := by
  dsimp only [decodeTerm]
  split
  · rename_i h
    obtain ⟨term, ht, hw⟩ := serialize_inv h
    rw [decode_eq_some_iff.mpr hw, ht]
    rfl
  · rename_i h
    cases hd : decode word with
    | none => rfl
    | some term =>
      exfalso
      have hw := decode_eq_some_iff.mp hd
      apply h
      apply Nat.findGreatest_spec (m := Encodable.encode (pack (toCSLib term)))
      · exact pack_le_codeBound term word.length (by rw [hw])
      · rw [matchesWord, ofNat_encode, unpack_pack, serialize_embed, hw]

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
