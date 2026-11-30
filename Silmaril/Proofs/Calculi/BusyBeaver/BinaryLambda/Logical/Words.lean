module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Unary.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical.Proofs

open Nat.Partrec (Code)

private theorem wordHalts_encode (term : Term) : WordHalts (encode term) ↔ Halts term := by
  rw [wordHalts_iff_decoded_halts]
  simp [decode_encode]

theorem compiler_halts_iff_wordHalts (word : List Bool) : Compiler.Halts word ↔ WordHalts word := by
  cases hDecode : decode word with
  | none => simp [Compiler.Halts, wordHalts_iff_decoded_halts, hDecode]
  | some term =>
    rw [decode_eq_some_iff.mp hDecode, Compiler.halts_encode_iff, wordHalts_encode]

theorem compile_wordHalts (code : Code) (input : Nat) :
    (code.eval input).Dom ↔ WordHalts (Compiler.compile code input) :=
  (Compiler.compile_exact code input).trans (compiler_halts_iff_wordHalts _)

theorem churchDomain_encode (term : Term) (input : Nat) :
    ChurchDomain (encode term) input ↔ Halts (.app term (Compiler.churchNumeral input)) :=
  wordHalts_encode (.app term (Compiler.churchNumeral input))

private theorem churchBody_bits_computable :
    Computable (fun n => encode (Compiler.churchBody n)) := by
  let prefixBits := [false, true] ++ encode (.var 1)
  have prepend : Computable (fun bits : List Bool => prefixBits ++ bits) :=
    Computable.list_append.comp (Computable.const prefixBits) Computable.id
  have step : Computable₂ (fun (_ : Nat) (p : Nat × List Bool) => prefixBits ++ p.2) :=
    prepend.comp (Computable.snd.comp Computable.snd)
  refine (Computable.nat_rec Computable.id (Computable.const (encode (.var 0))) step).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change prefixBits ++ _ = encode (Compiler.churchBody (n + 1))
    simp only [id_eq] at ih
    dsimp only
    rw [ih]
    rfl

theorem applyChurch_computable : Computable₂ applyChurch :=
  Computable.list_append.comp (Computable.const [false, true])
    (Computable.list_append.comp Computable.fst
      (Computable.list_append.comp (Computable.const [false, false, false, false])
        (churchBody_bits_computable.comp Computable.snd)))

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical.Proofs
