module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs
public import Mathlib.Computability.TuringMachine.ToPartrec
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Search.Thms
import Mathlib.Data.Nat.Bits

/-! An experimental bridge from closed-word normalization to Mathlib's TM2 evaluator. -/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.TuringExperiment

open Turing Turing.PartrecToTM2

/-- The one-element input to Mathlib's list-of-naturals machine, using the standard
Mathlib encoding of lists of Booleans. The TM2 initializer writes its bit representation
to the main stack using `trList`, leaving the other stacks empty. -/
def wordInput (word : List Bool) : List Nat := [Encodable.encode word]

theorem wordInput_computable : Computable wordInput :=
  (Primrec.list_cons.comp Primrec.encode (Primrec.const [])).to_comp

/-- Numerical names for Mathlib's four stack symbols. -/
def stackSymbolCode : Γ' → Nat
  | .consₗ => 0
  | .cons => 1
  | .bit0 => 2
  | .bit1 => 3

private def bitCode (b : Bool) : Nat := bif b then 3 else 2

private theorem trPosNum_codes (p : PosNum) :
    (trPosNum p).map stackSymbolCode = (p : Nat).bits.map bitCode := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    rw [PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ (Nat.ne_of_gt (PosNum.to_nat_pos p))]
    simp [trPosNum, stackSymbolCode, bitCode, ih]
  | bit1 p ih =>
    rw [PosNum.cast_bit1, ← two_mul, Nat.bit1_bits]
    simp [trPosNum, stackSymbolCode, bitCode, ih]

private theorem trNat_codes (n : Nat) :
    (trNat n).map stackSymbolCode = n.bits.map bitCode := by
  rw [← Num.to_of_nat n]
  generalize (n : Num) = p
  rw [trNat, Num.of_to_nat]
  cases p with
  | zero => rfl
  | pos p => exact trPosNum_codes p

private theorem primrec_bits : Primrec Nat.bits := by
  let step (prev : List (List Bool)) : Option (List Bool) :=
    if prev.length = 0 then some []
    else (prev[prev.length.div2]?).map (List.cons prev.length.bodd)
  have hstep : Primrec step := by
    open Primrec in
    exact Primrec.ite (Primrec.eq.comp list_length (const 0)) (const (some []))
      (option_map (list_getElem?.comp .id (nat_div2.comp list_length))
        (list_cons.comp (nat_bodd.comp (list_length.comp fst)) snd).to₂)
  have h := Primrec.nat_strong_rec (fun (_ : Unit) => Nat.bits) (hstep.comp Primrec.snd).to₂
  refine (h ?_).comp (Primrec.const ()) Primrec.id
  intro _ n
  have hlen : ((List.range n).map Nat.bits).length = n := by simp
  by_cases hn : n = 0
  · simp [step, hn]
  have hlt : n.div2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
  have hget : ((List.range n).map Nat.bits)[n.div2]? = some n.div2.bits := by
    simp [hlt]
  have hbit : n.div2 = 0 → n.bodd = true := by
    intro hz
    cases hb : n.bodd with
    | true => rfl
    | false => exact (hn (by simpa [hb, hz] using (Nat.bit_bodd_div2 n).symm)).elim
  have heq := Nat.bits_append_bit n.div2 n.bodd hbit
  rw [Nat.bit_bodd_div2] at heq
  simp [step, hlen, hn, hget, heq]

/-- Computability of the actual initial main stack, with each TM2 symbol written
as its numerical name. -/
theorem mainStack_computable (c : ToPartrec.Code) :
    Computable fun word => ((init c (wordInput word)).stk K'.main).map stackSymbolCode := by
  change Computable fun word => (trList (wordInput word)).map stackSymbolCode
  have hbits : Primrec fun word : List Bool => (Encodable.encode word).bits.map bitCode :=
    Primrec.list_map (primrec_bits.comp Primrec.encode)
      ((Primrec.dom_bool bitCode).comp Primrec.snd).to₂
  exact ((Primrec.list_append.comp hbits (Primrec.const [1])).of_eq fun word => by
    simp [wordInput, trNat_codes, stackSymbolCode]).to_comp

/-- One code fixes both the initial label and a finite set of labels closed under `tr`.
For every word, including open and malformed inputs, the execution halts exactly for
closed-word full normalization. -/
theorem exists_normalization_tm2_of_partrec {search : List Bool →. Nat} (hsearch : Partrec search)
    (hhalts : ∀ word, (search word).Dom ↔ WordHalts word) :
    ∃ c : ToPartrec.Code,
      @TM2.Supports _ _ _ _ ⟨trNormal c Cont'.halt⟩ tr (codeSupp c Cont'.halt) ∧
      ∀ word, (StateTransition.eval (TM2.step tr) (init c (wordInput word))).Dom ↔
        WordHalts word := by
  let f (n : Nat) : Part Nat :=
    (Encodable.decode (α := List Bool) n : Part (List Bool)).bind fun word =>
      (search word).map Encodable.encode
  have hf : Partrec f := Partrec.nat_iff.mpr hsearch
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  refine ⟨c, tr_supports c Cont'.halt, fun word => ?_⟩
  rw [tr_eval]
  have h := hc (⟨wordInput word, rfl⟩ : List.Vector Nat 1)
  change c.eval (wordInput word) = pure <$> f (Encodable.encode word) at h
  rw [h]
  simpa [f, Encodable.encodek, Part.map_eq_map] using hhalts word

/-- A fixed finite-support TM2 program semidecides full normalization of closed BLC words. -/
theorem exists_normalization_tm2 :
    ∃ c : ToPartrec.Code,
      @TM2.Supports _ _ _ _ ⟨trNormal c Cont'.halt⟩ tr (codeSupp c Cont'.halt) ∧
      ∀ word, (StateTransition.eval (TM2.step tr) (init c (wordInput word))).Dom ↔
        WordHalts word :=
  exists_normalization_tm2_of_partrec partrec_haltingSearch haltingSearch_dom

end Silmaril.Calculi.BusyBeaver.BinaryLambda.TuringExperiment
