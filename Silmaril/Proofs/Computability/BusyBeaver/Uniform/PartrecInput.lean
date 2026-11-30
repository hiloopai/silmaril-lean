module

public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.Computability.PartrecCode

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.TableCode.Proofs

open Turing.PartrecToTM2

/-- A binary positive integer whose digits are all one. -/
def ones : Nat → PosNum
  | 0 => .one
  | n + 1 => .bit1 (ones n)

/-- A unary input count represented as an ordinary natural for the fixed interpreter. -/
def markedNat (n : Nat) : Nat := (ones n : Nat)

/-- Recover the count, unpair the source code and argument, and run the Mathlib program. -/
def interpret (x : Nat) : Part Nat :=
  (Nat.rfind (PFun.lift fun n => decide (markedNat n = x))).bind
    (fun n => (Denumerable.ofNat Nat.Partrec.Code n.unpair.1).eval n.unpair.2)

private theorem markedNat_succ (n : Nat) :
    markedNat (n + 1) = markedNat n + markedNat n + 1 := PosNum.cast_bit1 (ones n)

private theorem markedNat_prim : Primrec markedNat := by
  have h : Primrec₂ (fun (_ : Nat) v => v + v + 1) :=
    (Primrec.succ.comp₂ (Primrec.nat_add.comp₂ .right .right))
  apply (Primrec.nat_rec₁ 1 h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [markedNat_succ, ← ih]

private theorem markedNat_injective : Function.Injective markedNat :=
  (strictMono_nat_of_lt_succ fun n => by rw [markedNat_succ]; omega).injective

private theorem read_markedNat (n : Nat) :
    Nat.rfind (PFun.lift fun i => decide (markedNat i = markedNat n)) = Part.some n := by
  obtain ⟨i, hi, _⟩ := Nat.rfind_min' (p := fun i => decide (markedNat i = markedNat n)) (m := n) (by simp)
  have he : markedNat i = markedNat n := by simpa using Nat.rfind_spec hi
  have ht := markedNat_injective he
  subst i
  exact Part.eq_some_iff.mpr hi

theorem interpret_partrec : Partrec interpret := by
  have hfind : Partrec fun x => Nat.rfind (PFun.lift fun n => decide (markedNat n = x)) := by
    apply Partrec.rfind
    have he : Primrec fun v : Nat × Nat => decide (markedNat v.2 = v.1) :=
      (Primrec.eq.comp (markedNat_prim.comp Primrec.snd) Primrec.fst).decide
    exact he.to₂.to_comp.partrec
  have unpair : Computable Nat.unpair := Primrec.unpair.to_comp
  have heval : Partrec fun (n : Nat) => (Denumerable.ofNat Nat.Partrec.Code n.unpair.1).eval n.unpair.2 :=
    Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat _).comp (Computable.fst.comp unpair)) (Computable.snd.comp unpair)
  exact hfind.bind ((heval.comp Computable.snd).to₂)

theorem interpret_code (c : Nat.Partrec.Code) (arg : Nat) :
    interpret (markedNat (Nat.pair (Encodable.encode c) arg)) = c.eval arg := by
  rw [interpret, read_markedNat, Part.bind_some, Nat.unpair_pair, Denumerable.ofNat_encode]

theorem trList_markedNat (n : Nat) :
    trList [markedNat n] = List.replicate (n + 1) Γ'.bit1 ++ [Γ'.cons] := by
  have h : trPosNum (ones n) = List.replicate (n + 1) Γ'.bit1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [ones, trPosNum, List.replicate_succ, ih]
  simp only [trList, trNat, markedNat, PosNum.of_to_nat, trNum, h]

end Silmaril.Computability.BusyBeaver.TableCode.Proofs
