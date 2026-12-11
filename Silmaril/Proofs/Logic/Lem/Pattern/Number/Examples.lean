module

public import Silmaril.Logic.Lem.Pattern.Number.Examples.Defs
import all Silmaril.Logic.Lem.Pattern.Number.Examples.Defs
public import Silmaril.Logic.Lem.Pattern.Number.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

namespace Silmaril.Logic.Lem.Pattern.Number.Examples.Proofs
open Core Elaboration
open scoped Shallow

-- Transport the imported scalar payload separately. The model equality
-- in the basis refinement need not reduce to reflexivity.
private def payload {D base : TypeModel} (h : Library.Scalar.types base = D) (k : Nat) : Nat :=
  let r := (Basis.on (Library.Adapter.model base) D).reference
  let num := r _ ⟨.inl (.numeral k), h⟩ (fun (i : Fin 0) => @Ty.denote 0 D Fin.elim0 (Fin.elim0 i))
  cast (congrArg (fun I => @Val _ I Fin.elim0 Library.Scalar.numeral) h.symm) num

private theorem payload_eq {D base : TypeModel} (h : Library.Scalar.types base = D) (k : Nat) :
    payload h k = k := by cases h; rfl

private def num (isa : Bool) (k : Nat) := BitVec.ofNat 32 (payload (project isa).prepared.scalars.eq_types k)

private def test (k x : BitVec 32) : Bool :=
  if (if decide (decide (k.toInt ≤ x.toInt) = true) then true else false) then true else false

private def expected (isa : Bool) (x : BitVec 32) :=
  if test (num isa 15) x then x - num isa 15
  else if test (num isa 7) x then x - num isa 7 else x

private theorem code (isa : Bool) : priority isa = expected isa := by
  cases isa <;> lem_rfl

public theorem equation (isa : Bool) (x : BitVec 32) : priority isa x = ordered x := by
  rw [code]
  have yes (k : BitVec 32) : test k x = true ↔ k.toInt ≤ x.toInt := by
    by_cases h : k.toInt ≤ x.toInt <;> simp [test, h]
  simp only [expected, num, payload_eq, yes, ordered]
  rfl

public theorem split_eq (x : BitVec 32) : splitAtSeven x = ordered x := by
  have sub : 7 ≤ x.toInt → (x - 7#32).toInt = x.toInt - 7 :=
    fun h => (int32_exact 7 x (by decide)).2 (by exact decide_eq_true h)
  unfold splitAtSeven ordered
  by_cases h : 7 ≤ x.toInt
  · simp only [h, ↓reduceIte, sub h, show 8 ≤ x.toInt - 7 ↔ 15 ≤ x.toInt by omega]
    rw [BitVec.sub_sub]; rfl
  · simp only [h, show ¬15 ≤ x.toInt by omega, ↓reduceIte]

end Silmaril.Logic.Lem.Pattern.Number.Examples.Proofs
