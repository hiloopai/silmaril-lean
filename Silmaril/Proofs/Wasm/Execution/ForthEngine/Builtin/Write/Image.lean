module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Defs
import Silmaril.Wasm.Execution.ForthEngine.Thms

/-! Order and noninterference for a stack segment written from top to bottom. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Proofs

theorem apply_other (base : Cell) (im : Image) (ys : List Cell) {q : Loc}
    (h : ∀ i < ys.length, q ≠ .slot .data (base + BitVec.ofNat 32 i)) :
    apply base im ys q = im q := by
  induction ys generalizing im with
  | nil => rfl
  | cons y ys ih =>
    rw [apply_cons, ih _ (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      Image.put_other _ _ (h ys.length (Nat.lt_succ_self _))]

private theorem index_nat (base : Cell) {i : Nat} (h : base.toNat + i < 2 ^ 32) :
    (base + BitVec.ofNat 32 i).toNat = base.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt h]

theorem apply_outside (base : Cell) (im : Image) (ys : List Cell) (q : Cell)
    (hb : base.toNat + ys.length ≤ 2 ^ 32)
    (hq : q.toNat < base.toNat ∨ base.toNat + ys.length ≤ q.toNat) :
    apply base im ys (.slot .data q) = im (.slot .data q) := by
  apply apply_other
  intro i hi e
  have eq := congrArg BitVec.toNat (Loc.slot.inj e).2
  rw [index_nat base (by omega)] at eq
  omega

theorem apply_slot (base : Cell) (im : Image) (ys : List Cell) (i : Nat)
    (hb : base.toNat + ys.length ≤ 2 ^ 32) (hi : i < ys.length) :
    apply base im ys (.slot .data (base + BitVec.ofNat 32 i)) = ys[ys.length - 1 - i] := by
  induction ys generalizing im with
  | nil => simp at hi
  | cons y ys ih =>
    simp only [List.length_cons] at hb hi
    rw [apply_cons]
    by_cases h : i < ys.length
    · rw [ih _ (by omega) h]
      simp only [List.length_cons, show ys.length + 1 - 1 - i = (ys.length - 1 - i) + 1 by omega,
        List.getElem_cons_succ]
    · have e : i = ys.length := by omega
      subst i
      rw [apply_outside _ _ _ _ (by omega) (.inr (by rw [index_nat base (by omega)])),
        Image.put_self]
      simp

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Proofs
