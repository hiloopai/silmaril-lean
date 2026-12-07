module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Leaf.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Tree.Thms
import Silmaril.Computability.BusyBeaver.ZFC.Code.Subst.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
import Mathlib.Logic.Equiv.List

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.ZFC.LeafCode

open Nat.Partrec (Code)
open Silmaril.Computability.BusyBeaver.PartrecCode
open Silmaril.Computability.BusyBeaver.ZFC
open Silmaril.Computability.BusyBeaver.ZFC.LeafCode
open Silmaril.Logic.Halting.ZFC.Certificates.Godel

private theorem const_eval (k x : Nat) : (Code.const k).eval x = Part.some k := Code.eval_const k x

private theorem subst_any (y : Nat) : SubstCode.subst.eval y =
    Part.some (Encodable.encode (substCode (decList y.unpair.2) y.unpair.1)) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.2]
  exact SubstCode.subst_eval _ _

theorem choiceGoal_eval (scope index : Nat) :
    choiceGoal.eval (Nat.pair scope index) =
      Part.some (Encodable.encode (choiceGoalCode scope index)) := by
  rw [choiceGoal, ifZero_eval (call₂_eval sub_eval' left_eval right_eval) zero_eval
    (comp_eval subst_any (pair_eval (binConst_eval _) (cons_eval right_eval zero_eval)))]
  simp only [Nat.unpair_pair, choiceGoalCode]
  by_cases h : index < scope
  · rw [show Nat.pair index 0 + 1 = encList [index] from rfl, decList_encList]
    simp [h, show scope - index ≠ 0 by omega]
  · simp [h, show scope - index = 0 by omega]

/-- Read an encoded image. -/
def decodeImage (e : Nat) : Option Nat := if e = 0 then none else some (e - 1)

private theorem decList_succ (v : Nat) : decList (v + 1) = v.unpair.1 :: decList v.unpair.2 := by
  rw [decList]; simp

private theorem ofNat_option (k : Nat) :
    Denumerable.ofNat (Option Nat) k = decodeImage k := by
  cases k with
  | zero => simpa [decodeImage] using Denumerable.ofNat_encode (α := Option Nat) none
  | succ k => simpa [decodeImage] using Denumerable.ofNat_encode (α := Option Nat) (some k)

theorem decode_list (code : Nat) :
    Encodable.decode (α := List (Option Nat)) code = some ((decList code).map decodeImage) := by
  induction code using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [decList]
    | succ v =>
      rw [Encodable.decode_list_succ, ih _ (Nat.lt_of_le_of_lt (Nat.unpair_right_le v)
        (Nat.lt_succ_self v)), decList_succ]
      simp [Seq.seq, ofNat_option]

theorem allBounded_eval (l : List Nat) (scope : Nat) :
    allBounded.eval (Nat.pair (encList l) scope) =
      Part.some (if ∀ e ∈ l, e ≤ scope then 1 else 0) := by
  have step := pair_eval (comp_eval left_eval right_eval) (call₂_eval mul_eval'
    (comp_eval right_eval right_eval) (comp_eval isZero_eval
      (call₂_eval sub_eval' left_eval (comp_eval left_eval right_eval))))
  have fold : ∀ z, (listFold boundStep).eval z = Part.some ((decList z.unpair.1).foldl _ z.unpair.2) :=
    fun z => by
      conv_lhs => rw [← Nat.pair_unpair z, ← encList_decList z.unpair.1]
      exact listFold_eval step _ _
  rw [allBounded, comp_eval right_eval (comp_eval fold (pair_eval left_eval
    (pair_eval right_eval (const_eval 1))))]
  simp only [Nat.unpair_pair, decList_encList]
  congr 1
  suffices h : ∀ (l : List Nat) (ok : Nat), ok ≤ 1 → (l.foldl (fun a e => Nat.pair a.unpair.1
      (a.unpair.2 * (1 - (e - a.unpair.1)))) (Nat.pair scope ok)) =
      Nat.pair scope (if ∀ e ∈ l, e ≤ scope then ok else 0) by
    rw [h l 1 (le_refl _)]; simp
  intro l
  induction l with
  | nil => intro ok _; simp
  | cons e l ih =>
    intro ok hok
    simp only [List.foldl_cons, Nat.unpair_pair]
    by_cases he : e ≤ scope
    · rw [show e - scope = 0 by omega, Nat.sub_zero, Nat.mul_one, ih ok hok]
      simp [he]
    · rw [show 1 - (e - scope) = 0 by omega, Nat.mul_zero, ih 0 (Nat.zero_le _)]
      simp [he]

theorem decodeAssignment_eval (scope count code : Nat) :
    Silmaril.Computability.BusyBeaver.ZFC.LeafCode.decodeAssignment.eval
      (Nat.pair scope (Nat.pair count code)) =
      Part.some (encOptList ((decodeRawAssignment scope count code).map
        (List.map Encodable.encode))) := by
  have raw := comp_eval right_eval right_eval
  have len : ∀ y, listLength.eval y = Part.some (decList y).length := fun y => by
    have := listLength_eval (decList y)
    rwa [encList_decList] at this
  have bnd : ∀ y, allBounded.eval y = Part.some (if ∀ e ∈ decList y.unpair.1, e ≤ y.unpair.2
      then 1 else 0) := fun y => by
    conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1]
    exact allBounded_eval _ _
  rw [Silmaril.Computability.BusyBeaver.ZFC.LeafCode.decodeAssignment, ifZero_eval (call₂_eval dist_eval (comp_eval len raw)
    (comp_eval left_eval right_eval)) (ifZero_eval (call₂_eval dist_eval
      (comp_eval bnd (pair_eval raw left_eval)) (const_eval 1)) (comp_eval succ_eval raw) zero_eval)
    zero_eval]
  simp only [Nat.unpair_pair, decodeRawAssignment, decode_list, Option.filter_some]
  have enc : ((decList code).map decodeImage).map Encodable.encode = decList code := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (decList code)]
    apply List.map_congr_left
    intro e _
    show Encodable.encode (decodeImage e) = e
    unfold decodeImage
    split
    · simp_all
    · simp; omega
  have all : ((decList code).map decodeImage).all (fun x => x.all (fun i => decide (i < scope))) =
      decide (∀ e ∈ decList code, e ≤ scope) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]
    constructor
    · intro h e he
      have := h _ ⟨e, he, rfl⟩
      unfold decodeImage at this
      split at this <;> simp_all
      omega
    · rintro h _ ⟨e, he, rfl⟩
      have := h e he
      unfold decodeImage
      split <;> simp
      omega
  simp only [all]
  by_cases hl : (decList code).length = count <;> by_cases hb : ∀ e ∈ decList code, e ≤ scope
  · simp [hl, eq_true hb, encOptList, encList_decList, enc]
  · simp [hl, eq_false hb, encOptList]
  · simp [hl, eq_true hb, encOptList]
    omega
  · simp [eq_false hb, encOptList]

end Silmaril.Proofs.Computability.BusyBeaver.ZFC.LeafCode
