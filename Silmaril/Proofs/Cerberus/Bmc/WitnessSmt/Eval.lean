module

public import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.Codec
public import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt.Proofs

open Cat Silmaril.Logic.Smt

abbrev At {n : Nat} (ρ : Model) (t : Term) (v : Val) : Prop :=
  t.eval (declarations n) ρ = some v

private theorem evalVar {n : Nat} {ρ : Model} {k : Nat} {z : Int}
    (hk : k < n+n) (h : ρ (name k) = .int z) : At (n := n) ρ (.var (name k)) (.int z) := by
  have hm : (declarations n).any (·.1 == name k) = true :=
    List.any_eq_true.mpr ⟨(name k, .int), mem_decl hk, by simp⟩
  simp [At, Term.eval, hm, h]

theorem evalRf {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (i : Fin n) :
    At (n := n) ρ (rfTerm i) (.int (w.rf i).val) := evalVar (by omega) (h.rf i)

theorem evalClock {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (i : Fin n) :
    At (n := n) ρ (clockTerm i) (.int (w.clock i)) := evalVar (by omega) (h.clock i)

theorem evAnd {n : Nat} {ρ : Model} {a b : Term} {u v : Bool}
    (ha : At (n := n) ρ a (.bool u)) (hb : At (n := n) ρ b (.bool v)) :
    At (n := n) ρ (FiniteGuarded.and a b) (.bool (u && v)) := by
  simp [At, FiniteGuarded.and, Term.eval, Args.eval, Op.apply, bools, ha, hb]

private theorem evOr {n : Nat} {ρ : Model} {a b : Term} {u v : Bool}
    (ha : At (n := n) ρ a (.bool u)) (hb : At (n := n) ρ b (.bool v)) :
    At (n := n) ρ (FiniteGuarded.or a b) (.bool (u || v)) := by
  simp [At, FiniteGuarded.or, Term.eval, Args.eval, Op.apply, bools, ha, hb]

private theorem evAny {n : Nat} {ρ : Model} {α : Type} (xs : List α) {f : α → Term} {g : α → Bool}
    (h : ∀ x, At (n := n) ρ (f x) (.bool (g x))) :
    At (n := n) ρ (CatSmt.anyTerms (xs.map f)) (.bool (xs.any g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact evOr (h x) ih

theorem evEq {n : Nat} {ρ : Model} {a b : Term} {u v : Int}
    (ha : At (n := n) ρ a (.int u)) (hb : At (n := n) ρ b (.int v)) :
    At (n := n) ρ (bin .eq a b) (.bool (decide (u = v))) := by
  have hbe : (Val.int u == Val.int v) = decide (u = v) := by
    by_cases h : u = v <;> simp [h]
  simp [At, bin, Term.eval, Args.eval, Op.apply, sameSort, Val.sort, chain, ha, hb, hbe]

private theorem evNe {n : Nat} {ρ : Model} {a b : Term} {u v : Int}
    (ha : At (n := n) ρ a (.int u)) (hb : At (n := n) ρ b (.int v)) :
    At (n := n) ρ (neq a b) (.bool (u != v)) := by
  simp [At, neq, CatSmt.neg, Term.eval, Args.eval, Op.apply, evEq ha hb]
  by_cases h : u = v <;> simp [h]

theorem evLt {n : Nat} {ρ : Model} {a b : Term} {u v : Int}
    (ha : At (n := n) ρ a (.int u)) (hb : At (n := n) ρ b (.int v)) :
    At (n := n) ρ (bin .lt a b) (.bool (decide (u < v))) := by
  simp [At, bin, Term.eval, Args.eval, Op.apply, intCmp, ints, chain, ha, hb]

private theorem evLe {n : Nat} {ρ : Model} {a b : Term} {u v : Int}
    (ha : At (n := n) ρ a (.int u)) (hb : At (n := n) ρ b (.int v)) :
    At (n := n) ρ (bin .le a b) (.bool (decide (u ≤ v))) := by
  simp [At, bin, Term.eval, Args.eval, Op.apply, intCmp, ints, chain, ha, hb]

theorem evalRange {n : Nat} {ρ : Model} (hs : WellTyped n ρ) (i : Fin n) :
    At (n := n) ρ (rangeTerm i) (.bool (decide (0 ≤ readInt ρ (name i.val)) &&
      decide (readInt ρ (name i.val) < (n : Int)))) := by
  have hv := evalVar (n := n) (k := i.val) (by omega) (model_int hs (by omega : i.val < n+n))
  exact evAnd (evLe rfl hv) (evLt hv rfl)

private theorem finEq {n : Nat} (a b : Fin n) :
    decide ((a.val : Int) = (b.val : Int)) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq, Int.ofNat_inj, Fin.ext_iff]

theorem evalRead {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (x : Fixed n) (r : Fin n) :
    At (n := n) ρ (readTerm x r) (.bool ((x.witness w).checkRead x.active r)) := by
  unfold readTerm BaseWitness.Witness.checkRead
  change At (n := n) ρ (if (x.kind r).isRead && x.active r then _ else _) (.bool
    (if (x.kind r).isRead && x.active r then _ else _))
  split
  · let good (s : Fin n) := (x.kind s).isWrite && x.sameLoc r s && x.value.check r s && x.active s
    have he : ∀ s : Fin n, At (n := n) ρ
        (FiniteGuarded.and (bin .eq (rfTerm r) (.int s.val)) (.bool (good s)))
        (.bool ((w.rf r == s) && good s)) := by
      intro s
      rw [← finEq]
      exact evAnd (evEq (evalRf h r) rfl) rfl
    have hc : ((vertices n).any fun s => (w.rf r == s) && good s) = good (w.rf r) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.any_eq_true, mem_vertices, beq_iff_eq]
    change At (n := n) ρ _ (.bool (good (w.rf r)))
    rw [← hc]
    exact evAny (vertices n) he
  · rfl

theorem evalPair {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (x : Fixed n) (a b : Fin n) :
    At (n := n) ρ (pairTerm x a b) (.bool ((x.witness w).checkPair x.active a b)) := by
  unfold pairTerm BaseWitness.Witness.checkPair
  change At (n := n) ρ (if (x.kind a).isWrite && (x.kind b).isWrite && x.active a && x.active b &&
    (a != b) && x.sameLoc a b then _ else _) (.bool
    (if (x.kind a).isWrite && (x.kind b).isWrite && x.active a && x.active b &&
      (a != b) && x.sameLoc a b then _ else _))
  split
  · exact evNe (evalClock h a) (evalClock h b)
  · rfl

theorem evalClockCheck {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (x : Fixed n) (a : Fin n) :
    At (n := n) ρ (clockCheckTerm x a) (.bool ((x.witness w).checkClock x.initial a)) := by
  unfold clockCheckTerm BaseWitness.Witness.checkClock
  split
  · change At (n := n) ρ _ (.bool (w.clock a == 0))
    have he : (w.clock a == 0) = decide (w.clock a = 0) := by
      by_cases hh : w.clock a = 0 <;> simp [hh]
    rw [he]
    exact evEq (evalClock h a) (b := .int 0) rfl
  · exact evLt rfl (evalClock h a)

private theorem evalRawRf {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (x : Fixed n) (a b : Fin n) :
    At (n := n) ρ (rawRf x a b) (.bool ((x.witness w).rf a b)) := by
  change At (n := n) ρ _ (.bool ((x.kind b).isRead && (w.rf b == a)))
  rw [← finEq]
  exact evAnd rfl (evEq (evalRf h b) rfl)

private theorem evalRawCo {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (x : Fixed n) (a b : Fin n) :
    At (n := n) ρ (rawCo x a b) (.bool ((x.witness w).co a b)) :=
  evAnd (evAnd (evAnd (evLt (evalClock h a) (evalClock h b)) rfl) rfl) rfl

theorem interprets {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (x : Fixed n) :
    CatSmt.Interprets (declarations n) ρ (catInputs x) (x.env w) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro r a b
  cases r <;> first | exact evalRawRf h x a b | exact evalRawCo h x a b |
    exact evAnd (evalRawRf h x a b) rfl | rfl

end Silmaril.Cerberus.Bmc.WitnessSmt.Proofs
