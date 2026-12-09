module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Schema.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Tree.Thms
import Silmaril.Computability.BusyBeaver.ZFC.Code.Named.Thms
import Silmaril.Computability.BusyBeaver.ZFC.Code.Rules.Thms
import Silmaril.Computability.BusyBeaver.ZFC.Code.Leaf.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
import Mathlib.Tactic.IntervalCases

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.ZFC.SchemaCode

open Nat.Partrec (Code)
open Silmaril.Computability.BusyBeaver.PartrecCode
open Silmaril.Computability.BusyBeaver.ZFC
open Silmaril.Computability.BusyBeaver.ZFC.SchemaCode
open Silmaril.Logic.Halting.ZFC.Certificates.Godel

private theorem const_eval (k x : Nat) : (Code.const k).eval x = Part.some k := Code.eval_const k x

/-- A code paired with the total function it computes. -/
private abbrev Computes (c : Code) (f : Nat → Nat) : Prop := ∀ x, c.eval x = Part.some (f x)

private theorem fresh_eval {c : Code} {f : Nat → Nat} (hc : Computes c f) :
    ∀ {ds : List Code} {gs : List (Nat → Nat)}, List.Forall₂ Computes ds gs → ∀ x,
      (fresh c ds).eval x = Part.some (if f x ∉ gs.map (fun g : Nat → Nat => g x) then 0 else 1)
  | [], [], .nil, x => by simp [fresh, zero_eval]
  | _ :: _, g :: _, .cons hd rest, x => by
    rw [fresh, ifZero_eval (call₂_eval dist_eval hc hd) (const_eval 1) (fresh_eval hc rest)]
    simp only [Nat.unpair_pair, List.map_cons, List.mem_cons, not_or]
    by_cases e : f x = g x
    · simp [e]
    · have : (f x - g x) + (g x - f x) ≠ 0 := by omega
      simp only [e, not_false_eq_true, true_and, this, ite_false]

private theorem distinct_eval {k : Code} {kf : Nat → Nat} (hk : Computes k kf) :
    ∀ {cs : List Code} {fs : List (Nat → Nat)}, List.Forall₂ Computes cs fs → ∀ x,
      (distinct k cs).eval x =
        Part.some (if (∀ v ∈ fs.map (fun g : Nat → Nat => g x), v < kf x) ∧ (fs.map (fun g : Nat → Nat => g x)).Nodup then 0 else 1)
  | [], [], .nil, x => by simp [distinct, zero_eval]
  | _ :: _, f :: fs, .cons hc rest, x => by
    rw [distinct, ifZero_eval (call₂_eval sub_eval' hk hc) (const_eval 1)
      (ifZero_eval (fresh_eval hc rest) (distinct_eval hk rest) (const_eval 1))]
    simp only [Nat.unpair_pair, List.map_cons, List.mem_cons, List.nodup_cons, forall_eq_or_imp]
    by_cases lt : f x < kf x
    · have : kf x - f x ≠ 0 := by omega
      by_cases m : f x ∈ fs.map (fun g : Nat → Nat => g x) <;> simp [this, lt, m]
    · simp [show kf x - f x = 0 by omega, lt]

private theorem np_c {a b : Code} {fa fb : Nat → Nat} (t : Nat) (ha : Computes a fa)
    (hb : Computes b fb) : Computes (np t a b) (fun v => namedPair t (fa v) (fb v)) := fun v => by
  rw [np, RuleCode.tagged, call₂_eval add_eval' (call₂_eval mul_eval' (const_eval 32)
    (pair_eval ha hb)) (const_eval t)]
  simp [namedPair, tagged]

private theorem tg_c {a : Code} {fa : Nat → Nat} (t : Nat) (ha : Computes a fa) :
    Computes (RuleCode.tagged t a) (fun v => tagged t (fa v)) := fun v => by
  rw [RuleCode.tagged, call₂_eval add_eval' (call₂_eval mul_eval' (const_eval 32) ha) (const_eval t)]
  simp [tagged]

section Constructors
variable {x y z w p : Code} {fx fy fz fw fp : Nat → Nat}

private theorem extC_c (hx : Computes x fx) (hy : Computes y fy) (hz : Computes z fz) :
    Computes (extC x y z) (fun v => extCode (fx v) (fy v) (fz v)) :=
  np_c 4 (np_c 8 hz (np_c 5 (np_c 2 hz hx) (np_c 2 hz hy))) (np_c 1 hx hy)
private theorem repC_c (hx : Computes x fx) (hy : Computes y fy) (hz : Computes z fz)
    (hw : Computes w fw) (hp : Computes p fp) :
    Computes (repC x y z w p) (fun v => repCode (fx v) (fy v) (fz v) (fw v) (fp v)) :=
  np_c 4 (np_c 8 hw (np_c 9 hy (np_c 8 hz (np_c 4 (np_c 8 hy hp) (np_c 1 hz hy)))))
    (np_c 9 hy (np_c 8 hz (np_c 5 (np_c 2 hz hy) (np_c 9 hw (np_c 6 (np_c 2 hw hx) (np_c 8 hy hp))))))
private theorem sepC_c (hx : Computes x fx) (hy : Computes y fy) (hz : Computes z fz)
    (hp : Computes p fp) : Computes (sepC x y z p) (fun v => sepCode (fx v) (fy v) (fz v) (fp v)) :=
  np_c 9 hy (np_c 8 hx (np_c 5 (np_c 2 hx hy) (np_c 6 (np_c 2 hx hz) hp)))
private theorem nulC_c (hx : Computes x fx) (hy : Computes y fy) :
    Computes (nulC x y) (fun v => nulCode (fx v) (fy v)) :=
  np_c 9 hx (np_c 8 hy (tg_c 3 (np_c 2 hy hx)))
private theorem powC_c (hx : Computes x fx) (hy : Computes y fy) (hz : Computes z fz)
    (hw : Computes w fw) : Computes (powC x y z w) (fun v => powCode (fx v) (fy v) (fz v) (fw v)) :=
  np_c 9 hy (np_c 8 hz (np_c 4 (np_c 8 hw (np_c 4 (np_c 2 hw hz) (np_c 2 hw hx))) (np_c 2 hz hy)))
private theorem pairC_c (hx : Computes x fx) (hy : Computes y fy) (hz : Computes z fz)
    (hw : Computes w fw) : Computes (pairC x y z w) (fun v => pairCode (fx v) (fy v) (fz v) (fw v)) :=
  np_c 9 hz (np_c 8 hw (np_c 4 (np_c 7 (np_c 1 hw hx) (np_c 1 hw hy)) (np_c 2 hw hz)))
private theorem unionC_c (hx : Computes x fx) (hy : Computes y fy) (hz : Computes z fz)
    (hw : Computes w fw) :
    Computes (unionC x y z w) (fun v => unionCode (fx v) (fy v) (fz v) (fw v)) :=
  np_c 9 hy (np_c 8 hz (np_c 4 (np_c 9 hw (np_c 6 (np_c 2 hz hw) (np_c 2 hw hx))) (np_c 2 hz hy)))
private theorem regC_c (hx : Computes x fx) (hy : Computes y fy) (hz : Computes z fz) :
    Computes (regC x y z) (fun v => regCode (fx v) (fy v) (fz v)) :=
  np_c 4 (np_c 9 hy (np_c 2 hy hx))
    (np_c 9 hy (np_c 6 (np_c 2 hy hx) (np_c 8 hz (np_c 4 (np_c 2 hz hy) (tg_c 3 (np_c 2 hz hx))))))
private theorem infC_c (hx : Computes x fx) (hy : Computes y fy) (hz : Computes z fz)
    (hw : Computes w fw) : Computes (infC x y z w) (fun v => infCode (fx v) (fy v) (fz v) (fw v)) :=
  np_c 9 hy (np_c 6 (np_c 2 hx hy) (np_c 8 hz (np_c 4 (np_c 2 hz hy) (np_c 9 hw
    (np_c 6 (np_c 2 hz hw) (np_c 2 hw hy))))))

end Constructors

private theorem noImages_eval (k : Nat) :
    noImages.eval k = Part.some (encList ((List.replicate k (none : Option Nat)).map Encodable.encode)) := by
  rw [noImages, comp_eval (fun y => by
      conv_lhs => rw [← encList_decList y]
      exact listMap_eval zero_eval _) range_eval]
  simp [decList_encList, List.map_const']

private theorem analyze_c {k p : Code} {fk fp : Nat → Nat} (hk : Computes k fk) (hp : Computes p fp) :
    Computes (analyze k p) (fun v => NamedCode.encSummary
      (summarizeNamed (List.replicate (fk v) none) (fp v))) := fun v => by
  show ((p.pair (noImages.comp k)).eval v).bind (fun y => NamedCode.summarize.eval y) = _
  rw [pair_eval hp (comp_eval noImages_eval hk), Part.bind_some]
  exact NamedCode.summarize_eval _ _

private theorem listMem_any : Computes RuleCode.listMem
    (fun y => if y.unpair.2 ∈ decList y.unpair.1 then 0 else 1) := fun y => by
  conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1]
  exact RuleCode.listMem_eval _ _

private theorem distinctNames_iff (k : Nat) (l : List Nat) :
    distinctNames k l = true ↔ (∀ v ∈ l, v < k) ∧ l.Nodup := by
  simp [distinctNames, List.all_eq_true]

theorem schema_eval (k code : Nat) :
    schema.eval (Nat.pair k code) = Part.some (Encodable.encode (namedSchemaCode k code)) := by
  have hK : Computes K (fun v => v.unpair.1) := left_eval
  have hT : Computes T (fun v => v.unpair.2 % 32) := fun v => by
    rw [T, RuleCode.tagOf, comp_eval left_eval (comp_eval divMod32_eval right_eval)]; simp
  have hF : Computes F (fun v => v.unpair.2 / 32) := fun v => by
    rw [F, RuleCode.payloadOf, comp_eval right_eval (comp_eval divMod32_eval right_eval)]; simp
  have hX := comp_eval left_eval hF
  have hF2 := comp_eval right_eval hF
  have hY := comp_eval left_eval hF2
  have hZ1 := comp_eval right_eval hF2
  have hZ := comp_eval left_eval hZ1
  have hW := comp_eval right_eval hZ1
  have hW1 := comp_eval left_eval hW
  have hP := comp_eval right_eval hW
  have is_c : ∀ j, Computes (is j) (fun v => (v.unpair.2 % 32 - j) + (j - v.unpair.2 % 32)) :=
    fun j v => by rw [is, call₂_eval dist_eval hT (const_eval j)]; simp
  have one := const_eval 1
  have aP := analyze_c hK hP
  have aW := analyze_c hK hW
  have nW : Computes (names (analyze K W)) _ := comp_eval left_eval (comp_eval pred_eval aW)
  have b1 := ifZero_eval (distinct_eval hK (.cons hX (.cons hY (.cons hZ1 .nil))))
    (comp_eval succ_eval (extC_c hX hY hZ1)) zero_eval
  have b2 := ifZero_eval (distinct_eval hK (.cons hX (.cons hY (.cons hZ (.cons hW1 .nil)))))
    (ifZero_eval aP zero_eval (comp_eval succ_eval (repC_c hX hY hZ hW1 hP))) zero_eval
  have b3 := ifZero_eval (distinct_eval hK (.cons hX (.cons hY (.cons hZ .nil))))
    (ifZero_eval aW zero_eval (ifZero_eval (comp_eval listMem_any (pair_eval nW hY)) zero_eval
      (ifZero_eval (comp_eval listMem_any (pair_eval nW hZ)) zero_eval
        (comp_eval succ_eval (sepC_c hX hY hZ hW))))) zero_eval
  have b4 := ifZero_eval (distinct_eval hK (.cons hX (.cons hF2 .nil)))
    (comp_eval succ_eval (nulC_c hX hF2)) zero_eval
  have b5 := ifZero_eval (distinct_eval hK (.cons hX (.cons hY (.cons hZ (.cons hW .nil)))))
    (comp_eval succ_eval (powC_c hX hY hZ hW)) zero_eval
  have b6 := ifZero_eval (distinct_eval hK (.cons hX (.cons hZ (.cons hW .nil))))
    (ifZero_eval (distinct_eval hK (.cons hY (.cons hZ (.cons hW .nil))))
      (comp_eval succ_eval (pairC_c hX hY hZ hW)) zero_eval) zero_eval
  have b7 := ifZero_eval (distinct_eval hK (.cons hX (.cons hY (.cons hZ (.cons hW .nil)))))
    (comp_eval succ_eval (unionC_c hX hY hZ hW)) zero_eval
  have b8 := ifZero_eval (distinct_eval hK (.cons hX (.cons hY (.cons hZ1 .nil))))
    (comp_eval succ_eval (regC_c hX hY hZ1)) zero_eval
  have b9 := ifZero_eval (distinct_eval hK (.cons hX (.cons hY (.cons hZ (.cons hW .nil)))))
    (comp_eval succ_eval (infC_c hX hY hZ hW)) zero_eval
  simp only [schema, SchemaCode.X, SchemaCode.Y, SchemaCode.Z, SchemaCode.Z1, SchemaCode.W,
    SchemaCode.W1, SchemaCode.F2, SchemaCode.P, SchemaCode.ok]
  refine ((ifZero_eval (is_c 1) b1 <| ifZero_eval (is_c 2) b2 <| ifZero_eval (is_c 3) b3 <|
    ifZero_eval (is_c 4) b4 <| ifZero_eval (is_c 5) b5 <| ifZero_eval (is_c 6) b6 <|
    ifZero_eval (is_c 7) b7 <| ifZero_eval (is_c 8) b8 <| ifZero_eval (is_c 9) b9 zero_eval)
    (Nat.pair k code)).trans ?_
  clear b1 b2 b3 b4 b5 b6 b7 b8 b9 is_c one aP aW nW hK hT hF hX hF2 hY hZ1 hZ hW hW1 hP
  apply congrArg Part.some
  simp only [Nat.unpair_pair, List.map_cons, List.map_nil, namedSchemaCode]
  obtain ⟨t, ht⟩ : ∃ t, code % 32 = t := ⟨_, rfl⟩
  have tagBound : t < 32 := ht ▸ Nat.mod_lt _ (by decide)
  simp only [ht]
  interval_cases t
  all_goals simp only [Nat.reduceSub, Nat.add_zero, Nat.zero_add, ↓reduceIte,
    Nat.succ_ne_zero, OfNat.ofNat_ne_zero]
  all_goals try rfl
  all_goals try (simp only [distinctNames_iff, Bool.and_eq_true]; split_ifs <;> simp_all; done)
  · simp only [analyzePredicate]
    rcases summarizeNamed (List.replicate k none)
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (code / 32)).2).2).2).2 with _ | ⟨ns, o⟩ <;>
      simp only [distinctNames_iff] <;> split_ifs <;>
      simp_all [NamedCode.encSummary]
  · simp only [analyzePredicate]
    rcases summarizeNamed (List.replicate k none)
      (Nat.unpair (Nat.unpair (Nat.unpair (code / 32)).2).2).2 with _ | ⟨ns, o⟩ <;>
      simp only [distinctNames_iff] <;> split_ifs <;>
      simp_all [NamedCode.encSummary, decList_encList]

private theorem schema_any : Computes schema (fun y => Encodable.encode (namedSchemaCode y.unpair.1 y.unpair.2)) :=
  fun y => by
    conv_lhs => rw [← Nat.pair_unpair y]
    exact schema_eval _ _

private theorem assign_any : Computes LeafCode.decodeAssignment (fun y => encOptList
    ((decodeRawAssignment y.unpair.1 y.unpair.2.unpair.1 y.unpair.2.unpair.2).map
      (List.map Encodable.encode))) := fun y => by
  conv_lhs => rw [← Nat.pair_unpair y, ← Nat.pair_unpair y.unpair.2]
  exact LeafCode.decodeAssignment_eval _ _ _

private theorem choice_any : Computes LeafCode.choiceGoal
    (fun y => Encodable.encode (choiceGoalCode y.unpair.1 y.unpair.2)) := fun y => by
  conv_lhs => rw [← Nat.pair_unpair y]
  exact LeafCode.choiceGoal_eval _ _

private theorem decode_encode_images (l : List (Option Nat)) :
    (l.map Encodable.encode).map (fun e => if e = 0 then none else some (e - 1)) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro o _
  cases o <;> simp

theorem axiomGoal_eval (scope code : Nat) :
    axiomGoal.eval (Nat.pair scope code) = Part.some (Encodable.encode (axiomGoalCode scope code)) := by
  have hS : Computes AS (fun v => v.unpair.1) := left_eval
  have hT : Computes AT (fun v => v.unpair.2 % 32) := fun v => by
    rw [AT, RuleCode.tagOf, comp_eval left_eval (comp_eval divMod32_eval right_eval)]; simp
  have hP : Computes AP (fun v => v.unpair.2 / 32) := fun v => by
    rw [AP, RuleCode.payloadOf, comp_eval right_eval (comp_eval divMod32_eval right_eval)]; simp
  have hK := comp_eval left_eval hP
  have hC := comp_eval right_eval hP
  have hN : Computes named _ := comp_eval schema_any (pair_eval hK (comp_eval left_eval hC))
  have hA : Computes assigned _ := comp_eval assign_any (pair_eval hS (pair_eval hK
    (comp_eval right_eval hC)))
  have hL : Computes lowered _ := comp_eval NamedCode.summarize_any
    (pair_eval (comp_eval pred_eval hN) (comp_eval pred_eval hA))
  refine ((ifZero_eval (call₂_eval dist_eval hT (const_eval 1))
    (ifZero_eval hN zero_eval (ifZero_eval hA zero_eval (ifZero_eval hL zero_eval
      (comp_eval right_eval (comp_eval pred_eval hL)))))
    (ifZero_eval (call₂_eval dist_eval hT (const_eval 2)) (comp_eval choice_any (pair_eval hS hP))
      zero_eval)) (Nat.pair scope code)).trans ?_
  clear hL hA hN hC hK hP hT hS
  apply congrArg Part.some
  simp only [Nat.unpair_pair, axiomGoalCode]
  obtain ⟨t, ht⟩ : ∃ t, code % 32 = t := ⟨_, rfl⟩
  have tagBound : t < 32 := ht ▸ Nat.mod_lt _ (by decide)
  simp only [ht]
  interval_cases t
  all_goals try (simp; done)
  simp only [Nat.sub_self, Nat.add_zero, ↓reduceIte]
  rcases namedSchemaCode (Nat.unpair (code / 32)).1 (Nat.unpair (Nat.unpair (code / 32)).2).1
    with _ | nm
  · simp
  rcases decodeRawAssignment scope (Nat.unpair (code / 32)).1 (Nat.unpair (Nat.unpair (code / 32)).2).2
    with _ | imgs
  · simp [encOptList]
  simp only [Encodable.encode_some, Option.map_some, encOptList, Nat.add_sub_cancel,
    decList_encList, decode_encode_images, Encodable.encode_nat, Option.bind_some]
  rcases h : summarizeNamed imgs nm with _ | ⟨ns, o⟩ <;> simp [NamedCode.encSummary, h]

theorem axiomTest_eval (scope code goal : Nat) :
    axiomTest.eval (Nat.pair scope (Nat.pair code goal)) =
      Part.some (if checkAxiomCode scope code goal then 0 else 1) := by
  have g : Computes axiomGoal (fun y => Encodable.encode (axiomGoalCode y.unpair.1 y.unpair.2)) :=
    fun y => by
      conv_lhs => rw [← Nat.pair_unpair y]
      exact axiomGoal_eval _ _
  refine ((ifZero_eval (call₂_eval dist_eval (comp_eval g (pair_eval left_eval
    (comp_eval left_eval right_eval))) (comp_eval succ_eval (comp_eval right_eval right_eval)))
    zero_eval (const_eval 1)) (Nat.pair scope (Nat.pair code goal))).trans ?_
  apply congrArg Part.some
  simp only [Nat.unpair_pair]
  by_cases e : axiomGoalCode scope code = some goal
  · have hc : checkAxiomCode scope code goal = true := by simp [checkAxiomCode, e]
    simp [e, hc]
  · have hc : checkAxiomCode scope code goal = false := by simp [checkAxiomCode, e]
    have ne : Encodable.encode (axiomGoalCode scope code) ≠ goal + 1 := by
      intro h
      apply e
      rcases hx : axiomGoalCode scope code with _ | r
      · simp [hx] at h
      · simp [hx] at h; simp [h]
    rw [hc]
    simp only [Bool.false_eq_true, ite_false]
    split
    · omega
    · rfl

end Silmaril.Proofs.Computability.BusyBeaver.ZFC.SchemaCode
