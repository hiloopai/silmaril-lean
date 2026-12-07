module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Checker.Defs
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Tree.Thms
import Silmaril.Computability.BusyBeaver.ZFC.Code.Rules.Thms
import Silmaril.Computability.BusyBeaver.ZFC.Code.Scope.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Defs
import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Thms
import Mathlib.Tactic.IntervalCases

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.ZFC.CheckerCode

open Nat.Partrec (Code)
open Silmaril.Computability.BusyBeaver.PartrecCode
open Silmaril.Computability.BusyBeaver.ZFC
open Silmaril.Computability.BusyBeaver.ZFC.RuleCode
open Silmaril.Computability.BusyBeaver.ZFC.CheckerCode
open Silmaril.Logic.Halting.ZFC.Certificates.Godel

private theorem const_eval (k x : Nat) : (Code.const k).eval x = Part.some k := Code.eval_const k x

private theorem tagOf_eval {cc : Code} {c : Nat → Nat} (hc : ∀ x, cc.eval x = Part.some (c x))
    (x : Nat) : (tagOf cc).eval x = Part.some (c x % 32) := by
  rw [tagOf, comp_eval left_eval (comp_eval divMod32_eval hc)]; simp
private theorem payloadOf_eval {cc : Code} {c : Nat → Nat} (hc : ∀ x, cc.eval x = Part.some (c x))
    (x : Nat) : (payloadOf cc).eval x = Part.some (c x / 32) := by
  rw [payloadOf, comp_eval right_eval (comp_eval divMod32_eval hc)]; simp
private theorem tagged_eval (k : Nat) {cc : Code} {c : Nat → Nat}
    (hc : ∀ x, cc.eval x = Part.some (c x)) (x : Nat) :
    (tagged k cc).eval x = Part.some (32 * c x + k) := by
  rw [tagged, call₂_eval add_eval' (call₂_eval mul_eval' (const_eval 32) hc) (const_eval k)]; simp


private theorem N_eval (x : Nat) : N.eval x = Part.some x.unpair.1 := left_eval x
private theorem C_eval (x : Nat) : C.eval x = Part.some x.unpair.2.unpair.1 :=
  comp_eval left_eval right_eval x
private theorem X_eval (x : Nat) : X.eval x = Part.some x.unpair.2.unpair.2.unpair.1 :=
  comp_eval left_eval (comp_eval right_eval right_eval) x
private theorem G_eval (x : Nat) : G.eval x = Part.some x.unpair.2.unpair.2.unpair.2 :=
  comp_eval right_eval (comp_eval right_eval right_eval) x

private theorem query_eval {cn cc cx cg : Code} {n c x g : Nat → Nat}
    (hn : ∀ y, cn.eval y = Part.some (n y)) (hc : ∀ y, cc.eval y = Part.some (c y))
    (hx : ∀ y, cx.eval y = Part.some (x y)) (hg : ∀ y, cg.eval y = Part.some (g y)) (y : Nat) :
    (query cn cc cx cg).eval y = Part.some (Nat.pair (n y) (Nat.pair (c y) (Nat.pair (x y) (g y)))) :=
  pair_eval hn (pair_eval hc (pair_eval hx hg)) y

private theorem some1_eval {ca : Code} {a : Nat → Nat} (ha : ∀ y, ca.eval y = Part.some (a y))
    (y : Nat) : (some1 ca).eval y = Part.some (encList [a y] + 1) := by
  rw [some1, comp_eval succ_eval (cons_eval ha zero_eval)]; rfl
private theorem some2_eval {ca cb : Code} {a b : Nat → Nat} (ha : ∀ y, ca.eval y = Part.some (a y))
    (hb : ∀ y, cb.eval y = Part.some (b y)) (y : Nat) :
    (some2 ca cb).eval y = Part.some (encList [a y, b y] + 1) := by
  rw [some2, comp_eval succ_eval (cons_eval ha (cons_eval hb zero_eval))]; rfl
private theorem some3_eval {ca cb cc : Code} {a b c : Nat → Nat}
    (ha : ∀ y, ca.eval y = Part.some (a y)) (hb : ∀ y, cb.eval y = Part.some (b y))
    (hc : ∀ y, cc.eval y = Part.some (c y)) (y : Nat) :
    (some3 ca cb cc).eval y = Part.some (encList [a y, b y, c y] + 1) := by
  rw [some3, comp_eval succ_eval (cons_eval ha (cons_eval hb (cons_eval hc zero_eval)))]; rfl
private theorem is_eval (k : Nat) {cc : Code} {c : Nat → Nat} (hc : ∀ y, cc.eval y = Part.some (c y))
    (y : Nat) : (is k cc).eval y = Part.some ((c y - k) + (k - c y)) := by
  rw [is, call₂_eval dist_eval hc (const_eval k)]; simp

@[local simp] private theorem dist_zero (a b : Nat) : ((a - b) + (b - a) = 0) = (a = b) := by
  apply propext; omega

@[local simp] private theorem bool_zero (b : Bool) : ((if b = true then 0 else 1) = 0) = (b = true) := by
  cases b <;> simp

private theorem hyp_any (y : Nat) : hypothesis.eval y = Part.some
    (if checkHypothesis y.unpair.1 (decList y.unpair.2.unpair.1) y.unpair.2.unpair.2 then 0 else 1) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← Nat.pair_unpair y.unpair.2,
    ← encList_decList y.unpair.2.unpair.1]
  exact hypothesis_eval _ _ _
private theorem refl_any (y : Nat) : reflexivity.eval y = Part.some
    (if checkReflexivity y.unpair.1 y.unpair.2.unpair.1 y.unpair.2.unpair.2 then 0 else 1) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← Nat.pair_unpair y.unpair.2]
  exact reflexivity_eval _ _ _
private theorem allIntro_any (y : Nat) : allIntro.eval y = Part.some
    (encOptPremise (allIntroPremise y.unpair.1 (decList y.unpair.2.unpair.1) y.unpair.2.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← Nat.pair_unpair y.unpair.2,
    ← encList_decList y.unpair.2.unpair.1]
  exact allIntro_eval _ _ _
private theorem allElim_any (y : Nat) : allElim.eval y = Part.some (Encodable.encode
    (allElimPremise y.unpair.1 y.unpair.2.unpair.1 y.unpair.2.unpair.2.unpair.1
      y.unpair.2.unpair.2.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← Nat.pair_unpair y.unpair.2,
    ← Nat.pair_unpair y.unpair.2.unpair.2]
  exact allElim_eval _ _ _ _
private theorem exIntro_any (y : Nat) : exIntro.eval y = Part.some (Encodable.encode
    (exIntroPremise y.unpair.1 y.unpair.2.unpair.1 y.unpair.2.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← Nat.pair_unpair y.unpair.2]
  exact exIntro_eval _ _ _
private theorem exElim_any (y : Nat) : exElim.eval y = Part.some (encOptTriple
    (exElimPremises y.unpair.1 (decList y.unpair.2.unpair.1) y.unpair.2.unpair.2.unpair.1
      y.unpair.2.unpair.2.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← Nat.pair_unpair y.unpair.2,
    ← Nat.pair_unpair y.unpair.2.unpair.2, ← encList_decList y.unpair.2.unpair.1]
  exact exElim_eval _ _ _ _
private theorem eqSub_any (y : Nat) : eqSub.eval y = Part.some (encOptPair
    (eqSubPremises y.unpair.1 y.unpair.2.unpair.1 y.unpair.2.unpair.2.unpair.1
      y.unpair.2.unpair.2.unpair.2.unpair.1 y.unpair.2.unpair.2.unpair.2.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← Nat.pair_unpair y.unpair.2,
    ← Nat.pair_unpair y.unpair.2.unpair.2, ← Nat.pair_unpair y.unpair.2.unpair.2.unpair.2]
  exact eqSub_eval _ _ _ _ _
private theorem ws_any (y : Nat) : ScopeCode.wellScoped.eval y =
    Part.some (if formulaWellScoped y.unpair.1 y.unpair.2 then 0 else 1) := by
  conv_lhs => rw [← Nat.pair_unpair y]
  exact ScopeCode.wellScoped_eval _ _
private theorem ax_any (ax : AxiomLeafCode) (y : Nat) : ax.code.eval y = Part.some
    (if checkAxiomCode y.unpair.1 y.unpair.2.unpair.1 y.unpair.2.unpair.2 then 0 else 1) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← Nat.pair_unpair y.unpair.2]
  exact ax.eval_eq _ _ _

set_option maxHeartbeats 2000000 in
theorem step_eval (ax : AxiomLeafCode) (q : CheckQuery) :
    (step ax.code).eval (encQuery q) =
      Part.some (encOptList ((checkStep q).map (List.map encQuery))) := by
  have hT := tagOf_eval C_eval
  have hP := payloadOf_eval C_eval
  have hF1 := comp_eval left_eval hP
  have hF2 := comp_eval right_eval hP
  have hR1 := comp_eval left_eval hF2
  have hR2 := comp_eval right_eval hF2
  have hS1 := comp_eval left_eval hR2
  have hS2 := comp_eval right_eval hR2
  have hU1 := comp_eval left_eval hS2
  have hU2 := comp_eval right_eval hS2
  have hGT := tagOf_eval G_eval
  have hGP := payloadOf_eval G_eval
  have hG1 := comp_eval left_eval hGP
  have hG2 := comp_eval right_eval hGP
  have SN := comp_eval succ_eval N_eval
  have wsF1 := comp_eval ws_any (pair_eval N_eval hF1)
  have wsR1 := comp_eval ws_any (pair_eval N_eval hR1)
  have wsB := comp_eval ws_any (pair_eval SN hF1)
  have hyp := comp_eval hyp_any (pair_eval N_eval (pair_eval X_eval G_eval))
  have axe := comp_eval (ax_any ax) (pair_eval N_eval (pair_eval hP G_eval))
  have refl := comp_eval refl_any (pair_eval N_eval (pair_eval hP G_eval))
  have aI := comp_eval allIntro_any (pair_eval N_eval (pair_eval X_eval G_eval))
  have aE := comp_eval allElim_any (pair_eval N_eval (pair_eval hF1 (pair_eval hR1 G_eval)))
  have eI := comp_eval exIntro_any (pair_eval N_eval (pair_eval hF1 G_eval))
  have eE := comp_eval exElim_any (pair_eval N_eval (pair_eval X_eval (pair_eval hF1 G_eval)))
  have eS := comp_eval eqSub_any (pair_eval N_eval (pair_eval hF1 (pair_eval hR1 (pair_eval hS1 G_eval))))
  have one := const_eval 1
  have b1 := ifZero_eval hP (ifZero_eval hyp one zero_eval) zero_eval
  have b2 := ifZero_eval axe one zero_eval
  have b3 := ifZero_eval (is_eval 5 hGT) (some1_eval (query_eval N_eval hP (cons_eval hG1 X_eval) hG2))
    zero_eval
  have b4 := ifZero_eval wsF1 (some2_eval (query_eval N_eval hR1 X_eval (tagged_eval 5
    (pair_eval hF1 G_eval))) (query_eval N_eval hR2 X_eval hF1)) zero_eval
  have b5 := some1_eval (query_eval N_eval hP X_eval one)
  have b6 := ifZero_eval (is_eval 4 hGT) (some1_eval (query_eval N_eval hP (cons_eval hGP X_eval) one))
    zero_eval
  have b7 := ifZero_eval wsF1 (ifZero_eval (is_eval 1 G_eval) (some2_eval (query_eval N_eval hR1 X_eval
    (tagged_eval 4 hF1)) (query_eval N_eval hR2 X_eval hF1)) zero_eval) zero_eval
  have b8 := some1_eval (query_eval N_eval hP X_eval (tagged_eval 4 (tagged_eval 4 G_eval)))
  have b9 := ifZero_eval (is_eval 7 hGT) (some2_eval (query_eval N_eval hF1 X_eval hG1)
    (query_eval N_eval hF2 X_eval hG2)) zero_eval
  have b10 := ifZero_eval wsF1 (some1_eval (query_eval N_eval hF2 X_eval (tagged_eval 7
    (pair_eval G_eval hF1)))) zero_eval
  have b11 := ifZero_eval wsF1 (some1_eval (query_eval N_eval hF2 X_eval (tagged_eval 7
    (pair_eval hF1 G_eval)))) zero_eval
  have b12 := ifZero_eval (is_eval 8 hGT) (some1_eval (query_eval N_eval hP X_eval hG1)) zero_eval
  have b13 := ifZero_eval (is_eval 8 hGT) (some1_eval (query_eval N_eval hP X_eval hG2)) zero_eval
  have b14 := ifZero_eval wsF1 (ifZero_eval wsR1 (some3_eval
    (query_eval N_eval hS1 X_eval (tagged_eval 8 (pair_eval hF1 hR1)))
    (query_eval N_eval hU1 (cons_eval hF1 X_eval) G_eval)
    (query_eval N_eval hU2 (cons_eval hR1 X_eval) G_eval)) zero_eval) zero_eval
  have b15 := ifZero_eval (is_eval 6 hGT) (some2_eval
    (query_eval N_eval hF1 X_eval (tagged_eval 5 (pair_eval hG1 hG2)))
    (query_eval N_eval hF2 X_eval (tagged_eval 5 (pair_eval hG2 hG1)))) zero_eval
  have b16 := ifZero_eval (is_eval 5 hGT) (some1_eval (query_eval N_eval hP X_eval
    (tagged_eval 6 (pair_eval hG1 hG2)))) zero_eval
  have b17 := ifZero_eval (is_eval 5 hGT) (some1_eval (query_eval N_eval hP X_eval
    (tagged_eval 6 (pair_eval hG2 hG1)))) zero_eval
  have b18 := ifZero_eval aI zero_eval (some1_eval (query_eval SN hP
    (comp_eval left_eval (comp_eval pred_eval aI)) (comp_eval right_eval (comp_eval pred_eval aI))))
  have b19 := ifZero_eval wsB (ifZero_eval (call₂_eval sub_eval' N_eval hR1) zero_eval
    (ifZero_eval aE zero_eval (some1_eval (query_eval N_eval hR2 X_eval (comp_eval pred_eval aE)))))
    zero_eval
  have b20 := ifZero_eval (call₂_eval sub_eval' N_eval hF1) zero_eval
    (ifZero_eval eI zero_eval (some1_eval (query_eval N_eval hF2 X_eval (comp_eval pred_eval eI))))
  have b21 := ifZero_eval eE zero_eval (some2_eval
    (query_eval N_eval hR1 X_eval (comp_eval left_eval (comp_eval pred_eval eE)))
    (query_eval SN hR2 (comp_eval left_eval (comp_eval right_eval (comp_eval pred_eval eE)))
      (comp_eval right_eval (comp_eval right_eval (comp_eval pred_eval eE)))))
  have b22 := ifZero_eval refl one zero_eval
  have b23 := ifZero_eval wsB (ifZero_eval (call₂_eval sub_eval' N_eval hR1) zero_eval
    (ifZero_eval (call₂_eval sub_eval' N_eval hS1) zero_eval (ifZero_eval eS zero_eval
      (some2_eval (query_eval N_eval hU1 X_eval (comp_eval left_eval (comp_eval pred_eval eS)))
        (query_eval N_eval hU2 X_eval (comp_eval right_eval (comp_eval pred_eval eS))))))) zero_eval
  simp only [step, Silmaril.Computability.BusyBeaver.ZFC.CheckerCode.T, CheckerCode.P, CheckerCode.F1,
    CheckerCode.F2, CheckerCode.R1, CheckerCode.R2, CheckerCode.S1, CheckerCode.S2, CheckerCode.U1,
    CheckerCode.U2, CheckerCode.GT, CheckerCode.GP, CheckerCode.G1, CheckerCode.G2, inScope]
  rw [ifZero_eval (is_eval 1 hT) b1 <| ifZero_eval (is_eval 2 hT) b2 <|
    ifZero_eval (is_eval 3 hT) b3 <| ifZero_eval (is_eval 4 hT) b4 <| ifZero_eval (is_eval 5 hT) b5 <|
    ifZero_eval (is_eval 6 hT) b6 <| ifZero_eval (is_eval 7 hT) b7 <| ifZero_eval (is_eval 8 hT) b8 <|
    ifZero_eval (is_eval 9 hT) b9 <| ifZero_eval (is_eval 10 hT) b10 <|
    ifZero_eval (is_eval 11 hT) b11 <| ifZero_eval (is_eval 12 hT) b12 <|
    ifZero_eval (is_eval 13 hT) b13 <| ifZero_eval (is_eval 14 hT) b14 <|
    ifZero_eval (is_eval 15 hT) b15 <| ifZero_eval (is_eval 16 hT) b16 <|
    ifZero_eval (is_eval 17 hT) b17 <| ifZero_eval (is_eval 18 hT) b18 <|
    ifZero_eval (is_eval 19 hT) b19 <| ifZero_eval (is_eval 20 hT) b20 <|
    ifZero_eval (is_eval 21 hT) b21 <| ifZero_eval (is_eval 22 hT) b22 <|
    ifZero_eval (is_eval 23 hT) b23 zero_eval]
  clear hT hP hF1 hF2 hR1 hR2 hS1 hS2 hU1 hU2 hGT hGP hG1 hG2 SN wsF1 wsR1 wsB hyp axe refl aI aE eI eE eS one b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23
  apply congrArg Part.some
  obtain ⟨n, c, ctx, g⟩ := q
  simp only [encQuery, Nat.unpair_pair, decList_encList, checkStep]
  have tagBound : c % 32 < 32 := Nat.mod_lt _ (by decide)
  generalize c % 32 = t at tagBound ⊢
  interval_cases t
  all_goals simp only [dist_zero, bool_zero, Nat.reduceEqDiff, ↓reduceIte]
  all_goals try (split_ifs <;> simp_all [encOptList, encQuery, formulaNode, encList]; done)
  all_goals try rfl
  all_goals try (simp [encOptList, encList]; done)
  · rcases allIntroPremise n ctx g with _ | ⟨l, b⟩ <;> simp [encOptPremise, encOptList, encQuery, encList]
  · by_cases ws : formulaWellScoped (n + 1) (Nat.unpair (c / 32)).1 <;>
      by_cases lt : (Nat.unpair (Nat.unpair (c / 32)).2).1 < n
    all_goals simp only [ws, lt, Bool.false_eq_true, and_false, and_true, ite_false,
      ite_true, show n - (Nat.unpair (Nat.unpair (c / 32)).2).1 = 0 ↔ ¬ (Nat.unpair (Nat.unpair (c / 32)).2).1 < n
        by omega]
    all_goals try rfl
    rcases allElimPremise n (Nat.unpair (c / 32)).1 (Nat.unpair (Nat.unpair (c / 32)).2).1 g with _ | e <;>
      simp [encOptList, encQuery, encList]
  · by_cases lt : (Nat.unpair (c / 32)).1 < n
    · simp only [lt, ite_true, show ¬ n - (Nat.unpair (c / 32)).1 = 0 by omega, ite_false]
      rcases exIntroPremise n (Nat.unpair (c / 32)).1 g with _ | e <;>
        simp [encOptList, encQuery, encList]
    · simp [lt, show n - (Nat.unpair (c / 32)).1 = 0 by omega, encOptList]
  · rcases exElimPremises n ctx (Nat.unpair (c / 32)).1 g with _ | ⟨a, l, b⟩ <;>
      simp [encOptTriple, encOptList, encQuery, encList]
  · by_cases ws : formulaWellScoped (n + 1) (Nat.unpair (c / 32)).1 <;>
      by_cases lt1 : (Nat.unpair (Nat.unpair (c / 32)).2).1 < n <;>
      by_cases lt2 : (Nat.unpair (Nat.unpair (Nat.unpair (c / 32)).2).2).1 < n
    all_goals simp only [ws, lt1, lt2, Bool.false_eq_true, and_false, and_true,
      ite_false, ite_true,
      show n - (Nat.unpair (Nat.unpair (c / 32)).2).1 = 0 ↔ ¬ (Nat.unpair (Nat.unpair (c / 32)).2).1 < n
        by omega,
      show n - (Nat.unpair (Nat.unpair (Nat.unpair (c / 32)).2).2).1 = 0 ↔
        ¬ (Nat.unpair (Nat.unpair (Nat.unpair (c / 32)).2).2).1 < n by omega]
    all_goals try rfl
    rcases eqSubPremises n (Nat.unpair (c / 32)).1 (Nat.unpair (Nat.unpair (c / 32)).2).1
      (Nat.unpair (Nat.unpair (Nat.unpair (c / 32)).2).2).1 g with _ | ⟨a, b⟩ <;>
      simp [encOptPair, encOptList, encQuery, encList]

theorem decQuery_encQuery (q : CheckQuery) : decQuery (encQuery q) = q := by
  obtain ⟨n, c, ctx, g⟩ := q
  simp [decQuery, encQuery]

theorem encQuery_decQuery (x : Nat) : encQuery (decQuery x) = x := by
  simp [decQuery, encQuery, encList_decList]

private theorem step_any (ax : AxiomLeafCode) (x : Nat) : (step ax.code).eval x =
    Part.some (encOptList ((checkStep (decQuery x)).map (List.map encQuery))) := by
  conv_lhs => rw [← encQuery_decQuery x]
  exact step_eval ax _

private def kids (x : Nat) : List Nat := ((checkStep (decQuery x)).getD []).map encQuery

private def comb (x : Nat) (rs : List Nat) : Nat :=
  if (checkStep (decQuery x)).isSome ∧ rs.length = (kids x).length ∧ ∀ r ∈ rs, r = 1 then 1 else 0

private def F (x : Nat) : Nat := if checkQuery (decQuery x) then 1 else 0

private theorem F_eq (x : Nat) : F x = comb x ((kids x).map F) := by
  unfold F comb kids
  rw [checkQuery_step]
  rcases checkStep (decQuery x) with _ | ps
  · simp
  · have key : (∀ r ∈ (ps.map encQuery).map (fun x => if checkQuery (decQuery x) = true then 1 else 0),
        r = 1) ↔ ps.all checkQuery = true := by
      simp only [List.map_map, List.forall_mem_map, Function.comp_apply, decQuery_encQuery,
        List.all_eq_true]
      exact forall₂_congr fun p _ => by cases checkQuery p <;> simp
    simp only [Option.any_some, Option.isSome_some, Option.getD_some, List.length_map, true_and]
    by_cases h : ps.all checkQuery = true
    · have k := key.2 h
      simp only [h, ↓reduceIte]
      split
      · rfl
      · contradiction
    · have k := mt key.1 h
      split
      · contradiction
      · simp

private theorem kids_lt (x c : Nat) (member : c ∈ kids x) :
    (decQuery c).2.1 < (decQuery x).2.1 := by
  simp only [kids, List.mem_map] at member
  obtain ⟨child, hc, rfl⟩ := member
  rw [decQuery_encQuery]
  exact checkStep_lt _ _ hc

private theorem expand_eval (ax : AxiomLeafCode) (x : Nat) (w : List Nat) :
    (expand ax.code).eval (Nat.pair x (encList w)) = Part.some (encList (treeExpand kids x w)) := by
  have s := comp_eval (step_any ax) left_eval
  have rest := cons_eval (comp_eval succ_eval (call₂_eval add_eval' left_eval left_eval)) right_eval
  have double : ∀ y, (call₂ add Code.id Code.id).eval y = Part.some (2 * y) := fun y => by
    rw [call₂_eval add_eval' Code.eval_id Code.eval_id]; simp; omega
  have predS : ∀ y, (pred.comp ((step ax.code).comp Code.left)).eval y = Part.some
      (encList (((checkStep (decQuery y.unpair.1)).getD []).map encQuery)) := fun y => by
    rw [comp_eval pred_eval s]
    rcases checkStep (decQuery y.unpair.1) with _ | ps <;> simp [encOptList, encList]
  have mapAny : ∀ z, (listMap (call₂ add Code.id Code.id)).eval z =
      Part.some (encList ((decList z).map (2 * ·))) := fun z => by
    conv_lhs => rw [← encList_decList z]
    exact listMap_eval double _
  have mapped := comp_eval mapAny predS
  have app : ∀ y, listAppend.eval y = Part.some (encList (decList y.unpair.1 ++ decList y.unpair.2)) :=
    fun y => by
      conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1, ← encList_decList y.unpair.2]
      exact listAppend_eval _ _
  rw [expand, ifZero_eval s rest (comp_eval app (pair_eval mapped rest))]
  simp only [Nat.unpair_pair, treeExpand, kids]
  have hrest : Nat.pair (x + x + 1) (encList w) + 1 = encList ((2 * x + 1) :: w) := by
    simp [encList, two_mul]
  rw [hrest]
  rcases checkStep (decQuery x) with _ | ps
  · simp [encOptList]
  · simp [encOptList, decList_encList]

private theorem combine_eval (ax : AxiomLeafCode) (x : Nat) (v : List Nat) :
    (combine ax.code).eval (Nat.pair x (encList v)) =
      Part.some (encList (treeCombine kids comb x v)) := by
  have s := comp_eval (step_any ax) left_eval
  have len : ∀ y, listLength.eval y = Part.some (decList y).length := fun y => by
    have := listLength_eval (decList y)
    rwa [encList_decList] at this
  have k := ifZero_eval s zero_eval (comp_eval len (comp_eval pred_eval s))
  have pre : ∀ y, prefixOnes.eval y = Part.some (if y.unpair.2 ≤ (decList y.unpair.1).length ∧
      ∀ e ∈ (decList y.unpair.1).take y.unpair.2, e = 1 then 1 else 0) := fun y => by
    conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1]
    exact prefixOnes_eval _ _
  have drop : ∀ y, listDrop.eval y = Part.some (encList ((decList y.unpair.1).drop y.unpair.2)) :=
    fun y => by
      conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1]
      exact listDrop_eval _ _
  rw [combine, cons_eval (ifZero_eval s zero_eval (comp_eval pre (pair_eval right_eval k)))
    (comp_eval drop (pair_eval right_eval k))]
  simp only [Nat.unpair_pair, decList_encList, treeCombine, comb, kids, List.length_map]
  rcases checkStep (decQuery x) with _ | ps
  · simp [encOptList, encList]
  · simp only [Option.map_some, encOptList, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
      decList_encList, List.length_map, Option.getD_some, Option.isSome_some, true_and,
      List.length_reverse, List.length_take, List.mem_reverse, encList]
    congr 2
    by_cases h : ps.length ≤ v.length
    · simp [h]
    · simp [h]

theorem checker_eval (ax : AxiomLeafCode) (q : CheckQuery) :
    (checker ax.code).eval (encQuery q) = Part.some (if checkQuery q then 1 else 0) := by
  rw [checker, treeRec_eval (m := fun x => (decQuery x).2.1) F_eq kids_lt (expand_eval ax)
    (combine_eval ax)]
  simp [F, decQuery_encQuery]

private theorem checker_any (ax : AxiomLeafCode) (x : Nat) :
    (checker ax.code).eval x = Part.some (if checkQuery (decQuery x) then 1 else 0) := by
  conv_lhs => rw [← encQuery_decQuery x]
  exact checker_eval ax _

theorem refutationTest_eval (ax : AxiomLeafCode) (code : Nat) :
    (refutationTest ax.code).eval code = Part.some (if coding.check code then 0 else 1) := by
  rw [refutationTest, call₂_eval sub_eval' (const_eval 1) (comp_eval (checker_any ax)
    (pair_eval zero_eval (pair_eval Code.eval_id (pair_eval zero_eval (const_eval 1)))))]
  rw [← checkRefutationCode_eq, checkRefutationCode]
  have : decQuery (Nat.pair 0 (Nat.pair code (Nat.pair 0 1))) = (0, code, [], 1) := by
    simp [decQuery, decList]
  simp only [Nat.unpair_pair, this]
  cases checkQuery (0, code, [], 1) <;> rfl

end Silmaril.Proofs.Computability.BusyBeaver.ZFC.CheckerCode
