module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Rules.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Tree.Thms
import Silmaril.Computability.BusyBeaver.ZFC.Code.Subst.Thms
import Silmaril.Computability.BusyBeaver.ZFC.Code.Scope.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Defs

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.ZFC.RuleCode

open Nat.Partrec (Code)
open Silmaril.Computability.BusyBeaver.PartrecCode
open Silmaril.Computability.BusyBeaver.ZFC
open Silmaril.Computability.BusyBeaver.ZFC.RuleCode
open Silmaril.Logic.Halting.ZFC.Certificates.Godel

private theorem const_eval (k x : Nat) : (Code.const k).eval x = Part.some k := Code.eval_const k x

private theorem p1_eval (x : Nat) : p1.eval x = Part.some x.unpair.1 := left_eval x
private theorem p2_eval (x : Nat) : p2.eval x = Part.some x.unpair.2.unpair.1 :=
  comp_eval left_eval right_eval x
private theorem p3_eval (x : Nat) : p3.eval x = Part.some x.unpair.2.unpair.2.unpair.1 :=
  comp_eval left_eval (comp_eval right_eval right_eval) x
private theorem p4_eval (x : Nat) : p4.eval x = Part.some x.unpair.2.unpair.2.unpair.2.unpair.1 :=
  comp_eval left_eval (comp_eval right_eval (comp_eval right_eval right_eval)) x
private theorem r2_eval (x : Nat) : r2.eval x = Part.some x.unpair.2.unpair.2 :=
  comp_eval right_eval right_eval x
private theorem r3_eval (x : Nat) : r3.eval x = Part.some x.unpair.2.unpair.2.unpair.2 :=
  comp_eval right_eval (comp_eval right_eval right_eval) x
private theorem r4_eval (x : Nat) : r4.eval x = Part.some x.unpair.2.unpair.2.unpair.2.unpair.2 :=
  comp_eval right_eval (comp_eval right_eval (comp_eval right_eval right_eval)) x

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

private theorem wellScoped_any (y : Nat) : ScopeCode.wellScoped.eval y =
    Part.some (if formulaWellScoped y.unpair.1 y.unpair.2 then 0 else 1) := by
  conv_lhs => rw [← Nat.pair_unpair y]
  exact ScopeCode.wellScoped_eval _ _
private theorem instantiate_any (y : Nat) : SubstCode.instantiate.eval y =
    Part.some (Encodable.encode (instantiateCode y.unpair.1 y.unpair.2.unpair.1 y.unpair.2.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← Nat.pair_unpair y.unpair.2]
  exact SubstCode.instantiate_eval _ _ _
private theorem weaken_any (y : Nat) : SubstCode.weaken.eval y =
    Part.some (Encodable.encode (weakenCode y.unpair.1 y.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair y]
  exact SubstCode.weaken_eval _ _
private theorem weakenContext_any (y : Nat) : SubstCode.weakenContext.eval y =
    Part.some (encOptList (weakenContext y.unpair.1 (decList y.unpair.2))) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.2]
  exact SubstCode.weakenContext_eval _ _

theorem listMem_eval (l : List Nat) (x : Nat) :
    listMem.eval (Nat.pair (encList l) x) = Part.some (if x ∈ l then 0 else 1) := by
  have step := fun y => ifZero_eval (call₂_eval dist_eval left_eval (comp_eval left_eval right_eval))
    (pair_eval (comp_eval left_eval right_eval) zero_eval) right_eval y
  have fold : ∀ z, (listFold _).eval z = Part.some ((decList z.unpair.1).foldl
      (fun a e => _) z.unpair.2) := fun z => by
    conv_lhs => rw [← Nat.pair_unpair z, ← encList_decList z.unpair.1]
    exact listFold_eval step _ _
  rw [listMem, comp_eval right_eval (comp_eval fold
    (pair_eval left_eval (pair_eval right_eval (const_eval 1))))]
  simp only [Nat.unpair_pair, decList_encList]
  congr 1
  suffices h : ∀ (l : List Nat) (f : Nat), (l.foldl (fun a e =>
      if (e - a.unpair.1) + (a.unpair.1 - e) = 0 then Nat.pair a.unpair.1 0 else a)
      (Nat.pair x f)) = Nat.pair x (if x ∈ l then 0 else f) by
    rw [h]; simp
  intro l
  induction l with
  | nil => intro f; simp
  | cons e l ih =>
    intro f
    simp only [List.foldl_cons, Nat.unpair_pair]
    by_cases h : e = x
    · subst h
      simp only [Nat.sub_self, Nat.add_zero, ↓reduceIte]
      rw [ih]
      simp
    · have h' : (e - x) + (x - e) ≠ 0 := by omega
      simp only [h', ite_false, ih, List.mem_cons]
      by_cases m : x ∈ l <;> simp [m, Ne.symm h]

private theorem listMem_any (y : Nat) :
    listMem.eval y = Part.some (if y.unpair.2 ∈ decList y.unpair.1 then 0 else 1) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1]
  exact (listMem_eval _ _).trans (by simp)

theorem hypothesis_eval (scope : Nat) (context : List Nat) (goal : Nat) :
    hypothesis.eval (Nat.pair scope (Nat.pair (encList context) goal)) =
      Part.some (if checkHypothesis scope context goal then 0 else 1) := by
  rw [hypothesis, ifZero_eval (comp_eval wellScoped_any (pair_eval p1_eval r2_eval))
    (comp_eval listMem_any (pair_eval p2_eval r2_eval)) (const_eval 1)]
  simp only [Nat.unpair_pair, decList_encList, checkHypothesis]
  by_cases w : formulaWellScoped scope goal <;> by_cases m : goal ∈ context <;> simp [w, m]

theorem reflexivity_eval (scope index goal : Nat) :
    reflexivity.eval (Nat.pair scope (Nat.pair index goal)) =
      Part.some (if checkReflexivity scope index goal then 0 else 1) := by
  rw [reflexivity, ifZero_eval (call₂_eval sub_eval' p1_eval p2_eval) (const_eval 1)
    (ifZero_eval (call₂_eval dist_eval r2_eval (tagged_eval 2 (pair_eval p2_eval p2_eval)))
      zero_eval (const_eval 1))]
  simp only [Nat.unpair_pair, checkReflexivity]
  by_cases h : index < scope
  · by_cases e : goal = 32 * Nat.pair index index + 2
    · simp [h, e, show scope - index ≠ 0 by omega]
    · simp [h, e, show scope - index ≠ 0 by omega]
      omega
  · simp [h, show scope - index = 0 by omega]

theorem allIntro_eval (scope : Nat) (context : List Nat) (goal : Nat) :
    allIntro.eval (Nat.pair scope (Nat.pair (encList context) goal)) =
      Part.some (encOptPremise (allIntroPremise scope context goal)) := by
  have w := comp_eval weakenContext_any (pair_eval p1_eval p2_eval)
  rw [allIntro, ifZero_eval (call₂_eval dist_eval (tagOf_eval r2_eval) (const_eval 9))
    (ifZero_eval (comp_eval wellScoped_any (pair_eval p1_eval r2_eval))
      (ifZero_eval w zero_eval (comp_eval succ_eval (pair_eval (comp_eval pred_eval w)
        (payloadOf_eval r2_eval)))) zero_eval) zero_eval]
  simp only [Nat.unpair_pair, decList_encList, allIntroPremise]
  by_cases t : goal % 32 = 9
  · by_cases ws : formulaWellScoped scope goal
    · rcases weakenContext scope context with _ | l <;> simp [t, ws, encOptList, encOptPremise]
    · simp [t, ws, encOptPremise]
  · simp [t, encOptPremise]
    omega

theorem allElim_eval (scope body index goal : Nat) :
    allElim.eval (Nat.pair scope (Nat.pair body (Nat.pair index goal))) =
      Part.some (Encodable.encode (allElimPremise scope body index goal)) := by
  rw [allElim, ifZero_eval (call₂_eval dist_eval (comp_eval instantiate_any
    (pair_eval p1_eval (pair_eval p3_eval p2_eval))) (comp_eval succ_eval r3_eval))
    (comp_eval succ_eval (tagged_eval 9 p2_eval)) zero_eval]
  simp only [Nat.unpair_pair, allElimPremise]
  rcases h : instantiateCode scope index body with _ | r
  · simp
  · by_cases e : r = goal
    · subst e; simp
    · simp [e]
      omega

theorem exIntro_eval (scope index goal : Nat) :
    exIntro.eval (Nat.pair scope (Nat.pair index goal)) =
      Part.some (Encodable.encode (exIntroPremise scope index goal)) := by
  rw [exIntro, ifZero_eval (call₂_eval dist_eval (tagOf_eval r2_eval) (const_eval 10))
    (comp_eval instantiate_any (pair_eval p1_eval (pair_eval p2_eval (payloadOf_eval r2_eval))))
    zero_eval]
  simp only [Nat.unpair_pair, exIntroPremise]
  by_cases t : goal % 32 = 10
  · simp [t]
  · simp [t]
    omega

theorem exElim_eval (scope : Nat) (context : List Nat) (body goal : Nat) :
    exElim.eval (Nat.pair scope (Nat.pair (encList context) (Nat.pair body goal))) =
      Part.some (encOptTriple (exElimPremises scope context body goal)) := by
  have w := comp_eval weakenContext_any (pair_eval p1_eval p2_eval)
  have c := comp_eval weaken_any (pair_eval p1_eval r3_eval)
  rw [exElim, ifZero_eval (comp_eval wellScoped_any (pair_eval (comp_eval succ_eval p1_eval) p3_eval))
    (ifZero_eval w zero_eval (ifZero_eval c zero_eval (comp_eval succ_eval
      (pair_eval (tagged_eval 10 p3_eval) (pair_eval (comp_eval succ_eval
        (pair_eval p3_eval (comp_eval pred_eval w))) (comp_eval pred_eval c)))))) zero_eval]
  simp only [Nat.unpair_pair, decList_encList, exElimPremises]
  by_cases ws : formulaWellScoped (scope + 1) body
  · rcases weakenContext scope context with _ | l
    · simp [ws, encOptList, encOptTriple]
    · rcases weakenCode scope goal with _ | r
      · simp [ws, encOptList, encOptTriple]
      · simp [ws, encOptList, encOptTriple, encList]
  · simp [ws, encOptTriple]

theorem eqSub_eval (scope body x y goal : Nat) :
    eqSub.eval (Nat.pair scope (Nat.pair body (Nat.pair x (Nat.pair y goal)))) =
      Part.some (encOptPair (eqSubPremises scope body x y goal)) := by
  have src := comp_eval instantiate_any (pair_eval p1_eval (pair_eval p3_eval p2_eval))
  rw [eqSub, ifZero_eval (call₂_eval dist_eval (comp_eval instantiate_any
    (pair_eval p1_eval (pair_eval p4_eval p2_eval))) (comp_eval succ_eval r4_eval))
    (ifZero_eval src zero_eval (comp_eval succ_eval (pair_eval
      (tagged_eval 2 (pair_eval p3_eval p4_eval)) (comp_eval pred_eval src)))) zero_eval]
  simp only [Nat.unpair_pair, eqSubPremises]
  rcases h : instantiateCode scope y body with _ | r
  · simp [encOptPair]
  · by_cases e : r = goal
    · subst e
      rcases instantiateCode scope x body with _ | s <;> simp [encOptPair]
    · simp [e, encOptPair]
      omega

end Silmaril.Proofs.Computability.BusyBeaver.ZFC.RuleCode
