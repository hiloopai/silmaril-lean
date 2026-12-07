module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Defs
import Init.Omega
import Mathlib.Tactic.IntervalCases

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Primrec

set_option linter.unusedTactic false in
private theorem checkStep_some_lt (query : CheckQuery) (premises : List CheckQuery)
    (step : checkStep query = some premises) : ∀ child ∈ premises, child.2.1 < query.2.1 := by
  obtain ⟨n, cert, context, goal⟩ := query
  by_cases zero : cert = 0
  · subst cert
    simp [checkStep] at step
  have payload : cert / 32 < cert := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide)
  have b1 := Nat.unpair_left_le (cert / 32)
  have b2 := Nat.unpair_right_le (cert / 32)
  have b3 := Nat.unpair_left_le (cert / 32).unpair.2
  have b4 := Nat.unpair_right_le (cert / 32).unpair.2
  have b5 := Nat.unpair_left_le (cert / 32).unpair.2.unpair.2
  have b6 := Nat.unpair_right_le (cert / 32).unpair.2.unpair.2
  have b7 := Nat.unpair_left_le (cert / 32).unpair.2.unpair.2.unpair.2
  have b8 := Nat.unpair_right_le (cert / 32).unpair.2.unpair.2.unpair.2
  have tagBound : cert % 32 < 32 := Nat.mod_lt _ (by decide)
  simp only [checkStep] at step
  generalize cert % 32 = t at step tagBound
  interval_cases t
  all_goals simp only [Nat.reduceEqDiff, ↓reduceIte] at step
  all_goals
    first
    | (simp at step; done)
    | (split_ifs at step
       first
         | (simp at step; done)
         | (cases step; simp <;> omega)
         | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp step
            simp; omega))
    | (cases step; simp; omega)
    | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp step
       simp; omega)

theorem checkStep_lt (query child : CheckQuery)
    (member : child ∈ (checkStep query).getD []) : child.2.1 < query.2.1 := by
  cases step : checkStep query with
  | none => simp [step] at member
  | some premises => exact checkStep_some_lt query premises step child (by simpa [step] using member)

theorem checkQuery_step (query : CheckQuery) :
    checkQuery query = (checkStep query).any fun premises => premises.all checkQuery := by
  rw [checkQuery]
  cases step : checkStep query with
  | none => rfl
  | some premises =>
    rw [Option.any_some, Option.any_some, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall₂_congr fun child member => ?_
    have := checkStep_lt query child (by simpa [step] using member)
    rw [dite_eq_left_iff.mpr fun h => absurd this h]

section Primitive

private abbrev Q := CheckQuery

private theorem formulaNode_prim (t : Nat) {α : Type} [Primcodable α] {h : α → Nat}
    (hh : Primrec h) : Primrec (fun a => formulaNode t (h a)) :=
  nat_add.comp (nat_mul.comp (const 32) hh) (const t)

private theorem quad {α : Type} [Primcodable α] {a b d : α → Nat} {c : α → List Nat}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Primrec (fun x => ((a x, b x, c x, d x) : CheckQuery)) :=
  ha.pair (hb.pair (hc.pair hd))

private theorem one {α : Type} [Primcodable α] {a : α → CheckQuery} (ha : Primrec a) :
    Primrec (fun x => [a x]) :=
  list_cons.comp ha (const [])

private theorem two {α : Type} [Primcodable α] {a b : α → CheckQuery} (ha : Primrec a)
    (hb : Primrec b) : Primrec (fun x => [a x, b x]) :=
  list_cons.comp ha (one hb)

private theorem three {α : Type} [Primcodable α] {a b c : α → CheckQuery} (ha : Primrec a)
    (hb : Primrec b) (hc : Primrec c) : Primrec (fun x => [a x, b x, c x]) :=
  list_cons.comp ha (two hb hc)

theorem checkStep_prim : Primrec checkStep := by
  have n : Primrec (fun q : Q => q.1) := fst
  have cert : Primrec (fun q : Q => q.2.1) := fst.comp snd
  have context : Primrec (fun q : Q => q.2.2.1) := fst.comp (snd.comp snd)
  have goal : Primrec (fun q : Q => q.2.2.2) := snd.comp (snd.comp snd)
  have tag := fst.comp (tagAndPayload_prim.comp cert)
  have payload := snd.comp (tagAndPayload_prim.comp cert)
  have goalTag := fst.comp (tagAndPayload_prim.comp goal)
  have goalPayload := snd.comp (tagAndPayload_prim.comp goal)
  have f := unpair.comp payload
  have r := unpair.comp (snd.comp f)
  have r2 := unpair.comp (snd.comp r)
  have r3 := unpair.comp (snd.comp r2)
  have g := unpair.comp goalPayload
  have f1 := fst.comp f
  have wellP := formulaWellScoped_prim.comp n f1
  have wellR := formulaWellScoped_prim.comp n (fst.comp r)
  have wellBody := formulaWellScoped_prim.comp (succ.comp n) f1
  have isTrue {h : Q → Bool} (hh : Primrec h) : PrimrecPred (fun q => h q = true) :=
    Primrec.eq.comp hh (const true)
  have tagIs (k : Nat) : PrimrecPred (fun q : Q => q.2.1 % 32 = k) := Primrec.eq.comp tag (const k)
  have goalIs (k : Nat) : PrimrecPred (fun q : Q => q.2.2.2 % 32 = k) :=
    Primrec.eq.comp goalTag (const k)
  have none' : Primrec (fun _ : Q => (none : Option (List CheckQuery))) := const none
  have leaf : Primrec (fun _ : Q => (some [] : Option (List CheckQuery))) := const (some [])
  -- branches
  have hyp := ite (PrimrecPred.and (Primrec.eq.comp payload (const 0))
    (isTrue (checkHypothesis_prim.comp (n.pair (context.pair goal))))) leaf none'
  have ax := ite (isTrue (checkAxiomCode_prim.comp (n.pair (payload.pair goal)))) leaf none'
  have impI := ite (goalIs 5) (option_some.comp (one (quad n payload
    (list_cons.comp (fst.comp g) context) (snd.comp g)))) none'
  have impE := ite (isTrue wellP) (option_some.comp (two
    (quad n (fst.comp r) context (formulaNode_prim 5 (Primrec₂.natPair.comp f1 goal)))
    (quad n (snd.comp r) context f1))) none'
  have botE := option_some.comp (one (quad n payload context (const 1)))
  have negI := ite (goalIs 4) (option_some.comp (one (quad n payload
    (list_cons.comp goalPayload context) (const 1)))) none'
  have negE := ite (PrimrecPred.and (isTrue wellP) (Primrec.eq.comp goal (const 1)))
    (option_some.comp (two (quad n (fst.comp r) context (formulaNode_prim 4 f1))
      (quad n (snd.comp r) context f1))) none'
  have dne := option_some.comp (one (quad n payload context
    (formulaNode_prim 4 (formulaNode_prim 4 goal))))
  have conjI := ite (goalIs 7) (option_some.comp (two (quad n f1 context (fst.comp g))
    (quad n (snd.comp f) context (snd.comp g)))) none'
  have conjL := ite (isTrue wellP) (option_some.comp (one (quad n (snd.comp f) context
    (formulaNode_prim 7 (Primrec₂.natPair.comp goal f1))))) none'
  have conjR := ite (isTrue wellP) (option_some.comp (one (quad n (snd.comp f) context
    (formulaNode_prim 7 (Primrec₂.natPair.comp f1 goal))))) none'
  have disjL := ite (goalIs 8) (option_some.comp (one (quad n payload context (fst.comp g)))) none'
  have disjR := ite (goalIs 8) (option_some.comp (one (quad n payload context (snd.comp g)))) none'
  have disjE := ite (PrimrecPred.and (isTrue wellP) (isTrue wellR))
    (option_some.comp (three
      (quad n (fst.comp r2) context (formulaNode_prim 8 (Primrec₂.natPair.comp f1 (fst.comp r))))
      (quad n (fst.comp r3) (list_cons.comp f1 context) goal)
      (quad n (snd.comp r3) (list_cons.comp (fst.comp r) context) goal))) none'
  have iffI := ite (goalIs 6) (option_some.comp (two
    (quad n f1 context (formulaNode_prim 5 (Primrec₂.natPair.comp (fst.comp g) (snd.comp g))))
    (quad n (snd.comp f) context
      (formulaNode_prim 5 (Primrec₂.natPair.comp (snd.comp g) (fst.comp g)))))) none'
  have iffL := ite (goalIs 5) (option_some.comp (one (quad n payload context
    (formulaNode_prim 6 (Primrec₂.natPair.comp (fst.comp g) (snd.comp g)))))) none'
  have iffR := ite (goalIs 5) (option_some.comp (one (quad n payload context
    (formulaNode_prim 6 (Primrec₂.natPair.comp (snd.comp g) (fst.comp g)))))) none'
  have allI := option_map (allIntroPremise_prim.comp (n.pair (context.pair goal)))
    (one (quad (succ.comp (n.comp fst)) (payload.comp fst) (fst.comp snd) (snd.comp snd))).to₂
  have allE := ite (PrimrecPred.and (isTrue wellBody) (nat_lt.comp (fst.comp r) n))
    (option_map (allElimPremise_prim.comp (n.pair (f1.pair ((fst.comp r).pair goal))))
      (one (quad (n.comp fst) ((snd.comp r).comp fst) (context.comp fst) snd)).to₂) none'
  have exI := ite (nat_lt.comp f1 n)
    (option_map (exIntroPremise_prim.comp (n.pair (f1.pair goal)))
      (one (quad (n.comp fst) ((snd.comp f).comp fst) (context.comp fst) snd)).to₂) none'
  have exE := option_map (exElimPremises_prim.comp (n.pair (context.pair (f1.pair goal))))
    (two (quad (n.comp fst) ((fst.comp r).comp fst) (context.comp fst) (fst.comp snd))
      (quad (succ.comp (n.comp fst)) ((snd.comp r).comp fst) (fst.comp (snd.comp snd))
        (snd.comp (snd.comp snd)))).to₂
  have eqRefl := ite (isTrue (checkReflexivity_prim.comp (n.pair (payload.pair goal)))) leaf none'
  have eqSub := ite (PrimrecPred.and (isTrue wellBody)
      (PrimrecPred.and (nat_lt.comp (fst.comp r) n) (nat_lt.comp (fst.comp r2) n)))
    (option_map (eqSubPremises_prim.comp (n.pair (f1.pair ((fst.comp r).pair
        ((fst.comp r2).pair goal)))))
      (two (quad (n.comp fst) ((fst.comp r3).comp fst) (context.comp fst) (fst.comp snd))
        (quad (n.comp fst) ((snd.comp r3).comp fst) (context.comp fst) (snd.comp snd))).to₂) none'
  exact ite (tagIs 1) hyp <| ite (tagIs 2) ax <| ite (tagIs 3) impI <| ite (tagIs 4) impE <|
    ite (tagIs 5) botE <| ite (tagIs 6) negI <| ite (tagIs 7) negE <| ite (tagIs 8) dne <|
    ite (tagIs 9) conjI <| ite (tagIs 10) conjL <| ite (tagIs 11) conjR <|
    ite (tagIs 12) disjL <| ite (tagIs 13) disjR <| ite (tagIs 14) disjE <|
    ite (tagIs 15) iffI <| ite (tagIs 16) iffL <| ite (tagIs 17) iffR <|
    ite (tagIs 18) allI <| ite (tagIs 19) allE <| ite (tagIs 20) exI <|
    ite (tagIs 21) exE <| ite (tagIs 22) eqRefl <| ite (tagIs 23) eqSub none'

theorem checkQuery_prim : Primrec checkQuery := by
  have allTrue : Primrec (fun results : List Bool => results.all id) :=
    (PrimrecPred.forall_mem_list (Primrec.eq.comp Primrec.id (const true))).decide.of_eq
      fun results => by rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  have result : Primrec₂ (fun (q : CheckQuery) (results : List Bool) =>
      some ((checkStep q).isSome && results.all id)) :=
    (option_some.comp (Primrec.and.comp (option_isSome.comp (checkStep_prim.comp fst))
      (allTrue.comp snd))).to₂
  refine nat_omega_rec' checkQuery (fst.comp snd)
    (option_getD.comp checkStep_prim (const [])) result checkStep_lt fun q => ?_
  rw [checkQuery_step q]
  cases checkStep q <;> simp [List.all_map, Function.comp_def]

theorem checkRefutationCode_prim : Primrec checkRefutationCode :=
  checkQuery_prim.comp ((const 0).pair (Primrec.id.pair ((const []).pair (const 1))))

end Primitive

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
