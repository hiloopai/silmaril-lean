module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Thms
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.CheckerEffective
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Defs
import Init.Omega
import Mathlib.Tactic.IntervalCases

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Silmaril.Logic.Halting.ZFC.Certificates
open Silmaril.Logic.SetTheory.Inductive

@[local simp] private theorem node_mod (t x : Nat) : (32 * x + t) % 32 = t % 32 := by
  omega

@[local simp] private theorem node_div (t x : Nat) : (32 * x + t) / 32 = x + t / 32 := by
  omega

@[local simp] private theorem formulaNode_neg {n : Nat} (p : Formula n) :
    formulaNode 4 (encodeFormula p) = encodeFormula (Formula.neg p) := rfl

@[local simp] private theorem formulaNode_imp {n : Nat} (p q : Formula n) :
    formulaNode 5 (Nat.pair (encodeFormula p) (encodeFormula q)) = encodeFormula (Formula.imp p q) := rfl

@[local simp] private theorem formulaNode_iff {n : Nat} (p q : Formula n) :
    formulaNode 6 (Nat.pair (encodeFormula p) (encodeFormula q)) = encodeFormula (Formula.iff p q) := rfl

@[local simp] private theorem formulaNode_conj {n : Nat} (p q : Formula n) :
    formulaNode 7 (Nat.pair (encodeFormula p) (encodeFormula q)) = encodeFormula (Formula.conj p q) := rfl

@[local simp] private theorem formulaNode_disj {n : Nat} (p q : Formula n) :
    formulaNode 8 (Nat.pair (encodeFormula p) (encodeFormula q)) = encodeFormula (Formula.disj p q) := rfl

@[local simp] private theorem any_leaf (b : Bool) :
    Option.any (fun premises => premises.all checkQuery)
      (if b = true then some [] else none) = b := by
  cases b <;> rfl

@[local simp] private theorem isSome_bind2 {α β γ : Type} (x : Option α) (y : Option β)
    (f : α → β → γ) : (x.bind fun a => y.bind fun b => some (f a b)).isSome = (x.isSome && y.isSome) := by
  cases x <;> cases y <;> rfl

@[local simp] private theorem isSome_bind3 {α β γ δ : Type} (x : Option α) (y : Option β)
    (z : Option γ) (f : α → β → γ → δ) :
    (x.bind fun a => y.bind fun b => z.bind fun c => some (f a b c)).isSome =
      (x.isSome && (y.isSome && z.isSome)) := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem bot_code (n : Nat) : encodeFormula (Formula.bot : Formula n) = 1 := rfl

@[local simp] private theorem any_one (q : CheckQuery) :
    Option.any (fun premises => premises.all checkQuery) (some [q]) = checkQuery q := by simp

@[local simp] private theorem any_two (q r : CheckQuery) :
    Option.any (fun premises => premises.all checkQuery) (some [q, r]) =
      (checkQuery q && checkQuery r) := by simp

@[local simp] private theorem any_three (q r s : CheckQuery) :
    Option.any (fun premises => premises.all checkQuery) (some [q, r, s]) =
      (checkQuery q && (checkQuery r && checkQuery s)) := by simp

private theorem checkQuery_fuel (fuel : Nat) : ∀ {n code : Nat} (Γ : List (Formula n)) (goal : Formula n),
    code < fuel → checkQuery (n, code, Γ.map encodeFormula, encodeFormula goal) =
      ((decodeCertificateFuel fuel n code).bind fun c => check c Γ goal).isSome := by
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro n code Γ goal within
    rw [checkQuery_step]
    by_cases zero : code = 0
    · subst code
      simp [checkStep, decodeCertificateFuel, unpack]
    have payload : code / 32 < fuel := by
      have := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide : 1 < 32)
      omega
    have tagBound : code % 32 < 32 := Nat.mod_lt _ (by decide)
    simp only [checkStep, decodeCertificateFuel, unpack]
    generalize code % 32 = t at tagBound ⊢
    generalize code / 32 = P at payload ⊢
    have f1 : P.unpair.1 < fuel := (Nat.unpair_left_le P).trans_lt payload
    have f2 : P.unpair.2 < fuel := (Nat.unpair_right_le P).trans_lt payload
    have r1 : P.unpair.2.unpair.1 < fuel := (Nat.unpair_left_le _).trans_lt f2
    have r2 : P.unpair.2.unpair.2 < fuel := (Nat.unpair_right_le _).trans_lt f2
    have s1 : P.unpair.2.unpair.2.unpair.1 < fuel := (Nat.unpair_left_le _).trans_lt r2
    have s2 : P.unpair.2.unpair.2.unpair.2 < fuel := (Nat.unpair_right_le _).trans_lt r2
    have u1 : P.unpair.2.unpair.2.unpair.2.unpair.1 < fuel := (Nat.unpair_left_le _).trans_lt s2
    have u2 : P.unpair.2.unpair.2.unpair.2.unpair.2 < fuel := (Nat.unpair_right_le _).trans_lt s2
    interval_cases t
    all_goals simp only [Nat.reduceEqDiff, ↓reduceIte, Option.any_none]
    all_goals try (simp; done)
    -- hypothesis
    · cases P with
      | zero =>
        rw [checkHypothesis_eq]
        simp
      | succ P => simp
    -- axiom
    · rw [checkAxiomCode_eq, decodeFormula_encode]
      cases decodeAxiom n P <;> simp [check]
    -- implication introduction
    · cases goal
      all_goals simp only [encodeFormula, node, node_mod, node_div, Nat.unpair_pair,
        Nat.reduceMod, Nat.reduceDiv, Nat.add_zero, Nat.reduceEqDiff, ↓reduceIte, Option.any_none,
        any_one]
      case imp p q =>
        have := ih (p :: Γ) q payload
        simp only [List.map_cons] at this
        rw [this]
        cases decodeCertificateFuel fuel n P <;> simp [check]
      all_goals cases decodeCertificateFuel fuel n P <;> simp [check]
    -- implication elimination
    · rw [formulaWellScoped_eq]
      cases hA : decodeFormula n P.unpair.1 with
      | none => simp
      | some A =>
        rw [← encodeFormula_of_decode hA]
        simp only [Option.isSome_some, ↓reduceIte, any_two, formulaNode_imp]
        rw [ih Γ (A.imp goal) r1, ih Γ A r2]
        cases decodeCertificateFuel fuel n P.unpair.2.unpair.1 <;>
          cases decodeCertificateFuel fuel n P.unpair.2.unpair.2 <;> simp [check]
    -- bottom elimination
    · rw [any_one, ← bot_code n, ih Γ .bot payload]
      cases decodeCertificateFuel fuel n P <;> simp [check]
    -- negation introduction
    · cases goal
      all_goals simp only [encodeFormula, node, node_mod, node_div,
        Nat.reduceMod, Nat.reduceDiv, Nat.add_zero, Nat.reduceEqDiff, ↓reduceIte, Option.any_none,
        any_one]
      case neg p =>
        have := ih (p :: Γ) .bot payload
        simp only [List.map_cons, bot_code] at this
        rw [this]
        cases decodeCertificateFuel fuel n P <;> simp [check]
      all_goals cases decodeCertificateFuel fuel n P <;> simp [check]
    -- negation elimination
    · rw [formulaWellScoped_eq]
      cases hA : decodeFormula n P.unpair.1 with
      | none => simp
      | some A =>
        rw [← encodeFormula_of_decode hA]
        simp only [Option.isSome_some, true_and, formulaNode_neg]
        by_cases hb : goal = Formula.bot
        · subst hb
          simp only [bot_code, ↓reduceIte, any_two]
          rw [ih Γ A.neg r1, ih Γ A r2]
          cases decodeCertificateFuel fuel n P.unpair.2.unpair.1 <;>
            cases decodeCertificateFuel fuel n P.unpair.2.unpair.2 <;> simp [check]
        · have notBot : encodeFormula goal ≠ 1 := fun h => hb (by
            rw [← bot_code n] at h
            have := congrArg (decodeFormula n) h
            simpa only [decodeFormula_encode, Option.some.injEq] using this)
          simp only [notBot, ↓reduceIte, Option.any_none]
          cases goal
          · exact absurd rfl hb
          all_goals
            cases decodeCertificateFuel fuel n P.unpair.2.unpair.1 <;>
              cases decodeCertificateFuel fuel n P.unpair.2.unpair.2 <;> simp [check]
    -- double negation elimination
    · rw [any_one, formulaNode_neg, formulaNode_neg, ih Γ goal.neg.neg payload]
      cases decodeCertificateFuel fuel n P <;> simp [check]
    -- conjunction introduction
    · cases goal
      all_goals simp only [encodeFormula, node, node_mod, node_div, Nat.unpair_pair,
        Nat.reduceMod, Nat.reduceDiv, Nat.add_zero, Nat.reduceEqDiff, ↓reduceIte, Option.any_none,
        any_two]
      case conj p q =>
        rw [ih Γ p f1, ih Γ q f2]
        cases decodeCertificateFuel fuel n P.unpair.1 <;>
          cases decodeCertificateFuel fuel n P.unpair.2 <;> simp [check]
      all_goals cases decodeCertificateFuel fuel n P.unpair.1 <;>
          cases decodeCertificateFuel fuel n P.unpair.2 <;> simp [check]
    -- left conjunction elimination
    · rw [formulaWellScoped_eq]
      cases hA : decodeFormula n P.unpair.1 with
      | none => simp
      | some A =>
        rw [← encodeFormula_of_decode hA]
        simp only [Option.isSome_some, ↓reduceIte, any_one, formulaNode_conj]
        rw [ih Γ (goal.conj A) f2]
        cases decodeCertificateFuel fuel n P.unpair.2 <;> simp [check]
    -- right conjunction elimination
    · rw [formulaWellScoped_eq]
      cases hA : decodeFormula n P.unpair.1 with
      | none => simp
      | some A =>
        rw [← encodeFormula_of_decode hA]
        simp only [Option.isSome_some, ↓reduceIte, any_one, formulaNode_conj]
        rw [ih Γ (A.conj goal) f2]
        cases decodeCertificateFuel fuel n P.unpair.2 <;> simp [check]
    -- left disjunction introduction
    · cases goal
      all_goals simp only [encodeFormula, node, node_mod, node_div, Nat.unpair_pair,
        Nat.reduceMod, Nat.reduceDiv, Nat.add_zero, Nat.reduceEqDiff, ↓reduceIte, Option.any_none,
        any_one]
      case disj p q =>
        rw [ih Γ p payload]
        cases decodeCertificateFuel fuel n P <;> simp [check]
      all_goals cases decodeCertificateFuel fuel n P <;> simp [check]
    -- right disjunction introduction
    · cases goal
      all_goals simp only [encodeFormula, node, node_mod, node_div, Nat.unpair_pair,
        Nat.reduceMod, Nat.reduceDiv, Nat.add_zero, Nat.reduceEqDiff, ↓reduceIte, Option.any_none,
        any_one]
      case disj p q =>
        rw [ih Γ q payload]
        cases decodeCertificateFuel fuel n P <;> simp [check]
      all_goals cases decodeCertificateFuel fuel n P <;> simp [check]
    -- disjunction elimination
    · rw [formulaWellScoped_eq, formulaWellScoped_eq]
      cases hA : decodeFormula n P.unpair.1 with
      | none => simp
      | some A =>
        cases hB : decodeFormula n P.unpair.2.unpair.1 with
        | none => simp
        | some B =>
          rw [← encodeFormula_of_decode hA, ← encodeFormula_of_decode hB]
          simp only [Option.isSome_some, and_self, ↓reduceIte, any_three,
            formulaNode_disj]
          have left := ih (A :: Γ) goal u1
          have right := ih (B :: Γ) goal u2
          simp only [List.map_cons] at left right
          rw [ih Γ (A.disj B) s1, left, right]
          cases decodeCertificateFuel fuel n P.unpair.2.unpair.2.unpair.1 <;>
            cases decodeCertificateFuel fuel n P.unpair.2.unpair.2.unpair.2.unpair.1 <;>
            cases decodeCertificateFuel fuel n P.unpair.2.unpair.2.unpair.2.unpair.2 <;>
            simp [check]
    -- biconditional introduction
    · cases goal
      all_goals simp only [encodeFormula, node, node_mod, node_div, Nat.unpair_pair,
        Nat.reduceMod, Nat.reduceDiv, Nat.add_zero, Nat.reduceEqDiff, ↓reduceIte, Option.any_none,
        any_two]
      case iff p q =>
        rw [formulaNode_imp, formulaNode_imp, ih Γ (p.imp q) f1, ih Γ (q.imp p) f2]
        cases decodeCertificateFuel fuel n P.unpair.1 <;>
          cases decodeCertificateFuel fuel n P.unpair.2 <;> simp [check]
      all_goals cases decodeCertificateFuel fuel n P.unpair.1 <;>
          cases decodeCertificateFuel fuel n P.unpair.2 <;> simp [check]
    -- left biconditional elimination
    · cases goal
      all_goals simp only [encodeFormula, node, node_mod, node_div, Nat.unpair_pair,
        Nat.reduceMod, Nat.reduceDiv, Nat.add_zero, Nat.reduceEqDiff, ↓reduceIte, Option.any_none,
        any_one]
      case imp p q =>
        rw [formulaNode_iff, ih Γ (p.iff q) payload]
        cases decodeCertificateFuel fuel n P <;> simp [check]
      all_goals cases decodeCertificateFuel fuel n P <;> simp [check]
    -- right biconditional elimination
    · cases goal
      all_goals simp only [encodeFormula, node, node_mod, node_div, Nat.unpair_pair,
        Nat.reduceMod, Nat.reduceDiv, Nat.add_zero, Nat.reduceEqDiff, ↓reduceIte, Option.any_none,
        any_one]
      case imp q p =>
        rw [formulaNode_iff, ih Γ (p.iff q) payload]
        cases decodeCertificateFuel fuel n P <;> simp [check]
      all_goals cases decodeCertificateFuel fuel n P <;> simp [check]
    -- universal introduction
    · rw [allIntroPremise_encode]
      cases goal
      case all body =>
        simp only [Option.map_some, any_one]
        have := ih (Γ.map Formula.weaken) body payload
        rw [List.map_map] at this
        rw [this]
        cases decodeCertificateFuel fuel (n + 1) P <;> simp [check]
      all_goals cases decodeCertificateFuel fuel (n + 1) P <;> simp [check]
    -- universal elimination
    · rw [formulaWellScoped_eq]
      cases hB : decodeFormula (n + 1) P.unpair.1 with
      | none => simp
      | some B =>
        rw [← encodeFormula_of_decode hB]
        by_cases hx : P.unpair.2.unpair.1 < n
        · have premise := allElimPremise_encode B ⟨_, hx⟩ goal
          simp only at premise
          have name : decodeName n P.unpair.2.unpair.1 = some ⟨_, hx⟩ := by simp [decodeName, hx]
          simp only [Option.isSome_some, hx, and_self, ↓reduceIte, premise,
            name]
          by_cases same : B.instantiate ⟨_, hx⟩ = goal
          · simp only [same, ↓reduceIte, Option.map_some, any_one]
            rw [ih Γ B.all r2]
            cases hd : decodeCertificateFuel fuel n P.unpair.2.unpair.2 with
            | none => simp
            | some D =>
              have := allElim_check_eq Γ B ⟨_, hx⟩ goal D
              simp only [premise, same, ↓reduceIte, Option.isSome_some, Bool.true_and] at this
              simp [this]
          · simp only [same, ↓reduceIte, Option.map_none, Option.any_none]
            cases hd : decodeCertificateFuel fuel n P.unpair.2.unpair.2 with
            | none => simp
            | some D =>
              have := allElim_check_eq Γ B ⟨_, hx⟩ goal D
              simp only [premise, same, ↓reduceIte, Option.isSome_none, Bool.false_and] at this
              simp [this]
        · simp [hx, decodeName]
    -- existential introduction
    · by_cases hx : P.unpair.1 < n
      · have name : decodeName n P.unpair.1 = some ⟨_, hx⟩ := by simp [decodeName, hx]
        have premise := exIntroPremise_encode ⟨_, hx⟩ goal
        simp only at premise
        simp only [hx, ↓reduceIte, premise, name]
        cases goal
        case ex body =>
          simp only [Option.map_some, any_one]
          rw [ih Γ (body.instantiate ⟨_, hx⟩) f2]
          cases decodeCertificateFuel fuel n P.unpair.2 <;> simp [check]
        all_goals cases decodeCertificateFuel fuel n P.unpair.2 <;> simp [check]
      · simp [hx, decodeName]
    -- existential elimination
    · cases hB : decodeFormula (n + 1) P.unpair.1 with
      | none =>
        have : exElimPremises n (Γ.map encodeFormula) P.unpair.1 (encodeFormula goal) = none := by
          simp [exElimPremises, formulaWellScoped_eq, hB]
        simp [this]
      | some B =>
        rw [← encodeFormula_of_decode hB, exElimPremises_encode]
        simp only [Option.map_some, any_two]
        rw [ih Γ B.ex r1, ih (B :: Γ.map Formula.weaken) goal.weaken r2]
        cases decodeCertificateFuel fuel n P.unpair.2.unpair.1 <;>
          cases decodeCertificateFuel fuel (n + 1) P.unpair.2.unpair.2 <;> simp [check]
    -- equality reflexivity
    · rw [checkReflexivity_eq Γ goal P]
      cases decodeName n P <;> simp
    -- equality substitution
    · rw [formulaWellScoped_eq]
      cases hB : decodeFormula (n + 1) P.unpair.1 with
      | none => simp
      | some B =>
        rw [← encodeFormula_of_decode hB]
        by_cases hx : P.unpair.2.unpair.1 < n
        · by_cases hy : P.unpair.2.unpair.2.unpair.1 < n
          · have premise := eqSubPremises_encode B ⟨_, hx⟩ ⟨_, hy⟩ goal
            simp only at premise
            have nx : decodeName n P.unpair.2.unpair.1 = some ⟨_, hx⟩ := by simp [decodeName, hx]
            have ny : decodeName n P.unpair.2.unpair.2.unpair.1 = some ⟨_, hy⟩ := by
              simp [decodeName, hy]
            simp only [Option.isSome_some, hx, hy, and_self, ↓reduceIte,
              premise, nx, ny]
            by_cases same : B.instantiate ⟨_, hy⟩ = goal
            · simp only [same, ↓reduceIte, Option.map_some, any_two]
              rw [ih Γ (Formula.eq ⟨_, hx⟩ ⟨_, hy⟩) u1, ih Γ (B.instantiate ⟨_, hx⟩) u2]
              cases hd : decodeCertificateFuel fuel n P.unpair.2.unpair.2.unpair.2.unpair.1 <;>
                cases he : decodeCertificateFuel fuel n P.unpair.2.unpair.2.unpair.2.unpair.2
              all_goals simp
              rename_i D E
              have := eqSub_check_eq Γ B ⟨_, hx⟩ ⟨_, hy⟩ goal D E
              simp only [premise, same, ↓reduceIte, Option.isSome_some, Bool.true_and] at this
              simp [this]
            · simp only [same, ↓reduceIte, Option.map_none, Option.any_none]
              cases hd : decodeCertificateFuel fuel n P.unpair.2.unpair.2.unpair.2.unpair.1 <;>
                cases he : decodeCertificateFuel fuel n P.unpair.2.unpair.2.unpair.2.unpair.2
              all_goals simp
              rename_i D E
              have := eqSub_check_eq Γ B ⟨_, hx⟩ ⟨_, hy⟩ goal D E
              simp only [premise, same, ↓reduceIte, Option.isSome_none, Bool.false_and] at this
              simpa using this
          · simp [hx, hy, decodeName]
        · simp [hx, decodeName]

theorem checkQuery_decode {n : Nat} (code : Nat) (Γ : List (Formula n)) (goal : Formula n) :
    checkQuery (n, code, Γ.map encodeFormula, encodeFormula goal) =
      ((decodeCertificate n code).bind fun c => check c Γ goal).isSome :=
  checkQuery_fuel (code + 1) Γ goal (Nat.lt_succ_self code)

theorem checkRefutationCode_eq (code : Nat) : checkRefutationCode code = coding.check code := by
  have := checkQuery_decode code ([] : List (Formula 0)) .bot
  rw [List.map_nil, bot_code] at this
  rw [checkRefutationCode, this]
  rfl

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
