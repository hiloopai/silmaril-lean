module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Primrec

private theorem scopeStep_congr {code : Nat} {read other : Nat → Option Nat}
    (agree : ∀ i < code, read i = other i) : scopeStep read code = scopeStep other code := by
  by_cases zero : code = 0
  · subst code
    rfl
  · have payload : code / 32 < code := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide)
    have left := (Nat.unpair_left_le (code / 32)).trans_lt payload
    have right := (Nat.unpair_right_le (code / 32)).trans_lt payload
    simp [scopeStep, agree _ payload, agree _ left, agree _ right]

private theorem requiredScope_step (code : Nat) : requiredScope code = scopeStep requiredScope code := by
  rw [requiredScope]
  apply scopeStep_congr
  intro i hi
  simp [hi]

private def scopeFromTable (scopes : List (Option Nat)) : Option Nat :=
  scopeStep (fun i => scopes.getD i none) scopes.length

private theorem scopeFromTable_prim : Primrec scopeFromTable := by
  have tag : Primrec (fun xs : List (Option Nat) => xs.length % 32) :=
    fst.comp (tagAndPayload_prim.comp list_length)
  have payload : Primrec (fun xs : List (Option Nat) => xs.length / 32) :=
    snd.comp (tagAndPayload_prim.comp list_length)
  have fields := unpair.comp payload
  have readPayload := (list_getD none).comp Primrec.id payload
  have readLeft := (list_getD none).comp Primrec.id (fst.comp fields)
  have readRight := (list_getD none).comp Primrec.id (snd.comp fields)
  have maxBoth : Primrec (fun xs : List (Option Nat) =>
      (xs.getD (Nat.unpair (xs.length / 32)).1 none).bind fun left =>
        (xs.getD (Nat.unpair (xs.length / 32)).2 none).map (max left)) :=
    option_bind readLeft
      ((option_map (readRight.comp fst) (nat_max.comp (snd.comp fst) snd).to₂).to₂)
  unfold scopeFromTable scopeStep
  dsimp only
  exact ite (Primrec.eq.comp tag (const 1))
    (ite (Primrec.eq.comp payload (const 0)) (const (some 0)) (const none))
    (ite (PrimrecPred.or (Primrec.eq.comp tag (const 2)) (Primrec.eq.comp tag (const 3)))
      (option_some.comp (succ.comp (nat_max.comp (fst.comp fields) (snd.comp fields))))
      (ite (Primrec.eq.comp tag (const 4)) readPayload
        (ite (PrimrecPred.and (nat_le.comp (const 5) tag) (nat_le.comp tag (const 8))) maxBoth
          (ite (PrimrecPred.or (Primrec.eq.comp tag (const 9)) (Primrec.eq.comp tag (const 10)))
            ((option_map₁ Primrec.pred).comp readPayload) (const none)))))

theorem requiredScope_prim : Primrec requiredScope := by
  have recursive : Primrec₂ (fun (_ : Unit) code => requiredScope code) := by
    apply Primrec.nat_strong_rec _ ((Primrec.option_some.comp scopeFromTable_prim).comp Primrec.snd).to₂
    intro _ code
    simp only [scopeFromTable, List.length_map, List.length_range, Option.some.injEq]
    rw [requiredScope_step]
    apply scopeStep_congr
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]
  exact recursive.comp (Primrec.const ()) Primrec.id

@[local simp] private theorem name_isSome (scope index : Nat) :
    (decodeName scope index).isSome = decide (index < scope) := by
  by_cases hi : index < scope <;> simp [decodeName, hi]

@[local simp] private theorem isSome_unary {α β : Type} (f : α → β) (arg : Option α) :
    (arg.bind fun a => some (f a)).isSome = arg.isSome := by
  cases arg <;> rfl

@[local simp] private theorem isSome_binary {α β γ : Type} (f : α → β → γ)
    (left : Option α) (right : Option β) :
    (left.bind fun x => right.bind fun y => some (f x y)).isSome = (left.isSome && right.isSome) := by
  cases left <;> cases right <;> rfl

@[local simp] private theorem max_fits (scope x y : Nat) :
    decide (max x y + 1 ≤ scope) = (decide (x < scope) && decide (y < scope)) := by
  simp [max_lt_iff]

@[local simp] private theorem binary_fits (scope : Nat) (left right : Option Nat) :
    (left.bind fun x => right.map (max x)).any (fun s => decide (s ≤ scope)) =
    (left.any (fun s => decide (s ≤ scope)) && right.any (fun s => decide (s ≤ scope))) := by
  cases left <;> cases right <;> simp [Option.any, max_le_iff]

@[local simp] private theorem binder_fits (scope : Nat) (body : Option Nat) :
    (body.map Nat.pred).any (fun s => decide (s ≤ scope)) =
      body.any (fun s => decide (s ≤ scope + 1)) := by
  cases body with
  | none => rfl
  | some s =>
    have h : s - 1 ≤ scope ↔ s ≤ scope + 1 := by omega
    simp [Option.any, Nat.pred_eq_sub_one, h]

private theorem decodeFormulaFuel_scope (fuel scope code : Nat) (within : code < fuel) :
    (decodeFormulaFuel fuel scope code).isSome =
      (requiredScope code).any (fun s => decide (s ≤ scope)) := by
  induction fuel generalizing scope code with
  | zero => omega
  | succ fuel ih =>
    rw [requiredScope_step]
    by_cases zero : code = 0
    · subst code
      rfl
    have payload : code / 32 < fuel := by
      have := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide : 1 < 32)
      omega
    cases fields : Nat.unpair (code / 32) with
    | mk left right =>
      have leftWithin : left < fuel := by
        have := (Nat.unpair_left_le (code / 32)).trans_lt payload
        simpa [fields] using this
      have rightWithin : right < fuel := by
        have := (Nat.unpair_right_le (code / 32)).trans_lt payload
        simpa [fields] using this
      have readPayload := ih scope _ payload
      have readBody := ih (scope + 1) _ payload
      have readLeft := ih scope _ leftWithin
      have readRight := ih scope _ rightWithin
      have tags : code % 32 = 0 ∨ code % 32 = 1 ∨ code % 32 = 2 ∨ code % 32 = 3 ∨
          code % 32 = 4 ∨ code % 32 = 5 ∨ code % 32 = 6 ∨ code % 32 = 7 ∨
          code % 32 = 8 ∨ code % 32 = 9 ∨ code % 32 = 10 ∨ 10 < code % 32 := by omega
      rcases tags with h | h | h | h | h | h | h | h | h | h | h | h
      all_goals simp [decodeFormulaFuel, unpack, scopeStep, *]
      · cases hPayload : code / 32 with
        | zero =>
          have fits : code < 32 := by omega
          simp [fits]
        | succ p =>
          have fails : ¬ code < 32 := by omega
          simp [fails]
      · have invalid : ∀ t ≤ 10, code % 32 ≠ t := by omega
        have notBinary : ¬ code % 32 ≤ 8 := by omega
        simp [invalid _ (by decide : 1 ≤ 10), invalid _ (by decide : 2 ≤ 10),
          invalid _ (by decide : 3 ≤ 10), invalid _ (by decide : 4 ≤ 10),
          invalid _ (by decide : 9 ≤ 10), invalid _ (by decide : 10 ≤ 10), notBinary]
        split
        all_goals
          first
          | rfl
          | rename_i pairEq
            have tagEq := congrArg Prod.fst pairEq
            omega

theorem formulaWellScoped_prim : Primrec₂ formulaWellScoped := by
  have test : Primrec₂ (fun (input : Nat × Nat) need => decide (need ≤ input.1)) :=
    (Primrec.nat_le.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide.to₂
  apply (Primrec.option_casesOn (requiredScope_prim.comp Primrec.snd)
    (Primrec.const false) test).to₂.of_eq
  intro scope code
  unfold formulaWellScoped
  cases requiredScope code <;> rfl

theorem formulaWellScoped_eq (scope code : Nat) :
    formulaWellScoped scope code = (decodeFormula scope code).isSome :=
  (decodeFormulaFuel_scope (code + 1) scope code (Nat.lt_succ_self _)).symm

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
