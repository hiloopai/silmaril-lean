module

public import Silmaril.Logic.Milawa.InitialTheory.Defs
public import Silmaril.Logic.Milawa.Thms
import Init.Data.List.Lex

public section

namespace Silmaril.Milawa.InitialTheory.Proofs

variable (fallback : Interpretation)

private theorem runIf (x y z : Object) :
    interpretation fallback "IF" [x, y, z] = (if x = .nil then z else y) := rfl
private theorem runEqual (x y : Object) :
    interpretation fallback "EQUAL" [x, y] = .ofBool (decide (x = y)) := rfl
private theorem runConsp (x : Object) :
    interpretation fallback "CONSP" [x] = .ofBool x.isCons := rfl
private theorem runCons (x y : Object) :
    interpretation fallback "CONS" [x, y] = .cons x y := rfl
private theorem runCar (x : Object) :
    interpretation fallback "CAR" [x] = x.car := rfl
private theorem runCdr (x : Object) :
    interpretation fallback "CDR" [x] = x.cdr := rfl
private theorem runSymbolp (x : Object) :
    interpretation fallback "SYMBOLP" [x] = .ofBool x.isSymbol := rfl
private theorem runSymbolLess (x y : Object) :
    interpretation fallback "SYMBOL-<" [x, y] = .ofBool (x.symbolName.toList.lex y.symbolName.toList) := rfl
private theorem runNatp (x : Object) :
    interpretation fallback "NATP" [x] = .ofBool x.isNat := rfl
private theorem runLess (x y : Object) :
    interpretation fallback "<" [x, y] = .ofBool (decide (x.nfix < y.nfix)) := rfl
private theorem runPlus (x y : Object) :
    interpretation fallback "+" [x, y] = .nat (x.nfix + y.nfix) := rfl
private theorem runMinus (x y : Object) :
    interpretation fallback "-" [x, y] = .nat (x.nfix - y.nfix) := rfl
private theorem runNot (x : Object) :
    interpretation fallback "NOT" [x] = .ofBool (decide (x = .nil)) := rfl
private theorem runRank (x : Object) :
    interpretation fallback "RANK" [x] = .nat x.rank := rfl
private theorem runOrdLess (x y : Object) :
    interpretation fallback "ORD<" [x, y] = .ofBool (x.ordLess y) := rfl
private theorem runOrdp (x : Object) :
    interpretation fallback "ORDP" [x] = .ofBool x.ordp := rfl

private theorem ofBool_true (b : Bool) : Object.ofBool b = .symbol "T" ↔ b = true := by
  cases b <;> decide
private theorem ofBool_nil (b : Bool) : Object.ofBool b = .nil ↔ b = false := by
  cases b <;> decide
private theorem ofBool_inj (b c : Bool) : Object.ofBool b = .ofBool c ↔ b = c := by
  cases b <;> cases c <;> decide

attribute [local simp] runIf runEqual runConsp runCons runCar runCdr runSymbolp runSymbolLess
  runNatp runLess runPlus runMinus ofBool_true ofBool_nil ofBool_inj

attribute [local simp] Object.nfix Object.isCons Object.car Object.cdr Object.isSymbol
  Object.isNat Object.symbolName decide_eq_false_iff_not decide_eq_decide

@[local simp] private theorem car_cons (head tail : Object) :
    (Object.cons head tail).car = head := rfl
@[local simp] private theorem cdr_cons (head tail : Object) :
    (Object.cons head tail).cdr = tail := rfl

theorem literal_valid :
    ∀ f ∈ literalClauses.map Prod.snd, f.Valid (interpretation fallback) := by
  simp only [literalClauses, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro env
  all_goals simp [Formula.holds, Term.eval, Term.evalArgs, Arguments.ofList]
  all_goals try omega
  all_goals try grind
  all_goals try (solve | decide)
  all_goals try (solve | cases env "X" <;> simp [Object.nil])
  all_goals try (solve | cases env "Y" <;> simp [Object.nil])
  cases env "A" <;> simp [Object.ofBool, Nat.pos_iff_ne_zero]

theorem equation_valid :
    ∀ f ∈ equationClauses.map Prod.snd, f.Valid (interpretation fallback) := by
  simp only [equationClauses, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro env
  all_goals simp [Formula.holds, Term.eval, Term.evalArgs, Arguments.ofList,
    runNot, runRank, runOrdLess, runOrdp, -Object.car, -Object.cdr]
  · by_cases h : env "X" = Object.nil <;> simp [h, Object.ofBool]
  · cases env "X" <;> simp [Object.rank]; omega
  · cases env "X" with
    | symbol | nat => cases env "Y" <;> simp [Object.ordLess, Object.ofBool]
    | cons head tail =>
      cases env "Y" with
      | symbol | nat => simp [Object.ordLess, Object.ofBool]
      | cons head' tail' =>
        by_cases exponent : head.car = head'.car
        · by_cases coeff : head.cdr = head'.cdr <;>
            simp [Object.ordLess, exponent, coeff, Object.ofBool, Object.nil,
              -Object.car, -Object.cdr] <;> rfl
        · simp [Object.ordLess, exponent, Object.ofBool, -Object.car, -Object.cdr]; rfl
  · cases env "X" with
    | symbol | nat => simp [Object.ordp, Object.ofBool, Object.nil]
    | cons head tail =>
      cases head with
      | symbol | nat => simp [Object.ordp, Object.ofBool, Object.nil]
      | cons exponent coeff =>
        simp [Object.ordp, Object.ofBool, Object.nil]
        grind

theorem context_valid : context.Valid (interpretation fallback) := by
  constructor
  · intro f hf
    change f ∈ (literalClauses ++ equationClauses).map Prod.snd at hf
    rw [List.map_append] at hf
    rcases List.mem_append.mp hf with h | h
    · exact literal_valid fallback f h
    · exact equation_valid fallback f h
  · simp [context]

end Silmaril.Milawa.InitialTheory.Proofs
