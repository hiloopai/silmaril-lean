module

public import Silmaril.Cerberus.Bmc.BaseWitness.Thms

@[expose] public section

namespace Silmaril.Tests.Cerberus.BmcBaseWitness

open Silmaril.Cerberus.Bmc
open BaseWitness Cat Preexec PreexecCat

def p : Preexecution Bool :=
  { initialActions := [⟨41, .pos, fun _ => true, "initial write"⟩]
    actions := [⟨80, .pos, id, "guarded write"⟩, ⟨29, .pos, id, "guarded read"⟩,
                ⟨15, .pos, fun _ => true, "rmw"⟩, ⟨52, .pos, fun _ => false, "inactive other"⟩]
    po := [(80, 29)]
    asw := []
    addr := []
    data := []
    ctrl := [] }

abbrev V := Fin 5

def w : Witness 5 :=
  { kind := fun a => match a.val with
      | 0 | 1 => .store
      | 2 => .load
      | 3 => .rmw
      | _ => .other
    sameLoc := fun a b => [(0, 1), (1, 3), (2, 1), (3, 0)].contains (a.val, b.val)
    rfInv := fun r => if r == 2 then 1 else if r == 3 then 0 else 4
    clock := fun a => Int.ofNat a.val
    value := { wholeWriteUnspecified := fun _ => false
               indexedWriteUnspecified := fun _ _ => false
               readSpecified := fun _ => true
               integerRange := fun _ => none
               readEqIndexed := fun _ _ => true } }

def extra : ExtraInputs := ⟨fun _ => true, fun _ _ => false, fun _ _ _ => false⟩
def env (v : Bool) (w' : Witness 5 := w) : Env 5 := BaseWitness.toEnv p v extra w'
def refs : Name → Matrix 5 := fun _ _ _ => false

example : actionId p (2 : V) = 29 := rfl
example : checkPreexec p true w = true := by decide
example : checkPreexec p false w = true := by decide
example : (env false).baseRel .po 1 2 = true := by decide

-- Nonwrite sources are allowed by raw RF, but only an inactive read may choose
-- such a source in a checked witness. Raw inverse still tests the read kind.
def nonwrite : Witness 5 := { w with rfInv := fun r => if r == 2 then 4 else w.rfInv r }
example : checkPreexec p false nonwrite = true := by decide
example : checkPreexec p true nonwrite = false := by decide
example : (env false nonwrite).baseRel .rf 4 2 = true := by decide
example : (env false nonwrite).baseRel .rfInv 2 4 = true := by decide
example : (env false nonwrite).baseRel .rfInv 1 4 = false := by decide
example : (Expr.simple (.prim .rf)).eval (env false nonwrite) refs 4 2 = false := by decide
example : (Expr.simple (.prim .rf)).eval (env true) refs 1 2 = true := by decide
example : w.checkRead (fun a => a != 1) 2 = false := by decide

-- Location is directional input to the checker. Only testing (source, read)
-- would wrongly accept this active read. Not a claim that these facts arise in Z3.
def reversed : Witness 5 := { w with sameLoc := fun a b => w.sameLoc b a }
example : reversed.sameLoc 1 2 = true := by decide
example : reversed.checkRead (fun _ => true) 2 = false := by decide
example : (env false).baseRel .co 1 3 = true := by decide
example : (env false).baseRel .co 0 3 = false := by decide
example : ({ w with sameLoc := fun _ _ => true }).co 2 3 = false := by decide
example : (Expr.simple (.prim .co)).eval (env false) refs 1 3 = false := by decide
example : (Expr.simple (.prim .co)).eval (env true) refs 1 3 = true := by decide

def tied : Witness 5 := { w with clock := fun a => if a == 3 then 1 else w.clock a }
example : checkPreexec p true tied = false := by decide
example : checkPreexec p false tied = true := by decide
example : (env false tied).baseRel .co 1 3 = false := by decide
example : checkPreexec p false { w with clock := fun a => if a.val == 4 then 0 else w.clock a } = false :=
  by decide
example : { w with clock := fun _ => 1 }.check (fun _ => false) (· == 0) = false := by decide

-- In the specified branch the indexed equality is required. Either unspecified
-- bit takes the other branch, requiring a specified result and any integer range.
def noEq : ValueFacts 5 := { w.value with readEqIndexed := fun _ _ => false }
def unspecified : ValueFacts 5 :=
  { noEq with indexedWriteUnspecified := fun _ _ => true }
example : checkPreexec p true { w with value := noEq } = false := by decide
example : checkPreexec p true { w with value := unspecified } = true := by decide
example : checkPreexec p true { w with value := { noEq with wholeWriteUnspecified := fun _ => true } }
    = true := by decide
example : checkPreexec p true { w with value := { unspecified with integerRange := fun _ => some false } }
    = false := by decide
example : checkPreexec p true { w with value := { unspecified with readSpecified := fun _ => false } }
    = false := by decide

end Silmaril.Tests.Cerberus.BmcBaseWitness
