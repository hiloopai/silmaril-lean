module

import Silmaril.Logic.Lem.Pattern.Partial.Standard
meta import Silmaril.Logic.Lem.Pattern.Partial.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Nonempty original functions, lexical scopes and result-only parameters -/

namespace Silmaril.Logic.Lem.Pattern.Partial.Function.Tests
open Core Elaboration
open scoped Shallow

private def files := lem_files% ["demo.lem" => "val pick : forall 'a. list ('a * 'a) -> 'a
  let pick = function [(x,_)] -> x | (_,y) :: _ -> y end"]
private def p := (lem_prepare% .hol files.val).val
private def d := lem_link% files with p.functionRules p.types p.functionHooks
private def ref := lem_export% d.development ["Demo", "pick"]
  ⟨1, .arr (.list (.prod (.param 0) (.param 0))) (.param 0)⟩
private def pick (A : HOL.Pointed) : List (A.carrier × A.carrier) → A.carrier := lem_at% ref [A]

example (A : HOL.Pointed) (x y : A.carrier) : pick A [(x, y)] = x := by lem_rfl
example (A : HOL.Pointed) (x y : A.carrier) (z : A.carrier × A.carrier) (zs) :
    pick A ((x, y) :: z :: zs) = y := by lem_rfl
example (A : HOL.Pointed) : pick A [] = A.point := by lem_rfl
example : (linkFilesWith p.rules p.types p.hooks files.val).isOk = false := by lem_rfl

private def checkOnly (t : Surface.Target) (single : String) : Check (List Bool) := do
  let fs ← parseSources [("test.lem", single)]
  match Standard.prepare t fs with
  | .error e => .error e
  | .ok p => (linkFilesWith _ _ p.functionHooks fs).map fun b => b.claims.map Claim.run

private def shadow := "
  val pick : bool -> list bool -> bool
  let pick x = function [x] -> x | _ :: _ -> x end
  assert first : pick false [true]
  assert outer : pick true [false;false]
  assert miss : pick true []"

private def rejects := [
  "val f : list bool -> bool let f = function [] -> true | [] -> unknown end",
  "val f : list bool -> bool let f = function [x] -> x | [] -> x end",
  "val f : list bool -> bool let f = function [x;x] -> x end",
  "val f : bool * bool * bool -> bool let f = function (x,(y,z)) -> y end",
  "val f : bool -> bool * bool * bool let f = function _ -> (true,true,true) | true -> (true,(true,true)) end",
  "let bad = match true with true -> false end",
  "val f : list bool -> bool let f [x] = x",
  "let bad = let x _ = (true:bool) in false",
  "let bad = let x _ = (true:bool) in x []",
  "let bad = let x _ = (true:bool) in (x true, x [true])",
  "let bad = function _ -> [(true:bool)] | true -> [[]] end",
  "let bad = let x _ = (x:bool) in x",
  "let bad = let x _ y = (y:'a) in x",
  "let bad = let x _ = (true:unknown) in x",
  "let bad = let x _ = ((true,true,true) : bool * (bool * bool)) in x"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (checkOnly t shadow).toOption == some [true,true,false] &&
  rejects.all fun src => (parseSources [("test.lem", src)]).isOk && !(checkOnly t src).isOk

/- tests/ident_backend/basic_exprs.lem at
rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
Original declarations with reduced imports. See NOTICES/Lem/LICENSE. -/
private def basic := "open import Num
let test11 = function | [(1:nat)] -> (1:nat) end
let test24 = match [(1:nat)] with [] -> [] end
let test25 = match [(1:nat)] with [] -> [] end
let test31 = let x _ = (1:nat) in x
let test32 = let x _ x = (1:nat) in x
let test63 = let x _ : nat = (1:nat) in x"

private def numerals := "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
  val natFromNumeral : numeral -> nat
  instance (Numeral nat) let fromNumeral n = natFromNumeral n end"

private def replay (t : Surface.Target) : Option Bool := do
  let fs ← (parseSources [("num.lem", numerals), ("basic_exprs.lem", basic)]).toOption
  let .ok p := Standard.prepare t fs | none
  guard (!(linkFilesWith _ _ p.pointHooks fs).isOk)
  guard (!(linkFilesWith _ _ p.parameterHooks fs).isOk)
  let step := Partial.component p.patterns p.rules p.types
  let .ok b := linkFilesWith _ _ (p.functionOver step p.pointAdapter).hooks fs | none
  let test := fun (n : Nat) => ["Basic_exprs", "test" ++ toString n]
  let f ← Shallow.value? b (test 11) ⟨0, .arr (.list .nat) .nat⟩
  let run : List Nat → Nat := f.apply Fin.elim0
  guard (run [1] == 1 && run [] == 0 && run [2] == 0 && run [1,1] == 0)
  let bools : TyEnv 1 := fun _ => ⟨Bool, false⟩
  for n in [24, 25] do
    let empty ← Shallow.value? b (test n) ⟨1, .list (.param 0)⟩
    let xs : List Bool := empty.apply bools
    guard xs.isEmpty
  for n in [31, 63] do
    let one ← Shallow.value? b (test n) ⟨1, .arr (.param 0) .nat⟩
    let g : Bool → Nat := one.apply bools
    guard (g true == 1 && g false == 1)
  let two ← Shallow.value? b (test 32) ⟨2, .arr (.param 0) (.arr (.param 1) .nat)⟩
  let h : Bool → Nat → Nat := two.apply (fun i => if i.val == 0 then ⟨Bool, false⟩ else ⟨Nat, 0⟩)
  return h true 4 == 1

#guard [Surface.Target.hol, .isabelle].all fun t => replay t == some true

-- A single visible slot leaves the other free. Unifying the two
-- slots recovers a principal result. An infinite type has no solution.
open Linker.Constraints in
private def problem (w : World) (ns : Namespace) : Table w ns 0 [] := ⟨[], rfl, 2⟩

example (w : World) (ns : Namespace) :
    ((problem w ns).generalize [] (.var 0)).isSome = false := by lem_rfl

example (w : World) (ns : Namespace) :
    (problem w ns).generalize [(.var 0, .var 1)] (.var 0) = some ⟨1, .param 0⟩ := by lem_rfl

example (w : World) (ns : Namespace) :
    ((problem w ns).generalize [(.var 0, Linker.Constraints.sequence (.var 0))]
      (Inference.Pattern.arrow (.var 0) (.var 1))).isSome = false := by lem_rfl

-- A local refutable parameter still needs the separate parameter
-- policy. The application's argument constrains the initializer.
namespace Local

private def source := lem_files% ["local.lem" =>
  "val only : forall 'a. list 'a -> 'a
   let only xs = let f [x] = x in f xs"]
private def plan := (lem_prepare% .hol source.val).val
private def linked := lem_link% source with plan.parameterRules plan.types plan.parameterHooks
private def pickOne := lem_export% linked.development ["Local", "only"]
  ⟨1, .arr (.list (.param 0)) (.param 0)⟩
private def only (A : HOL.Pointed) : List A.carrier → A.carrier := lem_at% pickOne [A]

example (A : HOL.Pointed) (x : A.carrier) : only A [x] = x := by lem_rfl
example (A : HOL.Pointed) : only A [] = A.point := by lem_rfl
example (A : HOL.Pointed) (x y : A.carrier) (xs) : only A (x :: y :: xs) = A.point := by lem_rfl

-- Same pin, tests/backends/pats3.lem line 217 with reduced imports.
private def localFn := "open import Num
let test36 = let f [x] = x+x in f [(3:nat)]"

private def add := "
  val natAdd : nat -> nat -> nat
  class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
  instance (NumAdd nat) let (+) = natAdd end"

private def result (t : Surface.Target) (text : String) : Option Nat := do
  let fs ← (parseSources [("num.lem", numerals ++ add), ("pats3.lem", text)]).toOption
  let .ok p := Standard.prepare t fs | none
  let denied := fun {r} (h : Hooks (some r) p.types) =>
    (linkFilesWith _ _ h fs).mapError Surface.Diagnostic.message matches .error "pattern coverage unproved"
  guard (denied p.hooks && denied p.functionHooks && denied p.pointHooks)
  let .ok b := linkFilesWith _ _ p.parameterHooks fs | none
  let n ← Shallow.value? b ["Pats3", "test36"] ⟨0, .nat⟩
  return n.apply Fin.elim0

#guard [Surface.Target.hol, .isabelle].all fun t =>
  result t localFn == some 6 && result t (localFn.replace "[(3:nat)]" "[(3:nat);4]") == some 0

end Local

end Silmaril.Logic.Lem.Pattern.Partial.Function.Tests
