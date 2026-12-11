module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Check
public import Silmaril.Logic.Lem.Library.Adapter.Defs
public meta import Lean.Elab.Command

/-! # Resuming a Lem link at a scalar divisor

A combined policy can include the scalar library through a propositional
equality of type models. The inclusion law computes a native numeral even
when projecting the transported homomorphism blocks kernel conversion.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Halving
open Core Recursion Recursion.NatMatch Elaboration

variable (w : World) (on : w.rules.isSome) (key : Input w.frag .nat)

/-- Expose the closed divisor only after the original rigidity, call
and division checks. The divisor itself need not reduce. -/
def amount : Option Nat := do
  guard (rigid key.erase)
  let q ← Ranked.call (ground key)
  let _ ← Ranked.division w on 4 q.op
  return @Term.value _ w.types _ _ w.runtime q.den Fin.elim0

theorem halve_iff : (halve w on key).isSome ↔ amount w on key = some 2 := by
  by_cases h : rigid key.erase <;> simp [halve, amount, h]
  cases Ranked.call (ground key) <;> simp; rename_i q
  cases Ranked.division w on 4 q.op <;> simp; exact ⟨congrArg some, Option.some.inj⟩

def Test := Option (PLift (@Halves _ w.types w.runtime key))

universe v

abbrev Certified {α : Type v} (x : α) := {y // x = y}

/-- Resume the exact request at the certified success of one check.
The surrounding continuation can still fail. -/
def resume {α : Type v} (x : α) (h : amount w on key = some 2) (ctx : Test w key → α)
    (e : x = ctx (halve w on key)) : Certified x :=
  ⟨ctx (some ((halve w on key).get ((halve_iff w on key).mpr h))), by simpa only [Option.some_get] using e⟩

open Library
variable {w} {D : TypeModel} {F : Fragment} {n : Nat} {a : Ty n} {h : w.types = D} {M : @Model D F}

/-- Transport only the result of the application. The symbol and its
assignment remain those used by the original compiler. -/
def primitive (i : @Pattern.Includes D _ _ (w.runtimeAt h) M) (c : F.Const ⟨n, a⟩) (δ : TyEnv n) :
    @Val n D δ a :=
  cast (congrArg (fun T => @Val n T δ a) h)
    (w.runtime ⟨n, a⟩ (@Pattern.Includes.hom D _ _ _ _ i _ c) δ)

theorem primitive_eq (i : @Pattern.Includes D _ _ (w.runtimeAt h) M) (c : F.Const ⟨n, a⟩) (δ : TyEnv n) :
    primitive i c δ = M _ c δ := by
  cases h
  let _ := w.types
  exact congrFun (congrFun (congrFun i.agrees _) c) δ

variable {base : TypeModel} {hd : w.types = Scalar.types base}

def method (i : Library.Adapter.Imports base w hd) (δ : TyEnv 0) : Nat → Nat :=
  primitive (a := .arr Scalar.numeral .nat) i (Sum.inl (Scalar.Sym.external (.fromNumeral .nat))) δ

theorem method_eq (i : Library.Adapter.Imports base w hd) (δ : TyEnv 0) : method i δ = id :=
  primitive_eq (a := .arr Scalar.numeral .nat) i (Sum.inl (Scalar.Sym.external (.fromNumeral .nat))) δ

def raw (i : Library.Adapter.Imports base w hd) (δ : TyEnv 0) (n : Nat) : Nat :=
  primitive (a := Scalar.numeral) i.scalar (Scalar.Sym.numeral n) δ

theorem raw_eq (i : Library.Adapter.Imports base w hd) (δ : TyEnv 0) (n : Nat) : raw i δ n = n :=
  primitive_eq (a := Scalar.numeral) i.scalar (Scalar.Sym.numeral n) δ

/-- The conversion method and literal payload can come from different
worlds with definitionally different empty type assignments. -/
structure Use where
  world : World
  base : TypeModel
  hd : world.types = Scalar.types base
  i : Library.Adapter.Imports base world hd
  δ : TyEnv 0

def use (w : World) (r : Rules) (base : TypeModel) (hr : w.rules = some r)
    (hd : w.types = Scalar.types base) (b : Library.Adapter.BasisIn base r) (δ : TyEnv 0) : Use :=
  ⟨w, base, hd, includeThrough (w.includes hr hd) b, δ⟩

theorem two (conv pay : Use) : some (method conv.i conv.δ (raw pay.i pay.δ 2)) = some 2 := by
  rw [method_eq, raw_eq]; rfl

/-- When the method symbol reduces, its value can still be blocked at
the carrier equality in the selected basis. -/
theorem twoOn (base D : TypeModel) (h : Scalar.types base = D) (δ : TyEnv 0) (pay : Use) :
    let op := (Basis.on (Library.Adapter.model base) D).reference ⟨0, .arr Scalar.numeral .nat⟩
      ⟨Sum.inl (Scalar.Sym.external (.fromNumeral .nat)), h⟩ δ
    let convert : Nat → Nat := cast (congrArg (fun T => @Val 0 T δ (.arr Scalar.numeral .nat)) h.symm) op
    some (convert (raw pay.i pay.δ 2)) = some 2 := by
  cases h; rw [raw_eq]; rfl

open Lean in
private meta def reduce (e : Expr) : MetaM Expr := do
  let .ok v := Kernel.whnf (← getEnv) {} e | throwError "kernel reduction failed"
  return v

open Lean in
/-- Propose the primitive inclusion and type assignment seen at a combined
model application. `two` and `resume` check both against the actual divisor. -/
private meta def site (v : Expr) : MetaM Expr := do
  unless v.isAppOfArity ``Sum.rec 7 do throwError "expected a scalar operation in a combined model"
  let sym ← reduce (v.getArg! 5)
  unless sym.getAppNumArgs == 2 do throwError "expected a symbol application"
  let .proj _ 0 outer := sym.getAppFn | throwError "expected a transported inclusion"
  unless outer.isAppOfArity ``World.includes 5 do throwError "expected a world inclusion"
  let #[w, r, D, hr, hd] := outer.getAppArgs | throwError "expected a world inclusion"
  unless D.isAppOfArity ``Scalar.types 1 do throwError "expected the scalar carriers"
  let u := sym.appArg!
  unless u.isAppOfArity ``Pattern.Includes.hom 8 do throwError "expected the primitive inclusion"
  let mut basis := u.getArg! 5
  let a := u.appArg!
  if a.isAppOfArity ``Pattern.Includes.hom 8 then
    basis := mkAppN (mkConst ``includeThrough) #[D, u.getArg! 1, u.getArg! 2, a.getArg! 2,
      u.getArg! 3, u.getArg! 4, a.getArg! 4, basis, a.getArg! 5]
  return mkAppN (mkConst ``use) #[w, r, D.appArg!, hr, hd, basis, v.appArg!]

open Lean in
/-- Follow blocked recursors to the check. The reconstruction uses only
their major indices. The kernel must convert the plugged context back to
the original request, and the scalar theorem to the exact observation. -/
private meta def propose (lhs : Expr) : MetaM Expr := do
  let ty ← Meta.inferType lhs
  if lhs.hasFVar || lhs.hasMVar then throwError "expected a closed request"
  let univ ← Meta.getLevel ty
  let .succ level := univ.normalize | throwError "expected data"
  let env ← getEnv
  let mut frames := #[]
  let mut x := lhs
  for _ in [:128] do
    if x.isAppOfArity ``halve 3 then
      let #[w, on, key] := x.getAppArgs | throwError "expected halving check"
      let a ← reduce (mkApp3 (mkConst ``amount) w on key)
      unless a.isAppOfArity ``Option.some 2 do throwError "no certified division"
      let n ← reduce a.appArg!
      unless n.isApp do throwError "expected a scalar method applied to a numeral"
      let conv := n.appFn!
      let pay ← site (← reduce n.appArg!)
      let proof ←
        if conv.isAppOfArity ``Eq.rec 9 && (conv.getArg! 3).isAppOfArity ``Library.Adapter.model 1 then
          pure (mkApp5 (mkConst ``twoOn) (conv.getArg! 3).appArg! (conv.getArg! 4)
            (conv.getArg! 5) conv.appArg! pay)
        else
          pure (mkApp2 (mkConst ``two) (← site conv) pay)
      let mut body := Expr.bvar 0
      for (v, idx) in frames.reverse do
        body := mkAppN v.getAppFn (v.getAppArgs.set! idx body)
      let ctx := mkLambda `cut .default (mkApp2 (mkConst ``Test) w key) body
      let result := mkAppN (mkConst ``resume [level]) #[w, on, key, ty, lhs, proof, ctx, ← Meta.mkEqRefl lhs]
      return ShareCommon.shareCommon' result
    let v ← reduce x
    let some (.recInfo r) := env.find? (v.getAppFn.constName?.getD .anonymous)
      | throwError "request is not blocked on a halving check"
    frames := frames.push (v, r.getMajorIdx)
    x := v.getArg! r.getMajorIdx
  throwError "no halving check found"

open Lean Elab Command in
/-- Declare a checked result and equality at the original closed request.
As with `lem_batch`, submit the shared candidate directly to the kernel. -/
scoped elab "lem_halve " out:ident " := " req:term : command => do
  let id := (← getCurrNamespace) ++ out.getId
  liftTermElabM do
    let x ← Term.elabTermAndSynthesize req none
    let ty ← Meta.mkAppM ``Certified #[x]
    let result ← propose x
    addDecl (.defnDecl {
      name := id, levelParams := [], type := ty, value := result,
      hints := .regular 1, safety := .safe })

end Silmaril.Logic.Lem.Shallow.Halving
