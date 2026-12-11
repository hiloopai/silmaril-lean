module

public import Silmaril.Logic.Lem.ToIsabelle.Tuple.Defs

/-! # The polymorphic matrices from Lem's Tuple library -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Tuple

open Core

variable {n d : Nat} {Γ : Ctx n d} {s : Scheme}

def Op.ref (o : Op s) (σ : Fin s.arity → Ty n) : Ref fragment n := ⟨s, o, σ⟩

def equal {a : Ty n} (x y : Term fragment Γ a) : Term fragment Γ .bool :=
  .app (.app (.global (Op.eq.ref fun _ => a)) x) y

/-- Parameters and locals in Lem binder order. -/
def reconstruct : Sentence fragment :=
  let Γ : Ctx 2 1 := fun _ => .prod (.param 0) (.param 1)
  let v := Term.var (F := fragment) (Γ := Γ) 0
  (equal v (.app (.app (.global (Op.pair.ref Ty.param))
    (.app (.global (Op.fst.ref Ty.param)) v)) (.app (.global (Op.snd.ref Ty.param)) v))).close

def curryUncurry : Sentence fragment :=
  let P : Ty 3 := .prod (.param 0) (.param 1)
  let Γ : Ctx 3 2 := #v[Ty.arr P (.param 2), P].get
  let f := Term.var (F := fragment) (Γ := Γ) 0
  let p := Term.var (F := fragment) (Γ := Γ) 1
  (equal (.app (.app (.global (Op.uncurry.ref Ty.param)) (.app (.global (Op.curry.ref Ty.param)) f)) p)
    (.app f p)).close

def uncurryCurry : Sentence fragment :=
  let a : Ty 3 := .param 0
  let b : Ty 3 := .param 1
  let Γ : Ctx 3 3 := #v[Ty.arr a (.arr b (.param 2)), a, b].get
  let f := Term.var (F := fragment) (Γ := Γ) 0
  let x := Term.var (F := fragment) (Γ := Γ) 1
  let y := Term.var (F := fragment) (Γ := Γ) 2
  (equal (.app (.app (.app (.global (Op.curry.ref Ty.param)) (.app (.global (Op.uncurry.ref Ty.param)) f)) x) y)
    (.app (.app f x) y)).close

inductive Law where
  | fst_snd | curry_uncurry | uncurry_curry
  deriving DecidableEq

def Law.name : Law → String
  | .fst_snd => "fst_snd"
  | .curry_uncurry => "curry_uncurry"
  | .uncurry_curry => "uncurry_curry"

def Law.native : Law → Sentence fragment
  | .fst_snd => reconstruct
  | .curry_uncurry => curryUncurry
  | .uncurry_curry => uncurryCurry

theorem Law.native_holds (x : Law) (T : TypeModel) : x.native.holds ⟨T, operations T⟩ := by
  classical
  cases x <;> intro δ ρ <;> exact decide_eq_true rfl

end Silmaril.Logic.Lem.ToIsabelle.Tuple
