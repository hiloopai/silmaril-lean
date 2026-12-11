module

public import Silmaril.Logic.Lem.Sugar.Sets.Defs

/-! # The two HOL4-only Cmm set operations

The formulas are from HOL4 b92a6db5, pred_setTheory.countable_def
and set_relationTheory.minimal_elements_def. A self-edge is allowed.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Cmm
open Core Sugar

inductive Op where
  | countable | minimal
  deriving DecidableEq

def Op.name : Op → String
  | .countable => "countable"
  | .minimal => "minimal_elements"

def Op.theory : Op → String
  | .countable => "pred_set"
  | .minimal => "set_relation"

def Op.key (o : Op) := ["Cmm", o.name]

abbrev elt : Ty 1 := .param 0
abbrev set := Sets.ty elt
abbrev rel := Sets.ty (elt.prod elt)

def Op.type : Op → Ty 1
  | .countable => set.arr .bool
  | .minimal => set.arr (rel.arr set)

def Op.scheme (o : Op) : Scheme := ⟨1, o.type⟩

variable {A : Type}

/-- Injection on the given subset. The codomain is all naturals. -/
def CountableOn (s : A → Bool) : Prop :=
  ∃ f : A → Nat, ∀ x y, s x = true → s y = true → f x = f y → x = y

def Minimal (s : A → Bool) (r : A × A → Bool) (x : A) : Prop :=
  s x = true ∧ ∀ y, s y = true → r (y, x) = true → x = y

def DiagonalOn (s : A → Bool) (r : A × A → Bool) : Prop :=
  ∀ x y, s x = true → s y = true → r (y, x) = true → x = y

variable {D : TypeModel} {F : Fragment} {M : Model F}

abbrev members (h : Sets.Realizes D) (δ : TyEnv 1) (a : Ty 1) :
    Val δ (Sets.ty a) ≃ (Val δ a → Bool) :=
  Equiv.cast (Sets.carrier h δ a)

def Law (h : Sets.Realizes D) (δ : TyEnv 1) : (o : Op) → Val δ o.type → Prop
  | .countable, f => ∀ s, f s = true ↔ CountableOn (members h δ elt s)
  | .minimal, f => ∀ s r x, members h δ elt (f s r) x = true ↔
      Minimal (members h δ elt s) (members h δ (elt.prod elt) r) x

/-- The ordinary definitions selected on Isabelle, with no global references. -/
def fallback (F : Fragment) : (o : Op) → Term F Fin.elim0 o.type
  | .countable => .lam (.bool true)
  | .minimal => .lam (.lam (.var 1))

variable (L : Sugar.Library M) (k : Sets.Codec M) (q : Full M)

/-- Binders in source order are s, f, x, y. The witnesses f are
arbitrary functions to the naturals. Equality on elements is Leibniz equality. -/
def countableBody : Term F Fin.elim0 Op.countable.type :=
  .lam (.app ((Domain.unbounded (.full q) (a := elt.arr .nat)).someWhere L)
    (.lam (.app (q.all elt) (.lam (.app (q.all elt) (.lam (
      lem_app% (L.binary .imp) [lem_app% (k.read (a := elt)) [.var 3, .var 1],
      lem_app% (L.binary .imp) [lem_app% (k.read (a := elt)) [.var 3, .var 0],
      lem_app% (L.binary .imp) [
        .app (L.singleton k.naturals (.app (.var 2) (.var 1))) (.app (.var 2) (.var 0)),
        .app (L.singleton (.full q) (.var 1)) (.var 0)]]])))))))

/-- Binders are s, r, x, y. Test (y,x), then compare x with y. -/
def minimalBody : Term F Fin.elim0 Op.minimal.type :=
  .lam (.lam (.app (k.write (a := elt)) (.lam (
    lem_app% (L.binary .conj) [lem_app% (k.read (a := elt)) [.var 2, .var 0],
      .app (q.all elt) (.lam (
        lem_app% (L.binary .imp) [lem_app% (k.read (a := elt)) [.var 3, .var 0],
        lem_app% (L.binary .imp) [
          lem_app% (k.read (a := elt.prod elt))
            [.var 2, lem_app% ((Data.pair elt elt).map L.data.hom) [.var 0, .var 1]],
          .app (L.singleton (.full q) (.var 1)) (.var 0)]]))]))))

def body : (o : Op) → Term F Fin.elim0 o.type
  | .countable => countableBody L k q
  | .minimal => minimalBody L k q

end Silmaril.Logic.Lem.Directives.Cmm
