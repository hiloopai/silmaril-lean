module

public import Silmaril.Logic.Lem.Directives.Linker.Body
public import Silmaril.Logic.Lem.Core.Library.Defs
public import Silmaril.Logic.Lem.Indreln.Binders.Thms

/-! # Typed bodies of the selected, non-identical list inlines -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline
open Core Elaboration
variable {n : Nat} {F : Fragment} {a : Ty n}

abbrev Closed (F : Fragment) (a : Ty n) := Term F Fin.elim0 a

def lift {d} {Γ : Ctx n d} (b : Closed F a) : Term F Γ a :=
  Indreln.Binders.rename (fun i => i.elim0) b

abbrev binary (a : Ty n) := a.list.arr (a.list.arr a.list)
abbrev select (a : Ty n) := Ty.arr .nat (a.list.arr a.list)
abbrev splitTy (a : Ty n) := Ty.arr .nat (a.list.arr (a.list.prod a.list))
abbrev partTy (a : Ty n) := (a.arr .bool).arr (a.list.arr (a.list.prod a.list))

/-- Isabelle null l = (l = []). The equality can include a selected
dictionary. The only comparison made is against the empty list. -/
def null (lists : Hom Core.Lists.fragment F) (eq : Closed F (a.list.arr (a.list.arr .bool))) :
    Closed F (a.list.arr .bool) :=
  .lam (.app (.app (lift eq) (.var 0)) ((Core.Lists.nil a).map lists))

def reverseAppend (rev : Closed F (a.list.arr a.list)) (ap : Closed F (binary a)) :
    Closed F (binary a) :=
  .lam (.lam (.app (.app (lift ap) (.app (lift rev) (.var 1))) (.var 0)))

def splitAt (data : Hom Data.fragment F) (take drop : Closed F (select a)) :
    Closed F (splitTy a) :=
  .lam (.lam (.app (.app ((Data.pair a.list a.list).map data)
    (.app (.app (lift take) (.var 1)) (.var 0))) (.app (.app (lift drop) (.var 1)) (.var 0))))

def partition (rev : Closed F (a.list.arr a.list)) (rp : Closed F (partTy a)) :
    Closed F (partTy a) :=
  .lam (.lam (.app (.app (lift rp) (.var 1)) (.app (lift rev) (.var 0))))

/-- Exact defining clauses of the original functions at one assignment. -/
structure ReverseSteps {α : Type} (g ap : List α → List α → List α) (rev : List α → List α) :
    Prop where
  nil : ∀ ys, g [] ys = ys
  cons : ∀ x xs ys, g (x :: xs) ys = g xs (x :: ys)
  apNil : ∀ ys, ap [] ys = ys
  apCons : ∀ x xs ys, ap (x :: xs) ys = x :: ap xs ys
  reverse : ∀ xs, rev xs = g xs []

/-- A proof of the ordinary clauses *and* the typed shape of the new
body, for all type assignments. Nothing is inferred from token spelling. -/
inductive Evidence (w : Frame) : {b : Ty n} → Closed w.frag b → Closed w.frag b → Prop where
  | null {a : Ty n} (g : Closed w.frag (a.list.arr .bool)) (eq : Closed w.frag (a.list.arr (a.list.arr .bool))) :
      (letI := w.types
       w.runtime.reduct w.lists = Core.Lists.model ∧
       ∀ δ, g.value w.runtime δ [] = true ∧ (∀ x xs, g.value w.runtime δ (x :: xs) = false) ∧
         ∀ xs, eq.value w.runtime δ xs [] = true ↔ xs = []) →
      Evidence w g (null w.lists eq)
  | reverse {a : Ty n} (g ap : Closed w.frag (binary a)) (rev : Closed w.frag (a.list.arr a.list)) :
      (letI := w.types
       ∀ δ, ReverseSteps (g.value w.runtime δ) (ap.value w.runtime δ) (rev.value w.runtime δ)) →
      Evidence w g (reverseAppend rev ap)
  | split {a : Ty n} (g : Closed w.frag (splitTy a)) (take drop : Closed w.frag (select a)) :
      (letI := w.types
       w.runtime.reduct w.data = Data.model ∧ ∀ δ i xs,
         take.value w.runtime δ i xs = (g.value w.runtime δ i xs).1 ∧
         drop.value w.runtime δ i xs = (g.value w.runtime δ i xs).2) →
      Evidence w g (splitAt w.data take drop)
  | part {a : Ty n} (g rp : Closed w.frag (partTy a)) (rev : Closed w.frag (a.list.arr a.list)) :
      (letI := w.types
       ∀ δ, Function.Involutive (rev.value w.runtime δ) ∧
         ∀ p l, rp.value w.runtime δ p l = g.value w.runtime δ p (rev.value w.runtime δ l)) →
      Evidence w g (partition rev rp)

end Silmaril.Logic.Lem.Library.Lists.Inline
