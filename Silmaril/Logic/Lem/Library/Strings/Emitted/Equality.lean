module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Methods
public import Silmaril.Logic.Lem.Library.Lists.Equality.Saved.Thms
public import Silmaril.Logic.Lem.Recursion.Ranked.Inspect

/-! # Structural comparison on the entire selected operand type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted.Source

open Core Elaboration
open Numbers.Emitted (Closed)
open Library.Lists.Equality (Structural)

variable {w : World} {base : TypeModel} (b : Inputs w base)

def same? {a} (v u : Closed w.frag a) : Option (PLift (v = u)) :=
  (Directives.Linker.sameSyntaxWith w.symbolEq v.erase u.erase).map fun e => ⟨Term.erase_injective e.down⟩

def listMethod (s : Lists.Equality.Saved.Checked w) : Closed w.frag (Basic.cmpTy (.list Scalar.char)) :=
  .app (.global ⟨_,s.sym,fun _ => Scalar.char⟩) (.global (ref b Scalar.char))

abbrev Law {a} (op : Closed w.frag (Basic.cmpTy a)) :=
  @Structural (@Val _ (Scalar.types base) Fin.elim0 a) (value b op)

private theorem list_law {T} (hd : w.types = T) (s : Lists.Equality.Saved.Checked w) (on : w.rules.isSome) :
    @Structural (@Val _ T Fin.elim0 (.list Scalar.char))
      (@Term.value _ T _ _ (w.runtimeAt hd) (listMethod b s) Fin.elim0) := by
  cases hd
  exact s.structural on (fun _ => @Ty.denote _ w.types Fin.elim0 Scalar.char)
    (structural rfl b.equality)

private theorem transport {T a} (hd : w.types = T) {x y : Closed w.frag a}
    (e : @Term.value _ w.types _ _ w.runtime x Fin.elim0 = @Term.value _ w.types _ _ w.runtime y Fin.elim0) :
    @Term.value _ T _ _ (w.runtimeAt hd) x Fin.elim0 = @Term.value _ T _ _ (w.runtimeAt hd) y Fin.elim0 := by
  cases hd; exact e

def selected? {a} (op : Closed w.frag (Basic.cmpTy a)) (on : w.rules.isSome) :
    Option (PLift (Law b op)) := do
  if let some ⟨h⟩ := same? op (.global (ref b a)) then
    return ⟨by rw [h]; exact structural b.types b.equality⟩
  if t : a = .list Scalar.char then
    let s ← Lists.Equality.Saved.check? w
    let ⟨h⟩ ← same? op (t.symm ▸ listMethod b s)
    return ⟨by cases t; rw [h]; exact list_law b b.types s on⟩
  else none

/-- Accept a direct comparator or a certified first projection of the packed Eq dictionary. -/
def method? {a} (op : Closed w.frag (Basic.cmpTy a)) : Option (PLift (Law b op)) := do
  if on : w.rules.isSome then
    let q := (Recursion.Ranked.project w op on).getD ⟨op,rfl⟩
    let ⟨h⟩ ← selected? b q.val on
    return ⟨by unfold Law; rw [show value b op = value b q.val from (transport b.types q.property).symm]; exact h⟩
  else none

end Silmaril.Logic.Lem.Library.Strings.Emitted.Source
