module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Defs

/-! # Deep HOL choice terms for the equation of a recursive function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Native

/-- Apply the closed choice combinator outside its binders. The term
for the operator is unchanged, including all its resolved names. -/
def hol4Select {O : HOL4.TypeOps} {S : HOL4.Signature O} {A : HOL4.Ty O 0}
    (u : HOL4.Term S [] (.arr A A)) : HOL4.Term S [] A :=
  .app (.lam (.arr A A) (.choice (.lam A (.eq (.var .here) (.app (.var (.there .here)) (.var .here)))))) u

open HOLLight in
/-- A checked term of the common HOL object language, also used in Pure. -/
def select {S : Signature} {A : Ty} (u : Checked S [] (.arr A A)) : Checked S [] A :=
  let wf := u.typing.wf
  let test := Tm.equal A (.bvar 0) (.app (.bvar 1) (.bvar 0))
  ⟨.app (.lam (.arr A A) (.select A (.lam A test))) u.term,
    .app (.lam wf (.select wf.1 (.lam wf.1
      (.equal wf.1 (.bvar rfl wf.1) (.app (.bvar rfl wf) (.bvar rfl wf.1)))))) u.typing⟩

end Silmaril.Logic.Lem.Recursion.Native
