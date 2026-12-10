module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.PairBy
public import Silmaril.Logic.Isabelle.HOL.Native.Derivation

/-! # Extensionality for a retained HOL comparison constant -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Basic

open HOLLight Isabelle.HOL.Native
open Isabelle.Pure (Formula Sentence)
open Isabelle.Derivation (Proof)
open Institution.Metatheory (HolSig)

variable {S : HolSig} {A B : Ty} {k : Nat}

/-- A ground equation in Pure at the whole curried type. -/
def equation (h : HasType S.sig [] (.const (.user k [])) (cmpTy A)) : Sentence S :=
  ⟨.eq (cmpTy A) (.const (.eq A)) (.const (.user k [])), .const (.eq h.wf.1), h⟩

/-- `r` is in scope under the two function binders. The conclusion
compares the eta expansions, as in the rule from HOL.thy. -/
def extWith (A B : Ty) (r : Tm) : Formula :=
  let f := Tm.app (.bvar 2) (.bvar 0)
  let g := Tm.app (.bvar 1) (.bvar 0)
  .all (.arr A B) (.all (.arr A B)
    (.imp (.all A (.trueprop (.equal B f g)))
      (.trueprop ((r.app (.lam A f)).app (.lam A g)))))

/-- Pure substitution below two binders. The only premise identifies
the comparator. The pointwise hypothesis stays inside the implication. -/
def extProof (h : HasType S.sig [] (.const (.user k [])) (cmpTy (.arr A B))) :
    Proof (theory.obj S) {equation (S := S) h} [] [] (extWith A B (.const (.user k []))) :=
  let wf := h.wf.1
  let Γ := [A, Ty.arr A B, Ty.arr A B, cmpTy (.arr A B)]
  let x := HasType.bvar (sig := S.sig) (Γ := Γ) (i := 0) rfl wf.1
  let f := (HasType.bvar (i := 2) rfl wf).app x
  let g := (HasType.bvar (i := 1) rfl wf).app x
  let hole : (extWith A B (.bvar 2)).WellFormed S [cmpTy (.arr A B)] :=
    ⟨wf, wf, ⟨wf.1, HasType.equal wf.2 f g⟩,
      ((HasType.bvar rfl h.wf).app (.lam wf.1 f)).app (.lam wf.1 g)⟩
  let law : Sentence S := ⟨ext A B, (extQuote.{0} wf.1 wf.2).wf⟩
  .substEq hole (.premise (equation h) rfl) (.extra law (.inr (.ext A B)))

end Silmaril.Logic.Lem.ToIsabelle.Basic
