module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Digits.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Agreement.Selected.Digits

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Digits
open Core CrossTarget Elaboration Recursion

theorem installed {w : World} (p : Primitives w) (b : FixedBody w p.frag ty)
    (seen : p.fixedBody? = some ⟨ty,b⟩) (q : Ranked.Accumulator.Checked w (a := .list .bool) (i := Scalar.natural) b.body) :
    @Solves w.types _ (w.install p).runtime ((Term.lam b.body).map Hom.left) (.inr b.sym) :=
  Proofs.installed p b seen q

theorem extended {w v : World} (e : Extension w v) {c} (u : Solution w c) :
    @Solves v.types _ v.runtime (u.step.map e.hom) (e.hom _ c) :=
  Proofs.extended e u

theorem agree {l r : World} {c b} {types : l.types = r.types} (x : Solution l c) (y : Solution r b)
    (h : Compound.Agree types x.step y.step) : HEq (l.runtime scheme c) (r.runtime scheme b) :=
  Proofs.agree x y h

/-- Follow the actual extension chain. A candidate must be the symbol
looked up in the final world and pass the accumulator checker again. -/
def recover? {u v w : World} (c : w.frag.Const scheme) (tail : Extension v w) :
    Extension u v → Option (Solution w c)
  | .comp f g => recover? c tail g <|> recover? c (.comp g tail) f
  | .install a p on => do
    let ⟨⟨b, x⟩, found⟩ ← p.fixedBody?.attach
    if eq : b = ty then
      let x' := cast (congrArg (FixedBody a p.frag) eq) x
      have seen : p.fixedBody? = some ⟨_, x'⟩ := by cases eq; exact found
      let ⟨same⟩ ← w.symbolEq scheme (tail.hom _ (.inr x'.sym)) c
      let some q := Ranked.Accumulator.compile a on (a := .list .bool) (i := Scalar.natural) x'.body | none
      let before : Solution (a.install p) (.inr x'.sym) :=
        ⟨(Term.lam x'.body).map Hom.left, installed p x' seen q⟩
      return ⟨before.step.map tail.hom, same ▸ extended tail before⟩
    else none
  | _ => none

variable {ss : Sources}

def key : Key := ["Word", "boolListFromNatural"]

def digits? {t} (d : Standard.Linked t ss) :
    Option (Σ c : (world d).frag.Const scheme, { _q : Solution (world d) c //
      (world d).lookup key = some ⟨scheme,c⟩ }) := do
  let x ← Shallow.value? d.development key scheme
  if eq : x.key = key then
    let q ← recover? x.symbol (.id _) d.development.files.extension
    return ⟨x.symbol,q, (congrArg (world d).lookup eq.symm).trans x.found⟩
  else none

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Digits
