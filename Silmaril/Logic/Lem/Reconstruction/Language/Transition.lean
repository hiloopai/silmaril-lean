module

public import Silmaril.Logic.Lem.Reconstruction.Language.Install
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning

/-! # One source declaration at an actual cut in a Lem linker history -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {D : TypeModel}

/-- Local realization relates the chosen item to one code constructor.
The tail is a parameter so the claim's eventual symbol map is the
actual suffix. A varying-size claim has a separate history rule. -/
inductive Transition (I : Basis D) {t : Surface.Target} :
    {g u : Store} → {w v z : World} → (hd : w.types = D) → Symbols g w → Symbols u v →
    {j : Job} → Item t g j u → {js : List Job} → Code v js z → Code w (j :: js) z → Prop
  | definition {g w z k ns spec} {e : Surface.Expr} {sig : Signature} {js hd ok x} {f : Symbols g w}
      {term : Checked w ns sig.params [] Fin.elim0 e.val sig.result} {admitted fresh}
      {b : Symbols (g.add [(k, sig.scheme)]) (w.extend k sig.scheme term.term (Shape.exportKey w ns spec e sig))}
      {tail : Code _ js z}
      (a : Emission (c := rhs sig) (ns := ns) (e := e.val) x f) :
      a.Permitted → a.code = term.term → a.Realized I.inputs (w.runtimeAt hd) →
      Transition I hd f b (.definition ok x) tail (.defn sig term admitted fresh tail)
  | concrete {g w z k ns kind} {e : Surface.Expr} {js hd cl fixed x} {f : Symbols g w}
      {term : Checked w ns [] [] Fin.elim0 e.val .bool} {tail : Code w js z}
      (a : Emission (c := matrix [] ⟨[], Fin.elim0⟩) (ns := ns) (e := e.val) x f) :
      a.Permitted → a.code = term.term → a.Realized I.inputs (w.runtimeAt hd) →
      Transition I hd f f (.claim (k := k) (kind := kind) cl fixed x) tail (.claim (.concrete term) tail)
  | schema {g w z k ns kind} {e : Surface.Expr} {js hd ls ds src cl fixed x} {f : Symbols g w}
      {closes : Closes w ns e.val ls ds src}
      {term : Checked w ns ds.params ls ds.ctx src .bool} {tail : Code w js z}
      (a : Emission (c := matrix ls ds) (ns := ns) (e := src) x f) :
      a.Permitted → a.code = term.term → a.Realized I.inputs (w.runtimeAt hd) →
      Transition I hd f f (.claim (k := k) (kind := kind) cl fixed x) tail (.claim (.schema ls ds src closes term) tail)
  | install {g u w z s d p js hd} {i : CheckedInstallation w s d p} {provided}
      {x : Installed t g s d p u} {f : Symbols g w} {b : Symbols u i.world} {tail : Code i.world js z}
      (es : Plan.Emissions x.terms f) :
      x.Realized I i.extension f b es (i.world.runtimeAt (i.extension.types_eq.trans hd)) →
      Transition I hd f b (.install x) tail (.install i provided tail)

variable {I : Basis D} {t : Surface.Target} {w v z : World} {g u : Store} {hd : w.types = D}
    {f : Symbols g w} {b : Symbols u v} {j : Job} {x : Item t g j u} {js : List Job}
    {tail : Code v js z} {code : Code w (j :: js) z}

theorem Transition.types (_ : Transition I hd f b x tail code) : v.types = D :=
  tail.extension.types_eq.symm.trans (code.extension.types_eq.trans hd)

/-- The designated interpretation is read at the lexical origin of
each actual obligation. Its truth is deliberately left open. -/
def stated {v} (qs : List (Obligation v)) : Statements :=
  qs.map fun q => (q.key, q.body.sentence.holds (Lem.Development.runtime q.origin))

end Silmaril.Logic.Lem.Reconstruction.Language
