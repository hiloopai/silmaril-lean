module

public import Silmaril.Logic.Smt.DPLLT.Defs
public import Silmaril.Logic.Smt.Euf.Defs

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}

/-- Read a signed trail as EUF constraints using a sorted equality atom for each index. -/
def Trail.toEuf (σ : Trail atoms) (atom : atoms.Index → Euf.Atom A) : Euf.Problem A :=
  ⟨(σ.filter (fun l => l.positive)).map (fun l => atom l.atom),
   (σ.filter (fun l => !l.positive)).map (fun l => atom l.atom)⟩

end Silmaril.Logic.Smt.DPLLT
