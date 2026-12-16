module

public import Silmaril.SSA.IndexedKrishnaswami.Iter
public import Silmaril.SSA.Krishnaswami.Lex.Back.Thms

/-! # Indexed switches in Neel Krishnaswami's lexical SSA -/

@[expose] public section

namespace SSA.Indexed.Lex

variable {S : Sig} {Γ L : Ctx S} {ε : Eff} {n : Nat}

def arms {a b : S.Ty} (l : Rgn S (a :: Γ) L) (r : Rgn S (b :: Γ) L) :
    Rgn S (.sum a b :: Γ) L :=
  .case (ε := .pure) (.var .z) (l.ren Ren.wk.lift) (r.ren Ren.wk.lift)

/-- There is no primitive region abort. Evaluate the scrutinee, then apply
the source's derived abort to the resulting pure variable. -/
def cases (A : Fin n → S.Ty) (v : Tm S ε Γ (sum.fold A))
    (k : ∀ i, Rgn S (A i :: Γ) L) : Rgn S Γ L :=
  sum.switch (Q := fun a => Rgn S (a :: Γ) L)
    (fun x => .let_ x (Rgn.abort (.var .z))) Rgn.let_ Rgn.case
    (Rgn.abort (.var .z)) arms A v k

end SSA.Indexed.Lex
