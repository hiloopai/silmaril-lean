module

public import Silmaril.SSA.IndexedKrishnaswami.Defs
public import Silmaril.SSA.Krishnaswami.Ord.Syntax.Thms

/-! # Ordered values and branch-local switches in Neel Krishnaswami's ordinary SSA -/

@[expose] public section

namespace SSA.Indexed.Ord

open SSA.Ord (Val Tmr)

variable {S : Sig} {Γ J : Ctx S} {n : Nat}

def tuple (A : Fin n → S.Ty) (x : ∀ i, Val S Γ (A i)) : Val S Γ (product.fold A) :=
  product.pack .unit Val.pair A x

def inj (A : Fin n → S.Ty) (i : Fin n) (x : Val S Γ (A i)) : Val S Γ (sum.fold A) :=
  sum.tag Val.inl Val.inr A i x

def arms {a b : S.Ty} (l : Tmr S (a :: Γ) J) (r : Tmr S (b :: Γ) J) :
    Tmr S (.sum a b :: Γ) J :=
  .case (.var .z) (l.ren (Ren.id J) Ren.wk.lift) (r.ren (Ren.id J) Ren.wk.lift)

/-- Terminators have no let. A singleton binds the payload through a case
with an impossible right arm. This adds no global label or block binding. -/
def cases (A : Fin n → S.Ty) (v : Val S Γ (sum.fold A))
    (k : ∀ i, Tmr S (A i :: Γ) J) : Tmr S Γ J :=
  sum.switch (Q := fun a => Tmr S (a :: Γ) J) Tmr.abort
    (fun x l => .case (.inl x) l (.abort (.var .z))) Tmr.case
    (.abort (.var .z)) arms A v k

end SSA.Indexed.Ord
