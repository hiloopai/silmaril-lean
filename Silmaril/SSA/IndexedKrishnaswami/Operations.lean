module

public import Silmaril.SSA.IndexedKrishnaswami.Defs

/-! # Expansion of ordered nodes in Neel Krishnaswami's native term grammars -/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {L : S.LTy} {n : Nat}

namespace Iter

/-- Strict pairs. Each operand appears once, in increasing index order. -/
def tuple (A : Fin n → S.Ty) (x : ∀ i, Tm S ε Γ (A i)) : Tm S ε Γ (product.fold A) :=
  product.pack .unit Tm.pair A x

def first {a b : S.Ty} (x : Tm S ε Γ (.prod a b)) : Tm S ε Γ a :=
  .letpair x (.var (.s .z))

def second {a b : S.Ty} (x : Tm S ε Γ (.prod a b)) : Tm S ε Γ b :=
  .letpair x (.var .z)

/-- The entire scrutinee is evaluated, even for the first projection. -/
def get (A : Fin n → S.Ty) (i : Fin n) (x : Tm S ε Γ (product.fold A)) : Tm S ε Γ (A i) :=
  product.pick first second A i x

def inj (A : Fin n → S.Ty) (i : Fin n) (x : Tm S ε Γ (A i)) : Tm S ε Γ (sum.fold A) :=
  sum.tag Tm.inl Tm.inr A i x

def arms {a b C : S.Ty} (l : Tm S ε (a :: Γ) C) (r : Tm S ε (b :: Γ) C) :
    Tm S ε (.sum a b :: Γ) C :=
  .case (.var .z) l.wk₁ r.wk₁

def cases {C : S.Ty} (A : Fin n → S.Ty) (v : Tm S ε Γ (sum.fold A))
    (k : ∀ i, Tm S ε (A i :: Γ) C) : Tm S ε Γ C :=
  sum.switch (Q := fun a => Tm S ε (a :: Γ) C) Tm.abort Tm.let_ Tm.case
    (.abort (.var .z)) arms A v k

end Iter

namespace Lab

def tuple (M : Fin n → S.LTy) (x : ∀ i, Lbl S Γ L (M i)) : Lbl S Γ L (labels.fold M) :=
  labels.pack (P := Lbl S Γ L) .top LTm.pair M x

def get (M : Fin n → S.LTy) (i : Fin n) (x : Lbl S Γ L (labels.fold M)) : Lbl S Γ L (M i) :=
  labels.pick (P := Lbl S Γ L) LTm.fst LTm.snd M i x

def arms {a b : S.Ty} (l : Reg S (a :: Γ) L) (r : Reg S (b :: Γ) L) :
    Reg S (.sum a b :: Γ) L :=
  .case (.var .z) l.wk₁ r.wk₁

def cases (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A))
    (k : ∀ i, Reg S (A i :: Γ) L) : Reg S Γ L :=
  sum.switch (Q := fun a => Reg S (a :: Γ) L) LTm.abort LTm.let_ LTm.case
    (.abort (.var .z)) arms A v k

end Lab

namespace EEC

open SSA.EEC (VTy CTy Val Cmp)
variable {Ξ : SSA.EEC.Ctx S} {Δ : SSA.EEC.Stoup S}

def tuple (A : Fin n → VTy S.Base) (x : ∀ i, Val S Ξ (A i)) : Val S Ξ (product.fold A) :=
  product.pack .unit Val.pair A x

def first {a b : VTy S.Base} (x : Val S Ξ (.prod a b)) : Val S Ξ a :=
  .letpair x (.var (.s .z))

def second {a b : VTy S.Base} (x : Val S Ξ (.prod a b)) : Val S Ξ b :=
  .letpair x (.var .z)

def get (A : Fin n → VTy S.Base) (i : Fin n) (x : Val S Ξ (product.fold A)) : Val S Ξ (A i) :=
  product.pick first second A i x

def inj (A : Fin n → VTy S.Base) (i : Fin n) (x : Val S Ξ (A i)) : Val S Ξ (sum.fold A) :=
  sum.tag Val.inl Val.inr A i x

def varms {a b C : VTy S.Base} (l : Val S (a :: Ξ) C) (r : Val S (b :: Ξ) C) :
    Val S (.sum a b :: Ξ) C :=
  .case (.var .z) l.wk₁ r.wk₁

def vcases {C : VTy S.Base} (A : Fin n → VTy S.Base) (v : Val S Ξ (sum.fold A))
    (k : ∀ i, Val S (A i :: Ξ) C) : Val S Ξ C :=
  sum.switch (Q := fun a => Val S (a :: Ξ) C) Val.abort Val.let_ Val.case
    (.abort (.var .z)) varms A v k

def carms {a b : VTy S.Base} {C : SSA.EEC.CTy S.Base}
    (l : Cmp S (a :: Ξ) Δ C) (r : Cmp S (b :: Ξ) Δ C) : Cmp S (.sum a b :: Ξ) Δ C :=
  .case (.var .z) l.wk₁ r.wk₁

def ccases {C : SSA.EEC.CTy S.Base} (A : Fin n → VTy S.Base) (v : Val S Ξ (sum.fold A))
    (k : ∀ i, Cmp S (A i :: Ξ) Δ C) : Cmp S Ξ Δ C :=
  sum.switch (Q := fun a => Cmp S (a :: Ξ) Δ C) Cmp.abort Cmp.let_ Cmp.case
    (.abort (.var .z)) carms A v k

/-- Additive tupling shares the same stoup among alternatives. -/
def record (P : Fin n → SSA.EEC.CTy S.Base) (x : ∀ i, Cmp S Ξ Δ (P i)) :
    Cmp S Ξ Δ (withs.fold P) :=
  withs.pack .top Cmp.pair P x

def proj (P : Fin n → SSA.EEC.CTy S.Base) (i : Fin n) (x : Cmp S Ξ Δ (withs.fold P)) :
    Cmp S Ξ Δ (P i) :=
  withs.pick Cmp.fst Cmp.snd P i x

def inject (P : Fin n → SSA.EEC.CTy S.Base) (i : Fin n) (x : Cmp S Ξ Δ (P i)) :
    Cmp S Ξ Δ (oplus.fold P) :=
  oplus.tag Cmp.inl Cmp.inr P i x

/-- Each branch rebinds the stoup, leaving the value context unchanged. -/
def matchSum {C : SSA.EEC.CTy S.Base} (P : Fin n → SSA.EEC.CTy S.Base)
    (t : Cmp S Ξ Δ (oplus.fold P)) (k : ∀ i, Cmp S Ξ (some (P i)) C) : Cmp S Ξ Δ C :=
  oplus.switch (Q := fun a => Cmp S Ξ (some a) C) Cmp.absurd Cmp.slet Cmp.match_
    (.absurd .stoup) (fun x y => .match_ .stoup x y) P t k

end EEC
end SSA.Indexed
