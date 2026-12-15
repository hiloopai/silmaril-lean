module

public import Silmaril.SSA.IndexedKrishnaswami.SubstOps
public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Eqv.Thms

@[expose] public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed

variable {α : Type} {c : Connective α} {P : α → Type}

/-- Binary rules used by the arity induction below. Instantiated only for
additive products and pure data. -/
structure Products (c : Connective α) (P : α → Type) where
  rel : ∀ {a}, P a → P a → Prop
  refl : ∀ {a} (x : P a), rel x x
  trans : ∀ {a} {x y z : P a}, rel x y → rel y z → rel x z
  nil : P c.empty
  pair : ∀ {a b}, P a → P b → P (c.join a b)
  l : ∀ {a b}, P (c.join a b) → P a
  r : ∀ {a b}, P (c.join a b) → P b
  pairC : ∀ {a b} {x x' : P a} {y y' : P b}, rel x x' → rel y y' → rel (pair x y) (pair x' y')
  lC : ∀ {a b} {x y : P (c.join a b)}, rel x y → rel (l x) (l y)
  rC : ∀ {a b} {x y : P (c.join a b)}, rel x y → rel (r x) (r y)
  betaL : ∀ {a b} (x : P a) (y : P b), rel (l (pair x y)) x
  betaR : ∀ {a b} (x : P a) (y : P b), rel (r (pair x y)) y
  eta : ∀ {a b} (x : P (c.join a b)), rel (pair (l x) (r x)) x
  empty : ∀ (x : P c.empty), rel nil x

namespace Products

variable (p : Products c P)

theorem pack_congr : ∀ {n} (A : Fin n → α) (x y : ∀ i, P (A i)),
    (∀ i, p.rel (x i) (y i)) → p.rel (c.pack p.nil p.pair A x) (c.pack p.nil p.pair A y)
  | 0, _, _, _, _ => p.refl _
  | 1, _, _, _, h => h 0
  | _ + 2, A, x, y, h => p.pairC (h 0)
      (pack_congr (fun i => A i.succ) (fun i => x i.succ) (fun i => y i.succ) (fun i => h i.succ))

theorem pick_congr : ∀ {n} (A : Fin n → α) (i : Fin n) {x y : P (c.fold A)},
    p.rel x y → p.rel (c.pick p.l p.r A i x) (c.pick p.l p.r A i y)
  | 0, _, i, _, _, _ => Fin.elim0 i
  | 1, _, i, _, _, h => Fin.cases h (fun j => Fin.elim0 j) i
  | _ + 2, A, i, _, _, h => Fin.cases (p.lC h)
      (fun j => pick_congr (fun k => A k.succ) j (p.rC h)) i

theorem pick_pack : ∀ {n} (A : Fin n → α) (i : Fin n) (x : ∀ j, P (A j)),
    p.rel (c.pick p.l p.r A i (c.pack p.nil p.pair A x)) (x i)
  | 0, _, i, _ => Fin.elim0 i
  | 1, _, i, _ => Fin.cases (p.refl _) (fun j => Fin.elim0 j) i
  | _ + 2, A, i, x => Fin.cases (p.betaL _ _) (fun j =>
      p.trans (p.pick_congr (fun k => A k.succ) j (p.betaR _ _))
        (pick_pack (fun k => A k.succ) j (fun k => x k.succ))) i

theorem pack_pick : ∀ {n} (A : Fin n → α) (v : P (c.fold A)),
    p.rel (c.pack p.nil p.pair A (fun i => c.pick p.l p.r A i v)) v
  | 0, _, v => p.empty v
  | 1, _, v => p.refl v
  | _ + 2, A, v =>
      p.trans (p.pairC (p.refl (p.l v)) (pack_pick (fun i => A i.succ) (p.r v))) (p.eta v)

end Products

variable {S : Sig} {Γ : Ctx S} {L : S.LTy} {n : Nat}

def labProducts : Products labels (Lbl S Γ L) where
  rel := LEqv
  refl := .refl
  trans := .trans
  nil := .top
  pair := LTm.pair
  l := LTm.fst
  r := LTm.snd
  pairC := .pair_congr
  lC := .fst_congr
  rC := .snd_congr
  betaL := .fst_pair
  betaR := .snd_pair
  eta := .pair_eta
  empty x := (LEqv.top_eta x).symm

theorem first_pair {a b : S.Ty} (x : Tm S .pure Γ a) (y : Tm S .pure Γ b) :
    VEqv (Iter.first (.pair x y)) x := by
  simpa [Iter.first, Tm.subst₂, Tm.subst, Subst.cons] using VEqv.pair_beta x y (.var (.s .z))

theorem second_pair {a b : S.Ty} (x : Tm S .pure Γ a) (y : Tm S .pure Γ b) :
    VEqv (Iter.second (.pair x y)) y := by
  simpa [Iter.second, Tm.subst₂, Tm.subst, Subst.cons] using VEqv.pair_beta x y (.var .z)

theorem pair_eta {a b : S.Ty} (v : Tm S .pure Γ (.prod a b)) :
    VEqv (.pair (Iter.first v) (Iter.second v)) v := by
  let e : Tm S .pure (.prod a b :: Γ) (.prod a b) :=
    .pair (Iter.first (.var .z)) (Iter.second (.var .z))
  have h := VEqv.pair_eta v e
  have k := VEqv.pair_eta v (.var .z)
  simp [e, Iter.first, Iter.second, Tm.subst₁, Tm.subst, Subst.cons, Subst.lift, Subst.pair,
    Tm.ren, Ren.wk] at h k
  exact h.symm.trans ((VEqv.letpair_congr (.refl v)
    (.pair_congr (first_pair _ _) (second_pair _ _))).trans k)

def pureProducts : Products Indexed.product (Tm S .pure Γ) where
  rel := VEqv
  refl := .refl
  trans := .trans
  nil := .unit
  pair := Tm.pair
  l := Iter.first
  r := Iter.second
  pairC := .pair_congr
  lC h := .letpair_congr h (.refl _)
  rC h := .letpair_congr h (.refl _)
  betaL := first_pair
  betaR := second_pair
  eta := pair_eta
  empty x := (VEqv.unit_eta x).symm

variable {Ξ : SSA.EEC.Ctx S} {Δ : SSA.EEC.Stoup S} (U : SSA.EEC.Side S)

open SSA.EEC (Cmp Val VEq CEq)

def compProducts : Products Indexed.EEC.withs (Cmp S Ξ Δ) where
  rel := CEq U
  refl := .refl
  trans := .trans
  nil := .top
  pair := Cmp.pair
  l := Cmp.fst
  r := Cmp.snd
  pairC := .pair_congr
  lC := .fst_congr
  rC := .snd_congr
  betaL := .fst_pair
  betaR := .snd_pair
  eta := .with_eta
  empty x := (CEq.top_eta x).symm

theorem val_eta {a b : SSA.EEC.VTy S.Base} (v : Val S Ξ (.prod a b)) :
    VEq U (.pair (Indexed.EEC.first v) (Indexed.EEC.second v)) v := by
  let e : Val S (.prod a b :: Ξ) (.prod a b) :=
    .pair (Indexed.EEC.first (.var .z)) (Indexed.EEC.second (.var .z))
  exact (VEq.pair_eta v e).symm.trans
    ((VEq.letpair_congr (.refl v) (.pair_congr (.pair_beta _ _ _) (.pair_beta _ _ _))).trans
      (VEq.pair_eta v (.var .z)))

def valProducts : Products Indexed.EEC.product (Val S Ξ) where
  rel := VEq U
  refl := .refl
  trans := .trans
  nil := .unit
  pair := Val.pair
  l := Indexed.EEC.first
  r := Indexed.EEC.second
  pairC := .pair_congr
  lC h := .letpair_congr h (.refl _)
  rC h := .letpair_congr h (.refl _)
  betaL x y := .pair_beta x y _
  betaR x y := .pair_beta x y _
  eta := val_eta U
  empty x := (VEq.unit_eta x).symm

end Silmaril.Proofs.SSA.IndexedKrishnaswami
