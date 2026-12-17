module

public import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackLem.Thms
public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackPub.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackPub

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackPub.lean
   Revision 4648594c6300d96144a76f874f32d20dd76526cc. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V4648594c.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace LzSt
export _root_.SSA.V35c1ddb8.SC.Pool.LzSt (shown_cell)
end LzSt

export _root_.SSA.V35c1ddb8.SC.Pool
  (cell_free_after cells_at cells_at_of_ne cells_at_runTok cells_join_runTok held_false_of_ojoin union_emp_supp_eq)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- **The second move of a binding**: from a middle state the lazy environment has one move, which is
not marked; the target stays, and the relation is kept. -/
theorem back_move_inr (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {xg : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) × Part 𝔸 W Fml} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ xg.2 xg.1 D' σ' x')
    (hK : Known (Env.lazyOf M sem E G Rs) D σ (Sum.inr xg))
    (hm : (sys M sem (Env.lazyOf M sem E G Rs)).move (D, σ, Sum.inr xg) acc v) :
    acc = false ∧ LzBack M sem E fz own G bs gh v.1 v.2.1
      ((Env.lazyOf M sem E G Rs).part v.2.2) (lzOf v.2.2) D' σ' x' :=
  proof_back_move_inr hV hown hB hK hm

/-- **A private copy of a lock that is put: the target stays.** -/
theorem back_pub_rel (_hW : NomSepAlg.W1 𝔸 W) (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h)
    (hownJ : ∀ a b c : W, Join a b c → own a ⊆ own c) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml}
    {x x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x')
    (hF : FitsAt sem σ x.shown z) (hz : supp z.1 ⊆ D)
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) x l x₁)
    (hconf : Disjoint l.names x.wait) (hhid : Disjoint l.names x.env.free)
    (hmv : Move sem σ x.shown l σ₁ x₁.shown) (hpr : PrAt bs x₁)
    (hrel : ∃ ℓ r, l = .node (.release ℓ r)) :
    LzBack M sem E fz own G bs gh (D ∪ ∅ ∪ supp z.1) σ₁ x₁.shown x₁ D' σ' x' :=
  proof_back_pub_rel _hW hV hown hownJ hB hF hz hp hconf hhid hmv hpr hrel

/-- **A private copy of a thread that is put: the target stays.** -/
theorem back_pub_stop (hW : NomSepAlg.W1 𝔸 W) (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h)
    (hownJ : ∀ a b c : W, Join a b c → own a ⊆ own c) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml}
    {x x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x')
    (hF : FitsAt sem σ x.shown z) (hz : supp z.1 ⊆ D)
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) x l x₁)
    (hconf : Disjoint l.names x.wait) (hhid : Disjoint l.names x.env.free)
    (hmv : Move sem σ x.shown l σ₁ x₁.shown) (hpr : PrAt bs x₁)
    (hstop : ∃ a p, l = .node (.stop a p)) :
    LzBack M sem E fz own G bs gh (D ∪ ∅ ∪ supp z.1) σ₁ x₁.shown x₁ D' σ' x' :=
  proof_back_pub_stop hW hV hown hownJ hB hF hz hp hconf hhid hmv hpr hstop

/-- **A private copy that is put: the target stays.**  `hconf` and `hhid` are the two clauses of the move
of the rest layer on the names of the label; `hpr` is what is known of the bindings to come at the state
after. -/
theorem back_pub (hW : NomSepAlg.W1 𝔸 W) (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h)
    (hownJ : ∀ a b c : W, Join a b c → own a ⊆ own c) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml}
    {x x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x')
    (hF : FitsAt sem σ x.shown z)
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) x l x₁)
    (hconf : Disjoint l.names x.wait) (hhid : Disjoint l.names x.env.free)
    (hmv : Move sem σ x.shown l σ₁ x₁.shown) (hpr : PrAt bs x₁)
    (hK : Known (Env.lazyOf M sem E G Rs) D σ (Sum.inl x)) :
    LzBack M sem E fz own G bs gh (D ∪ ∅ ∪ supp z.1) σ₁ x₁.shown x₁ D' σ' x' :=
  proof_back_pub hW hV hown hownJ hB hF hp hconf hhid hmv hpr hK

end SSA.V4648594c.SC.Pool
