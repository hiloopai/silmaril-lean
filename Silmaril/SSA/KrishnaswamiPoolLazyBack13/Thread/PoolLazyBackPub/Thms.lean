module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackLem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackPub

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackPub.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Nominal 𝔸 Fml] in
/-- The names known after a move, when the names of the whole are known before. -/
theorem union_emp_supp_eq {D : Finset 𝔸} {z : Part 𝔸 W Fml} (hz : supp z.1 ⊆ D) :
    D ∪ ∅ ∪ supp z.1 = D :=
  proof_union_emp_supp_eq hz

/-- The cells of a join, at a name. -/
theorem cells_at {a b c : Part 𝔸 W Fml} (h : Join a b c) (n : 𝔸) :
    OJoin (a.2.2.1.val n) (b.2.2.1.val n) (c.2.2.1.val n) :=
  proof_cells_at h n

/-- A cell of a join with a part that has no cell at the name, at that name. -/
theorem cells_at_of_ne {a c : Part 𝔸 W Fml} {ℓ n : 𝔸} {cl : LCell Fml}
    (h : Join a (cell W ℓ cl) c) (hn : n ≠ ℓ) : c.2.2.1.val n = a.2.2.1.val n :=
  proof_cells_at_of_ne h hn

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A share of a cell that is not held is not held. -/
theorem held_false_of_ojoin {a c : LCell Fml} {y : Option (LCell Fml)}
    (h : OJoin (some a) y (some c)) (hc : c.held = false) : a.held = false :=
  proof_held_false_of_ojoin h hc

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- The cell shown at a private copy of a lock: the cell of the product, as held. -/
theorem LzSt.shown_cell {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸}
    (h1 : n ∈ x.pool.lk.dom) (h2 : n ∉ x.priv) :
    x.shown.2.2.1.val n = (x.prod.2.2.1.val n).map fun c => c.setHeld true :=
  LzSt.proof_shown_cell x h1 h2

/-- A cell of a join with a run token, at a name: the run token has no cell. -/
theorem cells_at_runTok {a c : Part 𝔸 W Fml} {t : 𝔸} {Q : Fml} (h : Join a (runTok W t Q) c)
    (n : 𝔸) : c.2.2.1.val n = a.2.2.1.val n :=
  proof_cells_at_runTok h n

/-- The cells of a join with a run token and then with a part `p`, at a name. -/
theorem cells_join_runTok {g₁' X p g₁ : Part 𝔸 W Fml} {t : 𝔸} {Q : Fml}
    (h1 : Join g₁' (runTok W t Q) X) (h2 : Join X p g₁) (n : 𝔸) :
    OJoin (g₁'.2.2.1.val n) (p.2.2.1.val n) (g₁.2.2.1.val n) :=
  proof_cells_join_runTok h1 h2 n

omit [Infinite 𝔸] in
/-- **A free copy stays with a cell that is not held**, after a part `r` leaves the lazy side.  Before, the
product has the cell `c₀`, not held, shown as held; after, the part shown is the part shown before
without `r`, at the name.  If the product after had no cell there, the cell shown before would be the
cell of `r`, which is `c₀`, not held. -/
theorem cell_free_after {cg cg' cr cs cs' : Option (LCell Fml)} {c₀ : LCell Fml}
    (hJ : OJoin cg' cr cg) (hc₀ : cg = some c₀) (hh : c₀.held = false)
    (hs : cs = some (c₀.setHeld true)) (hs' : cs' = cg'.map fun c => c.setHeld true)
    (hm : OJoin cr cs' cs) : ∃ cl : LCell Fml, cg' = some cl ∧ cl.held = false :=
  proof_cell_free_after hJ hc₀ hh hs hs' hm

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

end SSA.V35c1ddb8.SC.Pool
