module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBack.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBackPub

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackPub.lean
   Revision 2a3fbcd13e38ad185ed8acbcb285670799c42afa. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2a3fbcd1.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt)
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

omit [Infinite 𝔸] in
/-- The permutation of a list of bindings fixes a name that is no component of a pair of the list. -/
theorem bdPerm_apply_of {pre : List (𝔸 × 𝔸)} {a : 𝔸}
    (h1 : ∀ b ∈ pre, b.1 ≠ a) (h2 : ∀ b ∈ pre, b.2 ≠ a) : bdPerm pre a = a :=
  proof_bdPerm_apply_of h1 h2

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- **(Fix)**: the permutation of the bindings to come fixes a name seen that is no stand-in. -/
theorem Proph.fix {Q : Type u} {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q} (hP : Proph pre x)
    {a : 𝔸} (hs : a ∈ x.seen) (hw : a ∉ x.wait) : bdPerm pre a = a :=
  Proph.proof_fix hP hs hw

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- **(Fix)**, for a thing with a support of names seen and no stand-in. -/
theorem Proph.fix_smul {Q : Type u} {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q}
    (hP : Proph pre x) {X : Type*} [MulAction (FinPerm 𝔸) X] {s : Finset 𝔸} {y : X}
    (hy : Supports (↑s : Set 𝔸) y) (hs : s ⊆ x.seen) (hd : Disjoint s x.wait) :
    bdPerm pre • y = y :=
  Proph.proof_fix_smul hP hy hs hd

/-- A support of a part supports its state of the model. -/
theorem supp_fst_subset_part {p : Part 𝔸 W Fml} {s : Finset 𝔸}
    (h : Supports (↑s : Set 𝔸) p) : supp p.1 ⊆ s :=
  proof_supp_fst_subset_part h

/-- **`heapOk` at a state of the rest layer is (V).**  The lazy side owns no stand-in, and has not the
names that are bound later; so the permutation of the bindings to come fixes what it owns. -/
theorem LzBack.heap_inl (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {gL : Part 𝔸 W Fml} (hI : BackInv sem own G gh D σ x gL)
    (hP : Proph pre x) (h z : W)
    (hj : Join h x.shown.1 z) : ∃ z', Join h (bdPerm pre • x.prod.1) z' :=
  LzBack.proof_heap_inl hV hown hI hP h z hj

/-- The relation for more names known in the source, with the same part shown. -/
theorem LzBack.mono_D {gh : BkGh 𝔸} {D D₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} (hB : LzBack M sem E fz own G bs gh D σ g x D' σ' x')
    (hD : D ⊆ D₁) : LzBack M sem E fz own G bs gh D₁ σ g x D' σ' x' :=
  LzBack.proof_mono_D hB hD

/-- **The second move of a binding**: from a middle state the lazy environment has one move, which is
not marked; the target stays, and the relation is kept. -/
theorem back_move_inr (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {xg : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) × Part 𝔸 W Fml} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ xg.2 xg.1 D' σ' x')
    (hm : (sys M sem (Env.lazyOf M sem E G Rs)).move (D, σ, Sum.inr xg) acc v) :
    acc = false ∧ LzBack M sem E fz own G bs gh v.1 v.2.1
      ((Env.lazyOf M sem E G Rs).part v.2.2) (lzOf v.2.2) D' σ' x' :=
  proof_back_move_inr hV hown hB hm

/-- The tokens of a part are tokens of a part that it joins into. -/
theorem tkn_subset_of_join {a b c : Part 𝔸 W Fml} (h : Join a b c) : tkn a ⊆ tkn c :=
  proof_tkn_subset_of_join h

/-- A support of a state of the liberal environment supports its part. -/
theorem lib_part_supports {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {o : LibSt 𝔸 S W Fml Y Q} (h : Supports (↑s : Set 𝔸) o) :
    Supports (↑s : Set 𝔸) (stripTok o.priv o.prod) :=
  proof_lib_part_supports h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- The product of a pool, and of the pool without a lock: the part that the lock keeps is the
difference. -/
theorem Cfg.join_of_lkDel {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z z' : Part 𝔸 W Fml} {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (hz : BigJoin (σ.part g) σ.slots z) (hl : σ.lk.val ℓ = some e)
    (hz' : BigJoin ((σ.withTbl (σ.toTbl.lkDel ℓ)).part g) (σ.withTbl (σ.toTbl.lkDel ℓ)).slots z') :
    Join z' e.2.part z :=
  Cfg.proof_join_of_lkDel hz hl hz'

/-- **The relation at a state of the rest layer**, from its clauses: the clause on the states of the
model is `LzBack.heap_inl`. -/
theorem LzBack.intro_inl (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)}
    (hbs : bs = pre ++ x.bound) (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σ x σ')
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env))
    (hD' : D' ⊆ D ∪ (bs.map Prod.snd).toFinset)
    (hFits : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x')) :
    LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x' :=
  LzBack.proof_intro_inl hV hown hbs hP hPool hTbl hLib hInv hD' hFits

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A finite map with no name is the empty map. -/
theorem FMap.eq_empty_of_dom {β : Type*} {m : FMap 𝔸 β} (h : m.dom = ∅) : m = FMap.empty :=
  FMap.proof_eq_empty_of_dom h

/-- A join without the names of a set. -/
theorem FMap.join_without {β : Type*} [NomCell 𝔸 β] {m₁ m₂ m : FMap 𝔸 β} (h : Join m₁ m₂ m)
    (P : Finset 𝔸) : Join (m₁.without P) (m₂.without P) (m.without P) :=
  FMap.proof_join_without h P

/-- Cells that join to the same cells, up to the cells at `H` shown as held, are no cells. -/
theorem FMap.cells_cancel {A A' pc : FMap 𝔸 (LCell Fml)} {H : Finset 𝔸} (hj : Join A' pc A)
    (he : A.mapOn H (fun c => c.setHeld true) = A'.mapOn H (fun c => c.setHeld true)) :
    pc = FMap.empty :=
  FMap.proof_cells_cancel hj he

/-- **A `stop` of a thread with no entry, at a private copy**: the part of the copy is empty.  `X` is the
product after with the run token, and the product before is `X` with the part `p`; the part shown
before is the part shown after with the run token. -/
theorem part_emp_of_gone {g₁ g₁' X p : Part 𝔸 W Fml} {P H : Finset 𝔸} {a : 𝔸} {Q Q' : Fml}
    (hX : Join g₁' (runTok W a Q) X) (hp : Join X p g₁) (hsp : stripTok P p = p) (haP : a ∉ P)
    (hsh : Join (markHeld H (stripTok P g₁')) (runTok W a Q') (markHeld H (stripTok P g₁))) :
    p = emp :=
  proof_part_emp_of_gone hX hp hsp haP hsh

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- The product of a pool, and of the pool without a thread of its table and with a part `t` less in its
rest slot: the product before is the product after with `t` and the part that the thread left. -/
theorem Cfg.join_of_thDel_setRest {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z z' r₁ t : Part 𝔸 W Fml}
    {a : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)} (hz : BigJoin (σ.part g) σ.slots z)
    (ha : σ.th.val a = some e) (hr : Join r₁ t σ.rest)
    (hz' : BigJoin (((σ.withTbl (σ.toTbl.thDel a)).setRest r₁).part g)
      ((σ.withTbl (σ.toTbl.thDel a)).setRest r₁).slots z') :
    ∃ X, Join z' t X ∧ Join X e.2.part z :=
  Cfg.proof_join_of_thDel_setRest hz ha hr hz'

/-- **A private copy of a lock that is put: the target stays.** -/
theorem back_pub_rel (_hW : NomSepAlg.W1 𝔸 W) (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h)
    (hownJ : ∀ a b c : W, Join a b c → own a ⊆ own c) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml}
    {x x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x')
    (hF : FitsAt sem σ x.shown z)
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) x l x₁)
    (hconf : Disjoint l.names x.wait) (hhid : Disjoint l.names x.env.free)
    (hmv : Move sem σ x.shown l σ₁ x₁.shown) (hpr : PrAt bs x₁)
    (hrel : ∃ ℓ r, l = .node (.release ℓ r)) :
    LzBack M sem E fz own G bs gh (D ∪ ∅ ∪ supp z.1) σ₁ x₁.shown x₁ D' σ' x' :=
  proof_back_pub_rel _hW hV hown hownJ hB hF hp hconf hhid hmv hpr hrel

/-- **A private copy of a thread that is put: the target stays.** -/
theorem back_pub_stop (hW : NomSepAlg.W1 𝔸 W) (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h)
    (hownJ : ∀ a b c : W, Join a b c → own a ⊆ own c) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml}
    {x x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x')
    (hF : FitsAt sem σ x.shown z)
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) x l x₁)
    (hconf : Disjoint l.names x.wait) (hhid : Disjoint l.names x.env.free)
    (hmv : Move sem σ x.shown l σ₁ x₁.shown) (hpr : PrAt bs x₁)
    (hstop : ∃ a p, l = .node (.stop a p)) :
    LzBack M sem E fz own G bs gh (D ∪ ∅ ∪ supp z.1) σ₁ x₁.shown x₁ D' σ' x' :=
  proof_back_pub_stop hW hV hown hownJ hB hF hp hconf hhid hmv hpr hstop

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
    (hmv : Move sem σ x.shown l σ₁ x₁.shown) (hpr : PrAt bs x₁) :
    LzBack M sem E fz own G bs gh (D ∪ ∅ ∪ supp z.1) σ₁ x₁.shown x₁ D' σ' x' :=
  proof_back_pub hW hV hown hownJ hB hF hp hconf hhid hmv hpr

end SSA.V2a3fbcd1.SC.Pool
