module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdThr.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdStepNew.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdStepSkel.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackInvThr.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdThrForkA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrForkA.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The product after a `fork` in the table of the pool**: the child `a` has the part `pc` and the
run token, the parent the handle; the product gets the handle and the run token of `a`. -/
theorem ftf_fork_prod {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t a : 𝔸}
    {e c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X} {p pc pp pp' : Part 𝔸 W Fml} {Q : Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (e, p))
    (hsplit : Join pc pp p) (hap : a ∉ σ.pool.dom) (hth : σ.th.val a = none)
    (hjh : Join pp (hdl W a Q) pp') (hzh : a ∉ z.2.1.dom) (hzr : a ∉ z.2.2.2.dom) :
    BigJoin (((((σ.setThr a c₁ pc).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t c₂
        pp').setTok a Q).part g)
      ((((σ.setThr a c₁ pc).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t c₂ pp').setTok a
        Q).slots
      ((z.1, z.2.1.insert a ⟨Q⟩, z.2.2.1, z.2.2.2.insert a ⟨Q⟩) : Part 𝔸 W Fml) :=
  proof_ftf_fork_prod hz ht hsplit hap hth hjh hzh hzr

/-- **The tokens of the product after a `fork`**, without those of `P` and of the new id: those of the
product before without those of `P`. -/
theorem ftf_strip_fork {z : Part 𝔸 W Fml} {P : Finset 𝔸} {a : 𝔸} {h r : Excl Fml}
    (ha : a ∉ tkn z) :
    stripTok (P ∪ {a}) ((z.1, z.2.1.insert a h, z.2.2.1, z.2.2.2.insert a r) : Part 𝔸 W Fml) =
      stripTok P z :=
  proof_ftf_strip_fork ha

/-- **The part shown is the same** after a step that keeps the locks of the own table, adds to `priv`
names `B` that are no locks of it, and keeps the product without the tokens of `priv`. -/
theorem ftf_shown_eq {Q₀ : Type u} {x x' : LzSt 𝔸 S W Fml Y Q₀} {B : Finset 𝔸}
    (hlk : x'.pool.lk = x.pool.lk) (hpriv : x'.priv = x.priv ∪ B)
    (hB : Disjoint B x.pool.lk.dom)
    (hst : stripTok x'.priv x'.prod = stripTok x.priv x.prod) : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) :=
  proof_ftf_shown_eq hlk hpriv hB hst

/-- **The lazy move of a step `LzThr.own`** (quiet; the pool of the round stays): from the step of
the rest layer, the condition on the marking, and a part shown that does not change. -/
theorem ftf_lazy_own_move {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Dl B N : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {acc : Bool} {zl : Part 𝔸 W Fml}
    (hmv : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G Rs x B N .quiet x')
    (hacc : acc = true → F x.env.env) (hN : N ⊆ x'.seen)
    (hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x)) (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hd : Disjoint B (Dl ∪ supp (𝔸 := 𝔸) zl.1)) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ N ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') :=
  proof_ftf_lazy_own_move hmv hacc hN hsh hFl hd

/-- **The table of the real side, updated at one name**: the relation at every other name is that
before, when the state of the rest and the table change only at that name, which the permutation
fixes.  (A copy of the private `BackTbl.update_at` of `PoolLazyBackOwn.lean`.) -/
theorem ftf_backTbl_update_at {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸}
    {Pc : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x x₁ : LzSt 𝔸 S W Fml Y Q}
    {σ' σ'' : Cfg 𝔸 S W Fml Y} {ℓ : 𝔸}
    (h : BackTbl ρ Pc σ x σ') (hℓ : ρ ℓ = ℓ)
    (hlk : ∀ n, n ≠ ℓ → x₁.pool.lk.val n = x.pool.lk.val n)
    (hth : ∀ n, n ≠ ℓ → x₁.pool.th.val n = x.pool.th.val n)
    (hpr : ∀ n, n ≠ ℓ → (n ∈ x₁.priv ↔ n ∈ x.priv))
    (hpl : ∀ n, n ≠ ℓ → (n ∈ x₁.park.2.2.1.dom ↔ n ∈ x.park.2.2.1.dom))
    (hph : ∀ n, n ≠ ℓ → (n ∈ x₁.park.2.1.dom ↔ n ∈ x.park.2.1.dom))
    (hlk' : ∀ n, n ≠ ℓ → σ''.lk.val n = σ'.lk.val n)
    (hth' : ∀ n, n ≠ ℓ → σ''.th.val n = σ'.th.val n)
    (hatl : σ''.lk.val ℓ =
      match (ρ • x₁.pool).lk.val ℓ with
      | some e => if ℓ ∈ x₁.priv ∨ e.2.isHeld = false then some e else σ.lk.val ℓ
      | none => if ℓ ∈ Pc ∨ ℓ ∈ x₁.park.2.2.1.dom then none else σ.lk.val ℓ)
    (hatt : σ''.th.val ℓ =
      if ℓ ∈ (ρ • x₁.pool).th.dom then
        (if ℓ ∈ x₁.priv ∨ ℓ ∈ σ.th.dom then (ρ • x₁.pool).th.val ℓ else none)
      else if ℓ ∈ Pc ∨ ℓ ∈ x₁.park.2.1.dom then none else σ.th.val ℓ) :
    BackTbl ρ Pc σ x₁ σ'' :=
  proof_ftf_backTbl_update_at h hℓ hlk hth hpr hpl hph hlk' hth' hatl hatt

/-- **The skeleton of a step `LzThr.own`**: the lazy move by `LzThr.own` (the data of the
constructor, at the state `x`) exists, and `FwdAt` holds after it at the renaming `θ`, given the real
move, the clauses that depend on the kind of the step (`s'` and what follows it), and the phase after
the result of the round is taken (`hpool`).  The clause `phase` comes from `backInv_thr_own`, `fitL`
from a part shown that does not change (`hsh`), `env`, `libFree` and `gFree` from an environment that
does not change (`henv`). -/
theorem ftf_fwdAt_own {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s₁ : 𝔸}
    {B' N' : Finset 𝔸}
    (hat : SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hfit : FitsAt sem σr q.2.1 z)
    (hrm : (Env.goOn M sem E F d).move q B N lb acc q')
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hkind : OwnKind x.pool x.priv s₁ T₁ k₀)
    (hst : Step M sem (x.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) s₁ B' N' σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      x.pool.pool.val s₁ ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join x.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
      (σ₂'.setRest r').slots g₁')
    (hsup : ∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x.pool →
      Supports (↑s₀ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₀)
    (hx' : x' = ⟨σ₂'.setRest r', g₁', x.env, x.wait, x.priv ∪ B', x.bound, x.seen ∪ B', k'⟩)
    (hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x))
    (hacc : acc = true → F x.env.env) (hN' : N' ⊆ x.seen ∪ B')
    (hd : Disjoint B' (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    (hpool : q.1.pool ≠ FMap.empty) (hpool' : q'.1.pool ≠ FMap.empty)
    (hout' : σr'.out = FMap.empty) (hrestOut : q'.1.out = FMap.empty)
    (henv : q'.2.2 = q.2.2)
    (s' : Finset 𝔸) (hs'D : s' ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1)
    (hs'σ : Supports (↑s' : Set 𝔸) σr') (hs'q : Supports (↑s' : Set 𝔸) q')
    (hs'θ : ∀ a ∈ s', θ a ∈ Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ • σr') σl)
    (hproph : Proph pre x')
    (hrest : BackPool (bdPerm pre) σl x' (θ • q'.1))
    (htbl : BackTbl (bdPerm pre) ∅ σl x' ((θ • q'.1).withTbl (θ • σr').toTbl))
    (hrestTbl : q'.1.toTbl = Tbl.nil)
    (hdirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x'.pool.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p.2.2.1.dom ∧ ℓ' ∉ x'.priv ∧
        x'.pool.lk.val ℓ' = some (R', .free p')) ∨
      ¬ Disjoint (tkn p) (tkn x'.park))
    (hdirtyTh : ∀ (a : 𝔸) (Q : Fml) (p : Part 𝔸 W Fml),
      x'.pool.th.val a = some (Q, .stopped p) → a ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.stop a p) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free))
    (hprodR : BigJoin (q'.1.part ((SSA.SC.Pool.Env.liberal M sem E F).part q'.2.2)) q'.1.slots q'.2.1)
    (htk : Disjoint (tkn g₁') x.env.free) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') ∧
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') :=
  proof_ftf_fwdAt_own H hat hfit hrm hMv hF hB hFl hkind hst hna hj hjk hprod hsup hx' hsh hacc hN' hd hpool hpool' hout' hrestOut henv s' hs'D hs'σ hs'q hs'θ hround hproph hrest htbl hrestTbl hdirty hdirtyTh hprodR htk

end SSA.Vf0941925.SC.Pool
