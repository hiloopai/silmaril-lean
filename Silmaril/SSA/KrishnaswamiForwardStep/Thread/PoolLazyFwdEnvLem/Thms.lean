module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvLem.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

omit [Infinite 𝔸] in
/-- Two pools with the same parts are the same. -/
theorem cfg_ext {σ τ : Cfg 𝔸 S W Fml X} (h1 : σ.toTbl = τ.toTbl) (h2 : σ.pool = τ.pool)
    (h3 : σ.tok = τ.tok) (h4 : σ.out = τ.out) (h5 : σ.rest = τ.rest) : σ = τ :=
  proof_cfg_ext h1 h2 h3 h4 h5

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem cfg0_smul (π : FinPerm 𝔸) : π • (cfg0 S X : Cfg 𝔸 S W Fml X) = cfg0 S X :=
  proof_cfg0_smul π

theorem cfg0_slots : ((cfg0 S X) : Cfg 𝔸 S W Fml X).slots = insert .rest (insert .env ∅) :=
  proof_cfg0_slots

/-- The product of the pool with nothing and a part is the part. -/
theorem bigJoin_cfg0 (g : Part 𝔸 W Fml) :
    BigJoin ((cfg0 S X : Cfg 𝔸 S W Fml X).part g) (cfg0 S X : Cfg 𝔸 S W Fml X).slots g :=
  proof_bigJoin_cfg0 g

theorem bigJoin_cfg0_eq {g p : Part 𝔸 W Fml}
    (h : BigJoin ((cfg0 S X : Cfg 𝔸 S W Fml X).part g) (cfg0 S X : Cfg 𝔸 S W Fml X).slots p) :
    p = g :=
  proof_bigJoin_cfg0_eq h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

/-- **Before the result of the round is taken the real rest is the pool with nothing.** -/
theorem FwdAt.rest_cfg0 {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) {g : Part 𝔸 W Fml} {sn : Finset 𝔸}
    (hx : x = LzSt.start S Y g x.env sn) : r.2.2.1 = cfg0 S Y :=
  FwdAt.proof_rest_cfg0 hat hx

/-- **The relation at a start state, at any renaming**: the pool of the round beside the liberal
environment with the rest `cfg0`, and the lazy pool beside the start state, are in the relation, if
the real state renamed is the lazy one (`RoundPool`, the same table, the part shown, the state of the
liberal environment), and what `fwdStartOk` asks holds. -/
theorem fwdAt_start_at {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    (gh : BkGh 𝔸) {D Dl sn : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    {g gl : Part 𝔸 W Fml} {o ol : LibSt 𝔸 S W Fml Y E.Q}
    (hG : ∀ a ∈ G, θ a = a)
    (hnames : ∃ s : Finset 𝔸, s ⊆ D ∧ Supports (↑s : Set 𝔸) σr ∧
      Supports (↑s : Set 𝔸) ((cfg0 S Y, g, o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s, θ a ∈ Dl)
    (hGD : G ⊆ D) (henv : ol = θ • o) (hR : RoundPool τz (θ • σr) σ)
    (htbl : (θ • σr).toTbl = σ.toTbl) (hgl : gl = (SSA.SC.Pool.Env.liberal M sem E F).part ol)
    (hP : PreStart M sem E G Rs F Dl σ gl (LibSt.noFree ol) sn) (hθg : θ • g = gl)
    (hlib : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) ol.pool ∧ Supports (↑s : Set 𝔸) ol.env ∧
      Disjoint s ol.free)
    (htk : Disjoint (tkn gl) ol.free) (hgf : Disjoint G ol.free)
    (hKl : Known (Env.lazyOf M sem E G Rs F) Dl σ (Sum.inl (LzSt.start S Y gl ol sn)))
    (hK : Known (Env.goOn M sem E F d) D σr (cfg0 S Y, g, o))
    (hfit : Fits sem σ gl) (hfitR : Fits sem σr g) :
    FwdAt M sem E own G Rs F τz d θ [] gh (LzSt.start S Y gl ol sn)
      (D, σr, (cfg0 S Y, g, o)) (Dl, σ, Sum.inl (LzSt.start S Y gl ol sn)) :=
  proof_fwdAt_start_at gh hG hnames hGD henv hR htbl hgl hP hθg hlib htk hgf hKl hK hfit hfitR

/-- **The lazy pool fits a part if the real pool, renamed, fits it** (the same table, `RoundPool`). -/
theorem fitsAt_round {τz : Zr → Z} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    (hR : RoundPool τz σr σ) (htbl : σr.toTbl = σ.toTbl) {g z : Part 𝔸 W Fml}
    (hz : FitsAt sem σr g z) : FitsAt sem σ g z :=
  proof_fitsAt_round hR htbl hz

/-- The part that a start state shows is its product. -/
theorem shown_start_eq {Q : Type u} (g : Part 𝔸 W Fml) (q : Q) (sn : Finset 𝔸) :
    (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y g q sn : LzSt 𝔸 S W Fml Y Q)) = g :=
  proof_shown_start_eq g q sn

/-- **A quiet move of `E` beside the old threads, at a start state of the lazy environment**: the lazy
environment moves to the start state over the state after. -/
theorem lazy_move_start_env {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Dl sn B : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {e e' : LibSt 𝔸 S W Fml Y E.Q} {acc : Bool}
    {zl : Part 𝔸 W Fml}
    (hbs : BsEnv sem E (e.pool, e.prod, e.env) B B .quiet acc (e'.pool, e'.prod, e'.env))
    (hfr : e'.free = e.free) (hpv : e'.priv = e.priv)
    (hok : ((SSA.SC.Pool.Env.liberal M sem E F).part e').2 = ((SSA.SC.Pool.Env.liberal M sem E F).part e).2)
    (hfit : FitsAt sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e) zl)
    (hfit' : Fits sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hd : Disjoint B (Dl ∪ supp (𝔸 := 𝔸) zl.1)) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (Dl, σ, Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) acc
      (Dl ∪ B ∪ supp (𝔸 := 𝔸) zl.1, σ,
        Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B))) :=
  proof_lazy_move_start_env hbs hfr hpv hok hfit hfit' hd

omit [Infinite 𝔸] in
theorem tbl_ext {T T' : Tbl 𝔸 W Fml} (h1 : T.lk = T'.lk) (h2 : T.th = T'.th) : T = T' :=
  proof_tbl_ext h1 h2

/-- **Before the result of the round is taken the two tables are the same.** -/
theorem FwdAt.tbl_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {gh : BkGh 𝔸} {g : Part 𝔸 W Fml} {e : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ [] gh (LzSt.start S Y g e sn) r l) :
    (θ • r.2.1).toTbl = l.2.1.toTbl :=
  FwdAt.proof_tbl_start hat

end

end SSA.V15c66f83.SC.Pool
