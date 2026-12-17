module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnvLem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvLem.lean
   Revision 0ec8184ae625698120b233cec0121f25175dee98. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V0ec8184a.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

/-- **The part of the liberal environment is equivariant** (with no hypothesis: it is the product
without the tokens of `priv`). -/
theorem lib_part_smul {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    (π : FinPerm 𝔸) (o : LibSt 𝔸 S W Fml Y E.Q) :
    (SSA.SC.Pool.Env.liberal M sem E F).part (π • o) = π • (SSA.SC.Pool.Env.liberal M sem E F).part o :=
  proof_lib_part_smul π o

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

end SSA.V0ec8184a.SC.Pool
