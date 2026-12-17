module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackLem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackLem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackLem.lean
   Revision 292a06459da26711d8b4d83684745d756f962404. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V292a0645.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- **`heapOk` at a state of the rest layer is (V).**  The lazy side owns no stand-in, and has not the
names that are bound later; so the permutation of the bindings to come fixes what it owns. -/
theorem LzBack.heap_inl (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {gL gE : Part 𝔸 W Fml} (hI : BackInv sem own G gh D σ x gL gE)
    (hP : Proph pre x) (h z : W)
    (hj : Join h x.shown.1 z) : ∃ z', Join h (bdPerm pre • x.prod.1) z' :=
  LzBack.proof_heap_inl hV hown hI hP h z hj

/-- **The relation at a state of the rest layer**, from its clauses: the clause on the states of the
model is `LzBack.heap_inl`. -/
theorem LzBack.intro_inl (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)}
    (hbs : bs = pre ++ x.bound) (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σ x σ')
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
      (E.part x.env.env))
    (hD' : D' ⊆ D ∪ (bs.map Prod.snd).toFinset)
    (hFits : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x')) :
    LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x' :=
  LzBack.proof_intro_inl hV hown hbs hP hPool hTbl hLib hInv hD' hFits

end

end SSA.V292a0645.SC.Pool
