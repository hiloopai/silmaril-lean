module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdContLem.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg
open _root_.SSA.V4e6bef02.SC.Pool (resume_start_prod exists_fresh_pairs part_setThr_putTok slots_setThr_putTok supports_of_join supports_opt_of_val)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

theorem proof_cont_start_part {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {g : Part 𝔸 W Fml} {q : E₁.Q} {sn B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml}
    {tk : Option Fml} {x₁ : LzSt 𝔸 S W Fml Y E₁.Q} {σ σ' : Cfg 𝔸 S W Fml Z}
    (hm : LzThr M sem E₁ G Rs (LzSt.start S Y g q sn) B N (.cont s z r tk) x₁)
    (hmv : Move sem σ g (.cont s z r tk) σ' (LzSt.shown x₁)) : g = E₁.part q := by
  obtain ⟨-, u, -, hpool, -, -, hpriv, -, -, -, hprod, -⟩ := LzThr.cont_start hm
  have hsh : (LzSt.shown x₁) = x₁.prod := by
    unfold LzSt.shown
    rw [hpriv, hpool]
    show markHeld (Finset.filter _ (FMap.empty.dom \ ∅)) (stripTok ∅ x₁.prod) = x₁.prod
    rw [FMap.dom_empty, Finset.empty_sdiff, Finset.filter_empty, markHeld_empty, stripTok_empty]
  generalize hl : (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml Z) = l at hmv
  cases hmv with
  | quiet => cases hl
  | node => cases hl
  | cont ho hp hj =>
    cases hl
    rw [hpool] at hprod
    have h1 := resume_start_prod hprod hp
    rw [hsh] at hj
    exact join_cancel hj h1

end

theorem LzSt.proof_shown_of_empty {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} (hl : x.pool.lk = FMap.empty)
    (hp : x.priv = ∅) : (LzSt.shown x) = x.prod := by
  unfold LzSt.shown
  rw [hl, hp, FMap.dom_empty, Finset.empty_sdiff, Finset.filter_empty, markHeld_empty,
    stripTok_empty]

end SSA.Ve2a996fe.SC.Pool
