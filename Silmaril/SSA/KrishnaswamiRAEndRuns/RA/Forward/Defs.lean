module

public import Silmaril.SSA.Krishnaswami9BA.RA.Forward.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.Can.Thms
public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.Inv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Forward.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Pool _root_.SSA.SC.Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

theorem GoodKept.of_gstep {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} {B : Finset 𝔸}
    (h : GStep M sem g D σ B D' σ') : GoodKept M sem g D σ D' σ' := by
  cases h with
  | mk hF hst hd => exact .of_step hst (hd.mono_right Finset.subset_union_left)

/-- A run of the pool beside `g` keeps the pool good. -/
theorem GoodKept.of_runG {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} {B : Finset 𝔸}
    (h : RunG M sem g D σ B D' σ') : GoodKept M sem g D σ D' σ' := by
  induction h with
  | refl => exact fun _ _ h => h
  | step hs _ ih => exact fun Qr hm hG => ih Qr hm (GoodKept.of_gstep hs Qr hm hG)

/-- **The pool with its parts follows a step of the RA pool**: it comes from `σ`, knowing `D`, to
`σ'`, knowing `D'`, by a run beside `g`, and the main thread stays in it.  A run keeps what is true
of every state that the pool reaches: that it is good (`PoolFollows.keeps`), and that it is valid
on runs (`PoolFollows.valid`). -/
structure PoolFollows (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (g : Part 𝔸 W Fml)
    (t₀ : 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) :
    Prop where
  /-- the pool comes to `σ'` by a run beside `g` -/
  run : ∃ B, RunG M sem g D σ B D' σ'
  /-- the main thread stays in the pool -/
  main : t₀ ∈ σ.pool.dom → t₀ ∈ σ'.pool.dom

namespace PoolFollows

variable {D₁ D₂ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml X}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem refl : PoolFollows M sem g t₀ D σ D σ :=
  ⟨⟨∅, RunG.refl D σ⟩, fun h => h⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem trans (h : PoolFollows M sem g t₀ D σ D₁ σ₁) (h' : PoolFollows M sem g t₀ D₁ σ₁ D₂ σ₂) :
    PoolFollows M sem g t₀ D σ D₂ σ₂ := by
  obtain ⟨⟨B, hr⟩, hm⟩ := h
  obtain ⟨⟨B', hr'⟩, hm'⟩ := h'
  exact ⟨⟨_, hr.trans hr'⟩, fun h => hm' (hm h)⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of a pool that fits, whose names avoid the names known and those of the state, after
which its thread is in the pool. -/
theorem of_step {σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hs : t ∈ σ'.pool.dom) : PoolFollows M sem g t₀ D σ (D ∪ N ∪ supp z.1) σ' :=
  ⟨⟨_, RunG.single (GStep.mk hF hst hd)⟩, fun h => hst.pool_mono_of_stays hs h⟩

/-- The pool stays good, for any postcondition of the main thread. -/
theorem keeps (h : PoolFollows M sem g t₀ D σ D₁ σ₁) : PoolKeeps M sem g t₀ D σ D₁ σ₁ := by
  obtain ⟨⟨B, hr⟩, hm⟩ := h
  exact ⟨.of_runG hr, hm⟩

/-- The pool stays valid on runs beside `g`: the state after the run is one that the pool
reaches. -/
theorem valid {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {t : 𝔸} (h : PoolFollows M sem g t₀ D σ D₁ σ₁)
    (hv : Valid M sem (Pool.Env.still X g) Post Sp t (D, σ, PUnit.unit)) :
    Valid M sem (Pool.Env.still X g) Post Sp t (D₁, σ₁, PUnit.unit) :=
  hv.reach (reach_still_iff.2 h.run)

end PoolFollows

end RAV

end SSA
