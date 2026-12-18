module

public import Silmaril.SSA.StageLink.Results.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdStart.Thms
public import Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyS4.Shared.Defs
import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSkel.Thms
import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-! Independent first-state proof for Neel Krishnaswami's split simulation. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.V79f482db.SC.Pool (StageOk)
open SSA.Vc314fd3e.SC.Pool (RoundPool)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {G sd D : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {R : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {a : A} {T : Tbl 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {p : Part 𝔸 W Fml}
  {o : LibSt 𝔸 S W Fml Y E.Q}

namespace Proofs

theorem enter (own : W → Finset 𝔸) (sdG : sd ⊆ G) (hc : FunSupports (↑sd : Set 𝔸) c)
    (ht : FunSupports (↑sd : Set 𝔸) τ) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (goNamed : (SSA.Vc314fd3e.SC.Pool.Env.goOn M sem E F (Tree.go c)).Named D)
    (pre : PreStart M sem E G R F D (Cfg.one T t (c' (τ a)) p tk)
      ((SSA.SC.Pool.Env.liberal M sem E F).part o) o D)
    (fit : Fits sem (Cfg.one T t (c' (τ a)) p tk) ((SSA.SC.Pool.Env.liberal M sem E F).part o)) :
    let g := (SSA.SC.Pool.Env.liberal M sem E F).part o
    let σr := Cfg.one T t (c a) p tk
    let σl := Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p tk
    let x := LzSt.start S Y g o D
    StageOk M sem J sd G c c' τ D σr g o ∧
    PreStart M sem E G R F D σl g (SSA.Vc314fd3e.SC.Pool.LibSt.noFree o) D ∧
    SSA.Vf590ad4c.SC.Pool.FwdAt M sem E own G R F (Sum.map id τ) (Tree.go c) 1 [] ⟨∅⟩ x
      (D, σr, (x.pool, g, o)) (D, σl, .inl x) := by
  intro g σr σl x
  let pub := Cfg.one T t (c' (τ a)) p tk
  have sdD := sdG.trans pre.seen.2.1
  have body : Supports (↑D : Set 𝔸) (c a) := fun π hπ =>
    (hc π (fun i hi => hπ i (sdD hi)) a).trans (congrArg c (ha π hπ))
  have reader : (Tree.rmap τ : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) =
      fun z => Tree.ret (Sum.map id τ z) := by funext z; cases z <;> rfl
  have read : FunSupports (↑D : Set 𝔸)
      (Tree.rmap τ : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) := by
    rw [reader]
    intro π hπ z
    exact (Tree.smul_ret π _).trans (congrArg Tree.ret (read_supported ht π (fun i hi => hπ i (sdD hi)) z))
  have start := pre.known.start
  have lazyKnown : Known (Env.lazyOf M sem E G R F) D σl (Sum.inl x) :=
    start.known ((Tree.supports_bind body read).mono (Set.union_subset subset_rfl subset_rfl))
  have orig : Start (SSA.Vc314fd3e.SC.Pool.Env.goOn M sem E F (Tree.go c)) D T t p tk
      (x.pool, g, o) := by
    obtain ⟨empty, hp, ho, _⟩ := LzSt.supports_iff.mp (supports_lzOf pre.known.state)
    exact ⟨goNamed, start.id, start.tbl, start.part, start.tok,
      fun π hπ => Prod.ext (empty π hπ) (Prod.ext (hp π hπ) (ho π hπ))⟩
  have guarded : PreStart M sem E G R F D σl g (SSA.Vc314fd3e.SC.Pool.LibSt.noFree o) D := by
    have k := SSA.V15c66f83.SC.Pool.known_noFree lazyKnown
    have nd := (LzSt.supports_iff.mp (supports_lzOf k.state)).2.2.1
    obtain ⟨s, h1, h2, _⟩ := pre.libConf
    exact
      { pre with
        known := k
        seen := ⟨subset_rfl, pre.seen.2.1, nd, pre.seen.2.2.2⟩
        conf := ⟨D, lazyKnown.pool, Finset.disjoint_empty_right _⟩
        libConf := ⟨s, h1, h2, Finset.disjoint_empty_right _⟩
        tkFree := Finset.disjoint_empty_right _
        gFree := Finset.disjoint_empty_right _
        oldTok := fun w h => pre.oldTok w (fitsAt_one_iff.mp h) }
  have round : RoundPool (Sum.map id τ) σr σl := by
    refine ⟨fun b => ?_, fun _ => rfl, rfl, rfl⟩
    unfold σl σr
    rw [reader]
    by_cases h : b = t
    · subst b
      simp only [Cfg.one, FMap.val_single_self, Option.map_some]
    · simp only [Cfg.one, FMap.val_single_of_ne h, Option.map_none]
  -- The body may name an unmade stand-in. Keys and slots are independent
  -- of the body, so we can read their support from the public round.
  obtain ⟨s, pubSup, dis⟩ := pre.conf
  have keys : Disjoint (σl.pool.dom ∪ σl.out.dom ∪ σl.lk.dom ∪ σl.th.dom) o.free := by
    obtain ⟨locks, threads⟩ := Tbl.supports_iff.mp (Cfg.supports_iff.mp pubSup).1
    exact dis.mono_left (Finset.union_subset
      (Finset.union_subset (Cfg.ids_subset (σ := pub) pubSup) (FMap.dom_subset_of_supports locks))
      (FMap.dom_subset_of_supports threads))
  have slots : ∀ i ∈ σl.slots, Disjoint (tkn (σl.part g i)) o.free := by
    intro i hi
    by_cases env : i = .env
    · subst i; exact pre.tkFree
    have same : σl.part g i = pub.part g i := by
      cases i with
      | thr b =>
        have e : b = t := Finset.mem_singleton.mp (Cfg.thr_mem_slots.mp hi)
        subst b
        have hl : σl.pool.val t = some (Tree.bind (c a) (Tree.rmap τ), p) := FMap.val_single_self _ _
        have hr : pub.pool.val t = some (c' (τ a), p) := FMap.val_single_self _ _
        rw [Cfg.part_thr_of hl, Cfg.part_thr_of hr]
      | _ => rfl
    rw [same]
    exact dis.mono_left ((tkn_subset_supp _).trans (SSA.V2d0080c6.SC.Pool.PEMove.supp_slot pubSup hi env))
  have free := (LibSt.supports_iff.mp pre.seen.2.2.1).2.2.2.1
  obtain ⟨w, hw⟩ := fit
  refine ⟨⟨sdG, pre.seen.2.1, ?_, w, fitsAt_one_cast hw⟩, guarded, ?_⟩
  · exact ⟨T, t, a, p, tk, rfl, mem, fun π hπ => (Tree.smul_ret π a).trans (congrArg Tree.ret (ha π hπ)),
      start.id, stopOk_empty _, pre.conf⟩
  exact SSA.Vf590ad4c.SC.Pool.fwdStartOk E own G R F (Sum.map id τ) (Tree.go c) D σr σl g o D
    round rfl guarded lazyKnown pre.libConf pre.tkFree pre.gFree keys slots free
    ⟨w, fitsAt_one_iff.mp hw⟩ rfl (orig.known body)

end Proofs
end SSA.Pool.StageLink
