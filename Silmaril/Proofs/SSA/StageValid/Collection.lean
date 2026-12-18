module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreStart.Defs
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong4.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! Reachability and validity at a lazy collection in Neel Krishnaswami's SC model.
See `docs/ssa/ssa-v2/comparisons/stage-valid.md`. -/

public section

universe u

namespace SSA.Pool.StageValid

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml Y Z : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {G D sn B N : Finset 𝔸} {g p whole : Part 𝔸 W Fml}
  {σ σ' : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y E.Q}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {t root : 𝔸} {z : Z} {tk : Option Fml}

namespace Proofs

theorem sound_safeActs {L : Env 𝔸 W Fml Z} {v w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q}
    (h : Sound M sem L v) (path : (sys M sem L).Reach v w) : SafeActs M w.2.1 := by
  intro t k a κ p ht bad
  exact (h.reach path).here.nofault ⟨t, _, p, ht, ThrFault.of_step_none bad⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] in
theorem cont_fits {g' : Part 𝔸 W Fml} (fit : FitsAt sem σ g whole)
    (mv : Move sem σ g (.cont t z p tk) σ' g') : FitsAt sem σ' g' whole := by
  obtain ⟨out, _, ⟨_, token, join⟩, rfl⟩ := mv.cont_inv
  exact ⟨Cfg.bigJoin_cont fit.prod out token join, fit.agree, fit.good,
    fit.out.mono_right (Finset.erase_subset _ _)⟩

theorem whole_subset (pre : PreStart M sem E G R F D σ g o sn) (fit : FitsAt sem σ g whole) :
    supp (𝔸 := 𝔸) whole.1 ⊆ D := by
  have shown : (Env.lazyOf M sem E G R F).part (.inl (LzSt.start S Y g o sn)) = g :=
    LzSt.shown_start _ _ _
  exact pre.known.supp_whole (shown.symm ▸ fit)

theorem cont_move (pre : PreStart M sem E G R F D σ g o sn)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    (sys M sem (Env.lazyOf M sem E G R F)).move (D, σ, .inl (LzSt.start S Y g o sn)) false
      (D ∪ N ∪ supp (𝔸 := 𝔸) whole.1, σ', .inl x) := by
  let L := Env.lazyOf M sem E G R F
  let l := MvLbl.cont t z p tk
  obtain ⟨eq, _, _, _, _, wait, _, _, _, seen, _⟩ := LzThr.cont_start cont
  obtain ⟨s, hs, off⟩ := pre.conf
  have sub : l.names ⊆ D := mv.given_subset pre.known.pool
  have noFree : Disjoint l.names o.free := off.mono_left (mv.given_subset hs)
  have permit : L.move (.inl (LzSt.start S Y g o sn)) B N l false (.inl x) := by
    refine ⟨.inl ⟨cont, (fun e => nomatch e), noFree⟩, Finset.disjoint_empty_right _, ?_, ?_,
      fun _ _ h => nomatch h⟩
    · rw [wait]
      exact fresh.symm.mono_left sub
    · rw [seen, eq]
      exact Finset.subset_union_right.trans Finset.subset_union_left
  have shown : L.part (.inl (LzSt.start S Y g o sn)) = g := LzSt.shown_start _ _ _
  exact EMove.mk (shown.symm ▸ fit) permit (shown.symm ▸ mv) ⟨whole, cont_fits fit mv⟩
    (fresh.mono_right (Finset.union_subset subset_rfl (whole_subset pre fit)))

theorem suffix {Post : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (valid : Valid M sem (Env.lazyOf M sem E G R F) Post Sp root
      (D, σ, .inl (LzSt.start S Y g o sn)))
    (pre : PreStart M sem E G R F D σ g o sn) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    let L := Env.lazyOf M sem E G R F
    let w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q := (D ∪ N ∪ supp (𝔸 := 𝔸) whole.1, σ', .inl x)
    t = root ∧ (z, p) ∈ Post D ∧ Gone t w ∧
      ∀ v, (sys M sem L).Reach w v → v.2.1.out = FMap.empty ∧ SafeActs M v.2.1 := by
  intro L w
  obtain ⟨pending, _, _, drop⟩ := mv.cont_inv
  obtain ⟨he, post⟩ := valid.here.2.out _ _ _ pending
  have hout := FMap.mem_dom_iff.mpr ⟨_, pending⟩
  have id := Cfg.ids_subset pre.known.pool (Finset.mem_union_right _ hout)
  have gone : Gone t w := by
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ id), ?_, ?_⟩
    · change σ'.pool.val t = none
      rw [mv.pool_eq]
      exact FMap.val_eq_none (Finset.disjoint_left.mp pre.outThr hout)
    · change σ'.out.val t = none
      rw [drop]
      exact FMap.val_erase_self _ _
  have next := valid.tr (.inr ⟨false, cont_move pre fit cont mv fresh⟩)
  subst root
  exact ⟨rfl, post, gone, fun v hr =>
    ⟨FMap.ext_val (funext (next.noOut gone v hr)), sound_safeActs next.sound hr⟩⟩

end Proofs
end SSA.Pool.StageValid
