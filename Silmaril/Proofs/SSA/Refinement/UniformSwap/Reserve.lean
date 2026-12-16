module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Boundary

/-!
# A reserve selected after the first return

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

/-- Inspect just the first right take of a winning run. If it occurs,
choose scratch names outside the *entire* prefix, and rekey the entry
in the merged pool before splitting off the siblings again. -/
theorem reserve (H : Square M sem J J' sd c c' τ) (fresh : NoIsolation M sem J sd c τ)
    (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hF : Invariant sd F) (mode : (F = fun _ => False) ∨ Halted E F)
    (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ)
    (win : Goal F (sys M sem (E.loop M sem c F)) (here E D σ t (Tree.rounds c m a) p g₁ q)) :
    ∃ U : Finset 𝔸, D ⊆ U ∧ Goal F (sys M sem (Choose M sem E (Allowed J U τ) c τ F))
      (here E U σ t (Tree.rounds c m a) p g₁ q) := by
  rcases Win.agree (pause (J := ∅) (τ := τ)) win with same | ⟨v, acc, z, pref, mv, cut, tail⟩
  · exact ⟨D, Finset.Subset.refl D, goal_transfer
      (Sys.XLe.of_sim (include_paused (J := Allowed J D τ)) (fun _ _ h => congrArg (·.2.2) h.symm) rfl) same⟩
  obtain ⟨s, x, r, g, out, fl, eqz, sides, replay⟩ := cut
  have pre := unpause pref
  have sr := safeD_roundsRev H.hcs H.hc m hB.base hB.supL hB.memL
  have known := Known.reach H.hW pre (roundKnown H hB H.hcs hF side sr.supports)
  have kept := KeptRev.reach (E := E.loop M sem c F) (sumPost_mono H.hJ) pre
    (kept_oneD16 (split_fitsD16 hB.thr hB.good.fits side _) sr)
  obtain ⟨st, mem⟩ := kept.out s _ _ out
  subst s
  have dom : ∀ i ∈ v.2.1.out.dom, i = t := by
    intro i hi
    obtain ⟨⟨u, y⟩, h⟩ := FMap.mem_dom_iff.mp hi
    exact (kept.out i u y h).1
  have absent : v.2.1.pool.val t = none := by
    obtain ⟨_, fit⟩ := kept.good.fits
    exact FMap.not_mem_dom_iff.mp fun h => Finset.disjoint_left.mp fit.out h (FMap.mem_dom_of_eq_some out)
  have vz : v.1 ⊆ z.1 := reach_names (Sys.Reach.move mv)
  have dv : D ⊆ v.1 := reach_names pre
  obtain ⟨_, hx, hr⟩ := Cfg.supports_out known.pool out
  have sx : supp x ⊆ v.1 := supp_subset fun π hπ => Sum.inr.inj ((supports_iff_supp.mpr hx) π hπ)
  -- Recover the merged source pool at the cut.
  have start := split_brelD16 (d := Tree.go c) hB.thr hB.good.fits side
    (Finset.Subset.refl D) hB.ids (Tree.rounds c m a)
  rw [Tree.rounds_go] at start
  obtain ⟨⟨V, ρ, e⟩, run, br⟩ := (resume_merge H.hW H.hM).reach start (resumeReach pre)
  have sub := (BRel.subD16 br).trans vz
  have kg := GoodRev.reach run (good H hB)
  have kn := Known.reach H.hW run ((hB.known.mono hB.sub).setThr hB.thr (safe H hB).supports)
  obtain ⟨ht, qe, old⟩ := BRel.take (D₂ := z.1) (D_L := z.1) br out absent dom (sides (Tree.dagger c x))
  change ρ.pool.val t = some (Tree.dagger c x, r) at ht
  change e = v.2.2.1.2.2 at qe
  subst e
  rw [Cfg.setThr_self ht] at old
  have br₀ : BRel sem E (Tree.go c) (z.1, z.2.1, z.2.2.1) (z.1, ρ, v.2.2.1.2.2) := by
    rw [eqz]
    exact old kg.fits vz (Finset.Subset.refl _)
  have gate : (F = fun _ => False) ∧ (v.2.2.2 || acc) = true ∨ Halted E F ∧ F v.2.2.1.2.2 := by
    rcases mode with rfl | stop
    · have f : v.2.2.2 = true := fl.resolve_right id
      exact .inl ⟨rfl, by rw [f, Bool.true_or]⟩
    · exact .inr ⟨stop, fl.elim (loop_flag stop.1 stop.2 pre (fun h => by cases h)) id⟩
  obtain ⟨test, enabled, yes⟩ := merged_signal H gate br₀ tail
  obtain ⟨R, y, avoid, hy, eq, sy, success⟩ := H.reserve_at fresh mem.1
    ((Finset.union_subset (Finset.union_subset (hB.base.trans dv) sx) hr).trans vz)
    (kn.mono sub) (kg.mono sub) ht yes
  let U := D ∪ R
  have allow : (y, r) ∈ Allowed J U τ := by
    refine ⟨hy, ?_⟩
    change supp y ⊆ U ∪ supp (τ y) ∪ supp r
    rw [eq]
    refine sy.trans (Finset.union_subset ?_ ?_)
    · exact Finset.union_subset_union_left (Finset.union_subset_union_left
        (hB.base.trans Finset.subset_union_left))
    · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  -- Re-execute the unchanged prefix at U and take the alternative entry.
  let w := next v (z.1 ∪ R) acc t r g (Tree.dagger c y)
  have replayed := pad_reach (pausedNamed H hB hF) pref (avoid.mono_right vz)
  obtain ⟨_, before, rfl⟩ := (include_paused (J := Allowed J U τ)).reach rfl replayed
  have edge := replay R (Allowed J U τ) y allow eq
  refine ⟨U, Finset.subset_union_left, Win.pre (before.trans (Sys.Reach.move edge)) ?_⟩
  have no : w.2.1.out.dom = ∅ := by
    change (v.2.1.out.erase t).dom = ∅
    rw [FMap.dom_erase]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      (Finset.mem_erase.mp hi).1 (dom i (Finset.mem_erase.mp hi).2)
  have alive := KeptRev.sys_move (E := E.loop M sem c F) (sumPost_mono H.hJ) kept mv
  have gone : KeptRev M sem t (fun _ => ∅) w.1 w.2.1 w.2.2.1.2.1 := by
    have samePool : z.2.1 = w.2.1 := congrArg (·.2.1) eqz
    have samePart : z.2.2.1.2.1 = w.2.2.1.2.1 := congrArg (·.2.2.1.2.1) eqz
    change KeptRev M sem t _ z.1 z.2.1 z.2.2.1.2.1 at alive
    rw [samePool, samePart] at alive
    have h := alive.gone absent (fun i => FMap.not_mem_dom_iff.mp (by simp [no]))
    exact ⟨h.good.mono (fun _ _ _ _ => subset_rfl) Finset.subset_union_left, fun s u p h' => h.out s u p h'⟩
  apply choose_gone gone
  obtain ⟨_, _, new⟩ := BRel.take (D₂ := w.1) (D_L := w.1) br out absent dom (sides (Tree.dagger c y))
  have pr : supp (τ x) ⊆ z.1 := supp_subset
    (H.hτs.apply_of ((hB.base.trans dv).trans vz) (supports_iff_supp.mpr (sx.trans vz)))
  have yr : supp y ⊆ z.1 ∪ R := sy.trans (Finset.union_subset_union_left
    (Finset.union_subset (Finset.union_subset ((hB.base.trans dv).trans vz) pr) (hr.trans vz)))
  have sy' := Machine.SafeDRev.dagger H.hcs H.hc (((hB.base.trans dv).trans vz).trans Finset.subset_union_left)
    (supports_ret_selfD16 (supports_iff_supp.mpr yr)) ⟨hy, (hr.trans vz).trans Finset.subset_union_left⟩
  have ng := GoodRev.setThr (kg.mono (sub.trans Finset.subset_union_left)) ht sy'
    (Finset.Subset.refl _) (stopOk_empty _)
  have br₁ := new ng.fits (vz.trans Finset.subset_union_left) (Finset.Subset.refl _)
  exact split_signal H (w := w) ng br₁ no enabled success

end Proofs

end SSA.Pool.UniformSwap
