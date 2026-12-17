module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Separated
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms

/-!
# Progress at cofinal finite batches

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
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

/-- Use the actual square either on a terminal pool or with a named
guess. In both cases advance through a real mark in the target. -/
theorem progress_at (H : Square M sem J J' sd c c' τ)
    (points : Checkpoints M sem J sd c τ)
    (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) : Progress H E t D_R σ q := by
  let F := fun _ : E.Q => False
  have f : Invariant sd F := fun _ _ _ h => h
  obtain ⟨g₁, side⟩ := split_sideD16 hB.thr hB.good.fits
  obtain ⟨n, hn⟩ := inf_ready H hB side hi
  let R := E.resume M sem (Tree.go c) F
  have en := (hB.known.env.mono hB.sub).resume H.hW H.hM H.hE H.hI H.hsem H.hcs.resume hB.base
    (F := F) (fun _ _ _ h => h)
  have sr := safeD_roundsRev H.hcs H.hc n hB.base hB.supL hB.memL
  have start : Start R D σ.toTbl t p (σ.tok.val t) (σ.sansD16 t, g₁, q) :=
    Known.start ⟨en, hB.sup_one sr.supports, hB.sup_state side⟩
  have safeEntry : supp a ⊆ D := supp_subset fun π hπ =>
    Tree.ret_inj ((Tree.smul_ret π a).symm.trans (hB.supL π hπ))
  obtain ⟨m, hm, clear⟩ := points D a p (Finset.union_subset hB.base safeEntry) hB.memL.1 R _ t _ _ start
    (split_fitsD16 hB.thr hB.good.fits side _) n
  rcases (pause (J := ∅) (τ := τ)).inf (hn m hm) with same | ⟨v, i, z, pref, edge, cut, tail⟩
  · exact progress_of_guess H hB side (.inl ((include_paused (J := Allowed J D τ)).inf rfl same))
  obtain ⟨s, x, r, g, out, flag, eqz, sides, replay⟩ := cut
  have fl := flag.resolve_right id
  have pre := unpause pref
  have rounds := safeD_roundsRev H.hcs H.hc m hB.base hB.supL hB.memL
  have kept := KeptRev.reach (E := E.loop M sem c F) (sumPost_mono H.hJ) pre
    (kept_oneD16 (split_fitsD16 hB.thr hB.good.fits side _) rounds)
  obtain ⟨st, mem⟩ := kept.out s _ _ out
  subst s
  obtain ⟨v₁, v₂, r₁, mark, r₂⟩ := gate_marked pre rfl fl
  rcases clear v₁ v₂ v.1 v.2.1 v.2.2.1 x r r₁ mark r₂ out with done | sep
  · exact progress_of_end H hB side pref fl done out mem.1 edge eqz (sides _) (.inl tail)
  -- Replay the prefix with a reserve chosen at this cut. The source
  -- can guess the renamed input using only the reserve, image and part.
  obtain ⟨B, y, ρ, apart, hy, eq, names, fix, rp, res, peer, tree⟩ :=
    separated_entry H hB.base mem.1 sep z.1
  let U := D ∪ B
  have allow : (y, r) ∈ Allowed J U τ := ⟨hy, by rw [eq]; exact names⟩
  have vz := reach_names (Sys.Reach.move edge)
  have before := pad_reach (pausedNamed H hB f) pref (apart.mono_right vz)
  obtain ⟨_, path, rfl⟩ := (include_paused (J := Allowed J U τ)).reach rfl before
  let w := next v (z.1 ∪ B) i t r g (Tree.dagger c y)
  have accept := replay B (Allowed J U τ) y allow eq
  apply progress_of_guess H (grow H hB (show D ⊆ U from Finset.subset_union_left)) side
  apply Win.pre (path.trans (Sys.Reach.move accept))
  -- The only return has been consumed. From here the environments
  -- with a fixed continuation and a guessed continuation agree.
  have initial := kept_oneD16 (split_fitsD16 hB.thr hB.good.fits side _)
    (safeD_roundsRev H.hcs H.hc m (hB.base.trans (show D ⊆ U from Finset.subset_union_left))
      (hB.supL.mono (Finset.coe_subset.mpr Finset.subset_union_left))
      (H.hJ D U Finset.subset_union_left hB.memL))
  have alive := KeptRev.reach (E := Choose M sem E (Allowed J U τ) c τ F) (sumPost_mono H.hJ)
    (path.trans (Sys.Reach.move accept)) initial
  have absent : w.2.1.pool.val t = none := by
    obtain ⟨_, fit⟩ := kept.good.fits
    exact FMap.not_mem_dom_iff.mp fun h => Finset.disjoint_left.mp fit.out h (FMap.mem_dom_of_eq_some out)
  have no : ∀ j, w.2.1.out.val j = none := by
    intro j
    by_cases e : j = t
    · subst j
      exact FMap.val_erase_self _ _
    · change (v.2.1.out.erase t).val j = none
      rw [FMap.val_erase_of_ne _ e]
      cases h : v.2.1.out.val j with
      | none => rfl
      | some u => exact (e (kept.out j u.1 u.2 h).1).elim
  apply choose_gone (alive.gone absent no)
  -- One permutation suffices at the cut. The suffix can change its
  -- future allocations to avoid the reserve.
  have k := roundKnown H hB H.hcs f side rounds.supports
  have toz := pre.trans (Sys.Reach.move edge)
  have kz := Known.reach H.hW toz k
  have success := catch_inf H.hW H.hE H.hsem k.env (Dp := z.1 ∪ B) (reach_names toz) kz fix tail
  have aligned := next_smul (U := z.1) (V := z.1 ∪ B) (i := i) (hB.known.env.mono hB.sub)
    fix start.id rp res peer tree sides
  rw [← eqz] at aligned
  have bit : z.2.2.2 = (v.2.2.2 || i) := congrArg (·.2.2.2) eqz
  rw [← bit] at aligned
  change (sys M sem (E.loop M sem c F)).Inf (z.1 ∪ B, ρ • z.2.1, (ρ • z.2.2.1, z.2.2.2)) at success
  exact .inl (Eq.mp (congrArg (sys M sem (E.loop M sem c F)).Inf aligned) success)

theorem infs_of_checkpoints (H : Square M sem J J' sd c c' τ)
    (points : Checkpoints M sem J sd c τ) {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J) (st : Start E D T t p o q)
    (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  obtain ⟨base, val⟩ := Finset.union_subset_iff.mp hd
  have sa : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
    supports_ret_selfD16 (supports_iff_supp.mpr val)
  have ma : (a, p) ∈ Machine.namesPost J D := ⟨hx, st.part⟩
  exact infs_of_progress H (progress_at H points) base sa (supports_ret_image H.hτs base sa)
    rfl ma (H.hτJ _ _ _ ma) st fit yes

end Proofs

end SSA.Pool.UniformSwap
