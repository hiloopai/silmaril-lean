module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Swap.Replace
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Target
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Prefix

/-!
# Reconstruct a continuation from single-name comparisons

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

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
open UniformSwap.Proofs

variable (H : RunSquare M sem J J' sd c c' τ) (same : SwapInvariant M sem J sd c τ)
  (hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

include H hB in
/-- This prefix is still on the source side. Read it in the
combined pool to get soundness at the exact handoff. -/
private theorem merged_prefix {m : ℕ} {v : GState S E A}
    (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    (pre : (sys M sem (E.loop M sem c fun _ => False)).Reach
      (here E D σ t (Tree.rounds c m a) p g₁ q) v) :
    ∃ d ρ z, BRel sem E (Tree.go c) (v.1, v.2.1, v.2.2.1) (d, ρ, z) ∧
      Sound M sem E (d, ρ, z) ∧ Known E d ρ z := by
  have valid := H.toUnifHypR.valid_dagger hB.base hB.supL hB.memL
  have known := (hB.known.mono hB.sub).setThr hB.thr valid.sup
  have cmp := showsFin_unif_runs H.toUnifHypR H.round hB.base hB.supL hB.memL
  rw [show τ a = b from hB.eq] at cmp
  obtain ⟨_, _, _, fits⟩ := replace_start hB.thr hB.fits
  have sound := cmp.sound_back H.hW H.hM H.hE H.hI H.hsem (Finset.Subset.refl D) valid
    (FMap.val_insert_self _ _ _) known (fits _).2 (stopOk_empty _)
    (by rw [Cfg.setThr_setThr, Cfg.setThr_self hB.thr]; exact hB.sound.mono hB.sub)
  have br := split_brelD16 (d := Tree.go c) hB.thr hB.fits side (Finset.Subset.refl D) hB.ids (Tree.rounds c m a)
  rw [← Tree.dagger_rounds] at br
  obtain ⟨_, path, rfl⟩ := (gate_sim (E₀ := E.resume M sem (Tree.go c) fun _ => False) _).reach rfl pre
  obtain ⟨⟨d, ρ, z⟩, walk, rel⟩ := (resume_merge H.hW H.hM).reach br (reach_resume_iff.mp path)
  exact ⟨d, ρ, z, rel, sound.reach walk, Known.reach H.hW walk known⟩

include H same hB in
/-- There is no test for whether the children drain or expose
names. We use a marked suffix from the changed parent instead. -/
private theorem advance_swap
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) : Advances H E t D_R σ q := by
  obtain ⟨g₁, side⟩ := split_sideD16 hB.thr hB.fits
  obtain ⟨m, past⟩ := ready H hB side hi
  rcases (pause (J := ∅) (τ := τ)).inf (past m le_rfl) with win | ⟨v, i, z, pref, edge, cut, tail⟩
  · have path := (log_sim D).inf (v := logAt D _) ⟨D, Finset.Subset.refl _, rfl⟩ win
    apply target_progress H hB side m
    apply (project_log (J := J) ∅ ∅).inf _ path
    exact ⟨rfl, prel_singleD16 _ _ _ _ rfl, ⟨by simp only [Finset.union_empty]; rfl, Set.empty_subset _⟩, trivial⟩
  obtain ⟨u, x, r, g, out, marked, eqz, sides, replay⟩ := cut
  have pre := unpause pref
  have rounds := source_rounds H hB m
  have k := round_known (F := fun _ => False) H hB H.hcs (fun _ _ _ h => h) side rounds.sup
  have kept := (rounds.valid H.hW (Finset.Subset.refl _) k.start (stopOk_empty _)
    (split_fitsD16 hB.thr hB.fits side _)).reach pre
  obtain ⟨uid, mem⟩ := kept.here.2.out u _ _ out
  subst u
  have only : ∀ u ∈ v.2.1.out.dom, u = t := by
    intro u hu
    obtain ⟨⟨y, p⟩, h⟩ := FMap.mem_dom_iff.mp hu
    exact (kept.here.2.out u y p h).1
  have free : v.2.1.pool.val t = none := by
    obtain ⟨_, fit⟩ := kept.sound.here.fits
    exact FMap.not_mem_dom_iff.mp fun h => Finset.disjoint_left.mp fit.out h (FMap.mem_dom_of_eq_some out)
  have sub := reach_names (Sys.Reach.move edge)
  have dz := (reach_names pre).trans sub
  obtain ⟨_, sx, sr⟩ := Cfg.supports_out (Known.reach H.hW pre k).pool out
  have hx : supp x ⊆ z.1 := supp_subset fun π fix => Sum.inr.inj ((supports_iff_supp.mpr (sx.trans sub)) π fix)
  have img := supp_subset (H.hτs.apply_of (hB.base.trans dz) (supports_iff_supp.mpr hx))
  let F := sd ∪ supp (τ x) ∪ supp r
  have incl : F ⊆ z.1 := Finset.union_subset (Finset.union_subset (hB.base.trans dz) img) (sr.trans sub)
  obtain ⟨R, y, apart, eq, inv, names, cmp⟩ := freshen H same (supp x) (Finset.Subset.refl F)
    Finset.subset_union_right incl hx mem.1
  obtain ⟨_, _, _, br, sound, known⟩ := merged_prefix H hB side pre
  have yes := replace_suffix H br (marked.resolve_right id) out free only sides sound known sub apart
    (cmp _ (Finset.Subset.refl _)) (eqz ▸ tail)
  obtain ⟨_, log, U, du, rfl⟩ := (log_sim D).reach ⟨D, Finset.Subset.refl D, rfl⟩ pref
  let K := Allowed J (U ∪ R) τ
  have legal : (y, r) ∈ K := by
    refine ⟨inv, ?_⟩
    change supp y ⊆ U ∪ R ∪ supp (τ y) ∪ supp r
    rw [eq, show U ∪ R ∪ supp (τ x) ∪ supp r = U ∪ supp (τ x) ∪ supp r ∪ R by ac_rfl]
    exact names.trans (Finset.union_subset_union_left
      (Finset.union_subset_union_left (Finset.union_subset_union_left (hB.base.trans du))))
  have gone : Gone t (next v (z.1 ∪ R) i t r g (Tree.dagger c y)) :=
    ⟨Finset.mem_union_left _ (dz k.start.id), free, FMap.val_erase_self _ _⟩
  have win := project_after H hB log (apart.mono_right sub) side (Sys.Reach.move (replay R K y legal eq)) gone yes
  exact target_progress H (enlarged H hB Finset.subset_union_left) side m win

include H same in
theorem infs_of_swapInvariant
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  obtain ⟨base, names⟩ := Finset.union_subset_iff.mp hd
  have ma : (a, p) ∈ Machine.namesPost J D := ⟨hx, st.part⟩
  exact infs_of_advances H (advance_swap H same) base (Machine.supports_ret_of_supp names)
    (supports_ret_image H.hτs base (Machine.supports_ret_of_supp names)) rfl ma (H.hτJ _ _ _ ma) st fit yes

end Proofs
end SSA.Pool.UniformSwap.Contact
