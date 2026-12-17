module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.FreshWorld.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.FreshWorld.Transport
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Swap.Replace

/-!
# Test a fresh spelling beside all the live peers

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact.FreshWorld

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

variable {p : Part 𝔸 W Fml} {D : Finset 𝔸}

namespace Proofs

variable {G : Finset 𝔸} {x y : A} {i j : 𝔸}
  (H : RunSquare M sem J J' sd c c' τ)
  (back : ∀ D x p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) →
    (x, p) ∈ Machine.namesPost J D → LeRet M sem D (c' (τ x)) (Tree.bind (c x) (Tree.rmap τ)) p)
  (no : ¬ Obstruction M sem J sd c τ)
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {σ : Cfg 𝔸 S W Fml Y} {t : 𝔸} {q : E.Q}

include H back in
private theorem sound_at (base : sd ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
    (mx : (x, p) ∈ Machine.namesPost J D) (my : (y, p) ∈ Machine.namesPost J D) (eq : τ y = τ x)
    (ht : σ.pool.val t = some (Tree.dagger c x, p)) (k : Known E D σ q) (s : Sound M sem E (D, σ, q)) :
    Known E D (σ.setThr t (Tree.dagger c y) p) q ∧ Sound M sem E (D, σ.setThr t (Tree.dagger c y) p, q) := by
  have rev := LeRet.unif'_runs H.toUnifHypR back base (Machine.supports_ret_of_supp sx) mx
  have cmp := showsFin_unif_runs H.toUnifHypR H.round base (Machine.supports_ret_of_supp sy) my
  have valid := H.toUnifHypR.valid_dagger base (Machine.supports_ret_of_supp sy) my
  obtain ⟨_, _, _, fits⟩ := replace_start ht s.here.fits
  have mid := rev.shows.sound_back H.hW H.hM H.hE H.hI H.hsem subset_rfl rev.valid
    (FMap.val_insert_self _ _ _) (k.setThr ht rev.valid.sup) (fits _).2 (stopOk_empty _)
    (by rwa [Cfg.setThr_setThr, Cfg.setThr_self ht])
  rw [eq] at cmp
  exact ⟨k.setThr ht valid.sup, cmp.sound_back H.hW H.hM H.hE H.hI H.hsem subset_rfl valid
    (FMap.val_insert_self _ _ _) (k.setThr ht valid.sup) (fits _).2 (stopOk_empty _)
    (by rwa [Cfg.setThr_setThr])⟩

include H no in
/-- The split observer puts the peers in its changing state, *not*
its permanent parameters. Split before reserving the probe, merge
afterwards. The compound pool changes only the distinguished tree. -/
private theorem split_test (base : sd ⊆ G) (sub : G ⊆ D) (sx : supp x ⊆ D) (mx : (x, p) ∈ J)
    (hi : i ∈ privateNames G τ x p) (hj : j ∉ D)
    (env : E.Named G) (tid : t ∈ G) (tok : supp (σ.tok.val t) ⊆ G)
    (ht : σ.pool.val t = some (Tree.dagger c x, p)) (k : Known E D σ q) (safe : Sound M sem E (D, σ, q))
    (yes : Infs M sem E D σ q) :
    Infs M sem E (insert j D) (σ.setThr t (Tree.dagger c (FinPerm.swap i j • x)) p) q := by
  obtain ⟨g, side, fit, rest⟩ := replace_start ht safe.here.fits
  let r := ((σ.dropThr t).dropTok t).withTbl Tbl.nil
  have rs : Supports (↑D : Set 𝔸) r :=
    Cfg.supports_withTbl (Cfg.supports_dropTok (Cfg.supports_dropThr k.pool (sub tid)) (sub tid)) Tbl.supports_nil
  have gs := Cfg.supports_prod rs (supports_iff_supp.mpr (env.supp_part sub k.state)) side
  let L := E.beside M sem fun _ => False
  have n : L.Named G := env.beside H.hW H.hM H.hE H.hI H.hsem fun _ _ _ h => h
  have st : Start L D σ.toTbl t p (σ.tok.val t) (r, g, q) :=
    ⟨n.mono sub, sub tid, Cfg.supports_tbl k.pool, (Cfg.supports_thr k.pool ht).2.2,
      fun _ e => (Cfg.supports_tok k.pool e).2, supports_pair rs (supports_pair gs k.state)⟩
  let s : Test sem sd c τ x p :=
    ⟨L, inferInstance, G, D, σ.toTbl, t, σ.tok.val t, (r, g, q), i, base, sub, sx, hi, n, tid, tok, st, fit⟩
  let w := Tree.dagger c (FinPerm.swap i j • x)
  let atTree := fun (V : Finset 𝔸) (a : Tree (thrSigF 𝔸 Fml S).R Y) =>
    (V, Cfg.one σ.toTbl t a p (σ.tok.val t), r, g, q)
  have relate (V) (inc : D ⊆ V) (a) : JRel sem E (V, σ.setThr t a p, q) (atTree V a) :=
    .mk (rest a).1 side (rest a).2 subset_rfl ((Cfg.ids_subset rs).trans inc)
  have init := relate D subset_rfl (Tree.dagger c x)
  rw [Cfg.setThr_self ht] at init
  have inf := (split_sim_sound H.hW).inf ⟨init, rfl, safe⟩ yes
  have win : s.marked M := inf_beside_iff.mpr (Sys3.inf_apart_false_iff.mpr inf)
  have hit : s.moved M j := by
    by_contra fail
    exact no ⟨x, p, mx, s, win, fun _ hk h => fail (change_probe s H hk hj h)⟩
  have moved := (moved_iff s H hj).mp hit
  have live : (W3 M sem E).joined.Inf (atTree (insert j D) w) :=
    Sys3.inf_apart_false_iff.mp (inf_beside_iff.mp moved)
  exact (merge_sim H.hW H.hM).inf (relate (insert j D) (Finset.subset_insert _ _) w) live

include H back no in
theorem carry (base : sd ⊆ G) (sub : G ⊆ D) (hi : i ∉ G) (hj : j ∉ D)
    (arg : sd ∪ supp x ⊆ D) (e : (x, p) ∈ Machine.namesPost J D) (ok : PrivateSwap sd τ x p i j) :
    Contact.Proofs.Carries M sem G D (insert j D) (Tree.dagger c x) (Tree.dagger c (FinPerm.swap i j • x)) p := by
  intro E _ σ t q env tid tok ht known sound yes
  have privateG : i ∈ privateNames G τ x p := by
    obtain ⟨hit, out⟩ := Finset.mem_sdiff.mp ok.1
    refine Finset.mem_sdiff.mpr ⟨hit, ?_⟩
    simp only [Finset.mem_union, not_or] at out ⊢
    exact ⟨⟨hi, out.1.2⟩, out.2⟩
  have sx := Finset.subset_union_right.trans arg
  have inc : D ⊆ insert j D := Finset.subset_insert _ _
  have mem : (x, p) ∈ Machine.namesPost J (insert j D) := ⟨e.1, e.2.trans inc⟩
  obtain ⟨eq, other, sy, _⟩ := swap_data H (arg.trans inc) (Finset.mem_insert_self ..) mem ok
  obtain ⟨k, safe⟩ := sound_at H back ((base.trans sub).trans inc) (sx.trans inc) sy mem other eq ht
    (known.mono inc) (sound.mono inc)
  exact ⟨k, safe, split_test H no base sub sx e.1 privateG hj env tid tok ht known sound yes⟩

end Proofs
end SSA.Pool.UniformSwap.Contact.FreshWorld
