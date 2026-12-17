module

public import Silmaril.SSA.Refinement.UniformSwap.Entry.Thms
public import Silmaril.SSA.LocalDivergence.Orbits.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms

/-!
# Eliminate autonomous isolation in a live pool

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

namespace Proofs

theorem not_autonomous (H : Square M sem J J' sd c c' τ)
    (rev : ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J D → LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (hf : LocalDivergence.FiniteBranching M sem (Y ⊕ A'))
    {x : A} {p : Part 𝔸 W Fml} {a : 𝔸} (hx : (x, p) ∈ J) (ha : a ∉ sd ∪ supp (τ x) ∪ supp p) :
    ¬ Signal.autonomous.isolates M sem (Tree.dagger c) sd x p a := by
  rintro ⟨E, act, q, t, D, σ, hd, known, good, ht, yes, no⟩
  let _ := act
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset D
  let y := FinPerm.swap a b • x
  obtain ⟨hy, same, names⟩ := H.swap_entry hx hd ha hb
  have sub := Finset.subset_insert b D
  obtain ⟨⟨base, sx⟩, part⟩ := (Finset.union_subset_iff.trans
    (and_congr Finset.union_subset_iff Iff.rfl)).mp (hd.trans sub)
  have sy := names.trans (Finset.insert_subset (Finset.mem_insert_self b D)
    ((Finset.erase_subset a _).trans sx))
  have sy' : Supports (↑(insert b D) : Set 𝔸) (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R A) :=
    supports_ret_selfD16 (supports_iff_supp.mpr sy)
  have route := LeRev.unif' H.toUnifHypRev rev base sy' ⟨hy, part⟩
  rw [same] at route
  have acc := Signal.pad H.hW H.hE H.hsem known yes b
  have g := good.mono sub
  have k := known.mono sub
  have gp : Good M sem (insert b D) σ (E.part q) :=
    ⟨g.fits, fun t u p h => (g.safe t u p h).toPinned⟩
  let ρ := σ.setThr t (Tree.dagger c' (τ x)) p
  have div : (sys M sem E).Div (insert b D, ρ, q) :=
    LocalDivergence.transfer_div H.toUnifHypRev.toPinned
      (fun a b c d e f => LeRev.toPinned (H.round a b c d e f)) hf base
      (supports_ret_selfD16 (supports_iff_supp.mpr sx)) ⟨hx, part⟩ ht k gp acc.2
  have hr : ρ.pool.val t = some (Tree.dagger c' (τ x), p) := FMap.val_insert_self _ _ _
  have cmp := LeRev.poolLe H.hW H.hM H.hE H.hI H.hsem route (Finset.Subset.refl _) hr
    (k.setThr ht route.safe.supports) (GoodRev.setThr g ht route.safe (Finset.Subset.refl _) (stopOk_empty _))
  obtain ⟨Z, ν, path, tail⟩ := cmp.divAt q ⟨_, ρ, Sys.Reach.refl _, div⟩
  have dv : DivF M sem E (· = q) (insert b D, ρ.setThr t (Tree.dagger c y) p, q) :=
    ⟨_, path, rfl, tail⟩
  rw [show ρ = σ.setThr t (Tree.dagger c' (τ x)) p from rfl, Cfg.setThr_setThr] at dv
  exact no b hb ⟨yes.1, DivF.div (fun _ he => he.symm ▸ yes.1) dv rfl⟩

end Proofs

end SSA.Pool.UniformSwap
