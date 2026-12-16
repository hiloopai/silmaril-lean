module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms

/-! Five observations up to a permutation fixing the initial names.
Extends Neel Krishnaswami's `PoolShows` proof method to joint deadlock. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {D D' G : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}
  {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

structure Shows (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop where
  four : ShLeB387 M sem E G u v
  stuck : Known E v.1 v.2.1 v.2.2 → ∀ q', StuckAt M sem E u.1 u.2.1 u.2.2 q' →
    ∃ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) ∧ StuckAt M sem E v.1 v.2.1 v.2.2 (π • q')

namespace Shows

theorem refl (G : Finset 𝔸) (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Shows M sem E G u u :=
  ⟨ShLeB387.refl G u, fun _ _ hit => ⟨1, fun _ _ => rfl, by rwa [one_smul]⟩⟩

theorem of_pool (h : Observations.PoolOrder M sem {Observations.dead} E D σ σ' q) :
    Shows M sem E G (D, σ, q) (D, σ', q) :=
  ⟨ShLeB387.of_poolLe h.base, fun _ q' hit =>
    ⟨1, fun _ _ => rfl, by rw [one_smul]; exact h.extra _ rfl q' hit⟩⟩

theorem trans (h : Shows M sem E G u v) (k : Shows M sem E G v w)
    (kn : Known E v.1 v.2.1 v.2.2) : Shows M sem E G u w := by
  refine ⟨h.four.trans k.four, fun kw q' hit => ?_⟩
  obtain ⟨π, fix, hr⟩ := h.stuck kn q' hit
  obtain ⟨ρ, fix', hr'⟩ := k.stuck kw _ hr
  exact ⟨ρ * π, fun a ha => by rw [FinPerm.mul_apply, fix a ha, fix' a ha], by rwa [mul_smul]⟩

theorem of_runsFirst {Y : Type u} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {k : Y → Tree (thrSigF 𝔸 Fml S).R X} (h : First M sem E s D σ q c k) (hG : G ⊆ D)
    (hle : ∀ D₁ y p', TRun M sem E s k c (D, σ, q) y (D₁, σ.setThr s (k y) p', q) →
      Shows M sem E G (D₁, σ.setThr s (k y) p', q) v) : Shows M sem E G (D, σ, q) v := by
  refine ⟨ShLeB387.of_runsFirst h.runs hG (fun _ _ _ run => (hle _ _ _ run).four), ?_⟩
  rintro kn q' ⟨K, τ, path, live, hd⟩
  obtain ⟨_, _, _, _, run, rest, dead⟩ := h.dead path hd
  exact (hle _ _ _ run).stuck kn q' ⟨_, τ, rest, live, dead⟩

variable (hw : NomSepAlg.W1 𝔸 W)
include hw

theorem of_reach (path : (sys M sem E).Reach v w) (h : Shows M sem E G u w) : Shows M sem E G u v := by
  refine ⟨ShLeB387.of_reach path h.four, fun kn q' hit => ?_⟩
  obtain ⟨π, fix, K, τ, rest, live, hd⟩ := h.stuck (Known.reach hw path kn) q' hit
  exact ⟨π, fix, K, τ, path.trans rest, live, hd⟩

theorem of_lead
    {R : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (sim : (sys M sem E).Lead (sys M sem E) R (Shows M sem E G))
    (same : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (progress : ∀ x y, (sys M sem E).Reach u x → R x y → ¬ (sys M sem E).Dead x)
    (rel : R u v) : Shows M sem E G u v := by
  refine ⟨ShLeB387.of_lead sim same (fun _ _ s => s.four) rel, ?_⟩
  rintro kn q' ⟨K, τ, path, live, dead⟩
  rcases sim.reach rel path with ⟨_, _, related⟩ | ⟨_, _, _, pre, sw, tail⟩
  · exact (progress _ _ path related dead).elim
  · exact (of_reach hw pre sw).stuck kn q' ⟨K, τ, tail, live, dead⟩

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
include he hs

theorem fewer (h : Shows M sem E G u (D, σ, q)) (sub : D' ⊆ D) : Shows M sem E G u (D', σ, q) := by
  refine ⟨h.four.fewer sub, fun kn q' hit => ?_⟩
  obtain ⟨π, fix, K, τ, rest, live, hd⟩ := h.stuck (kn.mono sub) q' hit
  obtain ⟨⟨K', τ', r⟩, path, _, same⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).reach
    (u := (D, σ, q)) (v := (D', σ, q)) ⟨sub, rfl⟩ rest
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨π, fix, K', _, path, live, dead_names hw he hs (Known.reach hw path kn) hd⟩

omit hw in
theorem dead_smul {π : FinPerm 𝔸} (named : E.Named G) (fix : ∀ a ∈ G, π a = a)
    (hd : (sys M sem E).Dead (D, σ, q)) :
    (sys M sem E).Dead (D.map π.toEmbedding, π • σ, π • q) := by
  apply (sys_smul he hs named (π := π⁻¹) (fun a ha => FinPerm.inv_apply_of_fixes (fix a ha))).dead _ hd
  simp only [stSmul, FinPerm.map_map_inv, inv_smul_smul]

theorem rename (named : E.Named G) (kn : Known E D σ q) (sub : G ⊆ D)
    {π : FinPerm 𝔸} (fix : ∀ a ∈ G, π a = a) (s : Finset 𝔸) :
    Shows M sem E G (D, σ, q) (D.map π.toEmbedding ∪ s, π • σ, π • q) := by
  refine ⟨ShLeB387.rename hw he hs named kn sub fix s, ?_⟩
  rintro kn' q' ⟨K, τ, run, live, hd⟩
  have init : MoreRel E G s (D, σ, q) (D.map π.toEmbedding ∪ s, π • σ, π • q) :=
    ⟨sub, kn, π, fix, rfl⟩
  obtain ⟨_, run', _, _, ρ, fix', rfl⟩ := (more_sim hw he hs named s).reach init run
  exact ⟨ρ, fix', _, _, run', by simpa [Cfg.smul_pool, FMap.smul_dom] using live,
    dead_names hw he hs (Known.reach hw run' kn') (dead_smul he hs named fix' hd)⟩

theorem more (kn : Known E D σ q) (g : G ⊆ D) (sub : D ⊆ D') :
    Shows M sem E G (D, σ, q) (D', σ, q) := by
  have h := rename hw he hs kn.env kn (Finset.Subset.refl _) (π := 1) (fun _ _ => rfl) D'
  rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul, Finset.union_eq_right.2 sub] at h
  refine ⟨h.four.mono g, fun kn' q' hit => ?_⟩
  obtain ⟨π, fix, run⟩ := h.stuck kn' q' hit
  exact ⟨π, fun a ha => fix a (g ha), run⟩

theorem pool (h : Shows M sem E D (D, σ, q) (D, σ', q)) (kn : Known E D σ' q) :
    Observations.PoolOrder M sem {Observations.dead} E D σ σ' q := by
  refine ⟨h.four.poolLe he hs kn, ?_⟩
  rintro _ rfl q' hit
  obtain ⟨π, fix, K, τ, run, live, hd⟩ := h.stuck kn q' hit
  have hr : (sys M sem E).Reach (D, σ', q) (K, π • (π⁻¹ • τ), π • q') := by rwa [smul_inv_smul]
  obtain ⟨_, path⟩ := reach_rename he hs kn fix hr
  have d := dead_smul he hs kn.env (π := π⁻¹) (fun a ha => FinPerm.inv_apply_of_fixes (fix a ha)) hd
  rw [inv_smul_smul] at d
  exact ⟨_, _, path, by simpa [Cfg.smul_pool, FMap.smul_dom] using live,
    dead_names hw he hs (Known.reach hw path kn) d⟩

end Shows

end SSA.Refinement.Reorder.Proofs
