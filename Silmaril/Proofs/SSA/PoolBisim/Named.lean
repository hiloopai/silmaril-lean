module

public import Silmaril.Proofs.SSA.PoolBisim.Perm
public import Silmaril.Proofs.SSA.PoolBisim.Frame
public import Silmaril.Proofs.SSA.PoolBisim.Window

/-!
# Equivariance and support of the environment carrying the passive pool

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {K : Finset 𝔸} {t : 𝔸}

/-- An auxiliary turn is itself a move of a named environment when
observed by a different thread. -/
theorem side_named (law : Laws M sem E F K) (ht : t ∈ K) : (side M sem E F K t).Named K where
  frame _ _ _ := rfl
  move := by
    rintro π hπ ⟨σ, q, n, z⟩ A a ⟨σ', q', n', z'⟩ ⟨hf, hf', hm⟩
    have h1 := hf.smul law.formula π
    have h2 := hf'.smul law.formula π
    rw [← law.env.part π hπ] at h1 h2
    refine ⟨h1, h2, ?_⟩
    rcases hm with ⟨s, hs, turn, he, ha⟩ | ⟨N, l, hm, hv, ha⟩
    · have hne : π s ≠ t := by
        rw [← hπ t ht]
        exact fun h => hs (π.injective h)
      exact Or.inl ⟨π s, hne, turn.smul law π hπ, congrArg (π • ·) he,
        fun h => law.halt π hπ _ (ha h)⟩
    · have hv' := hv.smul law.formula π
      rw [← law.env.part π hπ, ← law.env.part π hπ] at hv'
      exact Or.inr ⟨_, _, law.env.move π hπ _ _ _ _ _ _ hm, hv', ha⟩
  made := by
    rintro D ⟨σ, q, n, z⟩ A a ⟨σ', q', n', z'⟩ hD hx ⟨hf, hf', hm⟩
    have hk : Known E D σ q := ⟨law.env.mono hD,
      fun π hπ => congrArg Desk.pool (hx π hπ), fun π hπ => congrArg Desk.state (hx π hπ)⟩
    have hk' : Known E (D ∪ A) σ' q' := by
      rcases hm with ⟨s, -, turn, he, -⟩ | ⟨N, l, hm, hv, -⟩
      · obtain rfl : q' = q := he
        exact turn.known law hD hk ⟨z, hf⟩
      · exact hk.made hm hv
    have hz := Cfg.supports_prod hk'.pool
      (supports_iff_supp.2 (hk'.env.supp_part subset_rfl hk'.state)) hf'.prod
    intro π hπ
    change Desk.mk (π • σ') (π • q') n' (π • z') = _
    rw [hk'.pool π hπ, hk'.state π hπ, hz π hπ]

theorem Focus.known {x : RPos S E} {y : APos M sem E F K t} (h : Focus M sem E F K t x y)
    (law : Laws M sem E F K) (ht : t ∈ K) :
    AKnown (S := S) (side M sem E F K t) y.1 y.2.1 y.2.2.1 y.2.2.2 := by
  obtain ⟨⟨hD, hk⟩, hDy, c, k, z, hv, hc, he, hf, -⟩ := h
  have hx := hk.seg law.formula hv hf
  rw [hDy, hc, he]
  refine ⟨(side_named law ht).mono hD, hx.tree, hx.part, ?_⟩
  intro π hπ
  exact congrArg (fun s => Desk.mk s.1 s.2.1 x.2.2.2 s.2.2) (hx.state π hπ)

end SSA.PoolBisim.Proofs
