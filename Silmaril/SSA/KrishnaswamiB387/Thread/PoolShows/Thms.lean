module

public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Defs
import Silmaril.Proofs.SSA.KrishnaswamiB387.Thread.PoolShows

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolShows.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

omit [Infinite 𝔸] in
/-- Up to two renamings, each of which fixes `G`. -/
theorem UpTo.comp {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {G G₁ G₂ : Finset 𝔸} (h1 : G ⊆ G₁)
    (h2 : G ⊆ G₂) {x : Cfg 𝔸 S W Fml X × E.Q} (h : UpTo G₁ (UpTo G₂ Φ) x) : UpTo G Φ x :=
  UpTo.proof_comp h1 h2 h

namespace ShLeB387

variable {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {G G' D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}

/-- A state shows what it shows. -/
theorem refl (G : Finset 𝔸) (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : ShLeB387 M sem E G u u where
  fin Φ d _ hf := hf.mono fun x hx => ⟨1, fun _ _ => rfl, by rw [one_smul]; exact hx⟩
  inf hi := hi

/-- Up to a renaming that fixes fewer names. -/
theorem mono (hG : G' ⊆ G) (h : ShLeB387 M sem E G u v) : ShLeB387 M sem E G' u v :=
  proof_mono hG h

/-- Two pools in the order, from the same names known. -/
theorem of_poolLe (h : PoolLe M sem E D σ σ' q) : ShLeB387 M sem E G (D, σ, q) (D, σ', q) :=
  proof_of_poolLe h

/-- **Two states in the order that know the same names, up to a renaming that fixes them, are
two pools in the order**, if the names of the second are known. -/
theorem poolLe (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShLeB387 M sem E D (D, σ, q) (D, σ', q)) (hK : Known E D σ' q) :
    PoolLe M sem E D σ σ' q :=
  proof_poolLe hE hsem h hK

/-- The order is transitive. -/
theorem trans (h₁ : ShLeB387 M sem E G u v) (h₂ : ShLeB387 M sem E G v w) : ShLeB387 M sem E G u w :=
  proof_trans h₁ h₂

/-- A state that comes to a state above is above. -/
theorem of_reach {v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach v v')
    (h : ShLeB387 M sem E G u v') : ShLeB387 M sem E G u v where
  fin Φ d hΦ hf := Sys.Fin.of_reach hr (h.fin Φ d hΦ hf)
  inf hi := Sys.Inf.of_reach hr (h.inf hi)

/-- The state above may know fewer names. -/
theorem fewer (h : ShLeB387 M sem E G u (D, σ, q)) (hD : D' ⊆ D) : ShLeB387 M sem E G u (D', σ, q) :=
  proof_fewer h hD

/-- **A state whose names are known is below itself renamed, knowing more**, for a renaming that
fixes `G`, the names that the environment has for good. -/
theorem rename (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hK : Known E D σ q) (hG : G ⊆ D) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) (s : Finset 𝔸) :
    ShLeB387 M sem E G (D, σ, q) (D.map π.toEmbedding ∪ s, π • σ, π • q) :=
  proof_rename hW hE hsem hN hK hG hπ s

/-- **A state whose names are known is below itself knowing more.** -/
theorem more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hG : G ⊆ D) (hD : D ⊆ D') : ShLeB387 M sem E G (D, σ, q) (D', σ, q) :=
  proof_more hW hE hsem hK hG hD

/-- **A pool whose thread runs first is below a state that the pools after those steps are
below.** -/
theorem of_runsFirst {Y : Type u} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {k : Y → Tree (thrSigF 𝔸 Fml S).R X} (h : RunsFirst M sem E s D σ q c k) (hG : G ⊆ D)
    (hle : ∀ D₁ y p', TRun M sem E s k c (D, σ, q) y (D₁, σ.setThr s (k y) p', q) →
      ShLeB387 M sem E G (D₁, σ.setThr s (k y) p', q) v) : ShLeB387 M sem E G (D, σ, q) v :=
  proof_of_runsFirst h hG hle

/-- **Two states in a relation that the moves keep, where a step takes them to states in the
order.**  States in `R` have the same state of the environment, and the same pool when it has no
thread. -/
theorem of_lead
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).Lead (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (hSw : ∀ u v, Sw u v → ShLeB387 M sem E G u v) (hR : R u v) : ShLeB387 M sem E G u v :=
  proof_of_lead h hq hSw hR

end ShLeB387

end Pool

end SSA
