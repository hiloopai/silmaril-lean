module

public import Silmaril.SSA.Refinement.Guarded.Model.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqUnif.Thms
import Silmaril.SSA.Refinement.Context.Uniform.Thms

/-!
Adapted from Krishnaswami’s `SC/Thread/PoolUnifEq` at `146c6de8`.

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

namespace Proofs

theorem unifN (T : ThrModel I.toInterpretation) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (model T hE hI hW1 hL).UnifN := by
  intro X Y Z _ _ _ Q₀ J₀ J₀' sc c c' τ _ hJs _ hc hc' hτ hJJ hN hs hs' hle D x p hsc hx hm
  have hu : ∀ {A : Type} [Nominal 𝔸 A] {K₀ : Set (A × Part 𝔸 W T.Fml)} {t : T.Tr (Y ⊕ A)} {D p},
      I.Mt.SafeDRev T.sem (fun D => sumPost (Machine.namesPost Q₀ D) (Machine.namesPost K₀ D))
        (fun _ => ∅) D t p →
      I.Mt.SafeDRev T.sem (fun D => sumPost Set.univ (Machine.namesPost K₀ D)) (fun _ => ∅) D t p :=
    fun h => h.conseq (fun _ y hy => by
      obtain ⟨y | x, p'⟩ := y
      · exact trivial
      · exact hy) fun _ => subset_rfl
  have H : Pool.UnifHypRev I.Mt T.sem (Machine.namesPost J₀) (Machine.namesPost J₀') sc c c' τ :=
    { hW := hW1
      hM := Model.mt_persAct hL hW1
      hE := Model.mt_equivariant hE
      hI := Model.mt_noInvent hI hW1
      hsem := T.sem_smul
      hJ := fun _ _ h _ he => ⟨he.1, he.2.trans h⟩
      hJ' := fun _ _ h _ he => ⟨he.1, he.2.trans h⟩
      hcs := hc
      hcs' := hc'
      hτs := hτ
      hc := fun D a p h1 h2 h3 => hu (hs D a p h1 h2 h3)
      hc' := fun D a p h1 h2 h3 => hu (hs' D a p h1 h2 h3)
      hτJ := fun _ a p h => ⟨hJJ a p h.1, h.2⟩ }
  have hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sc, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀ :=
    fun π hπ a p h => by
      have e := hJs π fun a ha => hπ a (Finset.mem_coe.1 ha)
      rw [← e]
      exact Set.smul_mem_smul_set h
  have hτx : Supports (↑D : Set 𝔸) (Tree.ret (τ x) : T.Tr Z) :=
    Pool.supports_ret_image hτ hsc hx
  exact ⟨Machine.SafeDRev.dagger hc hs hsc hx hm,
    Machine.SafeDRev.dagger hc' hs' hsc hτx ⟨hJJ x p hm.1, hm.2⟩,
    Context.uniform_equiv H hJ₀ hN (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2.2) hsc hx hm⟩

end Proofs

end Ref.Guarded

end SSA.Interpreted
