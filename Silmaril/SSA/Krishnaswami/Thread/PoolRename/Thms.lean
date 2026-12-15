module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolRename

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolRename.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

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

/-- A step of a pool beside an environment is equivariant. -/
theorem EStep.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Q : Type u} [SMul (FinPerm 𝔸) Q] {part : Q → Part 𝔸 W Fml}
    (hpart : ∀ q, part (π • q) = π • part q) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q}
    (h : EStep M sem part u u') : EStep M sem part (stSmul π u) (stSmul π u') :=
  EStep.proof_smul hE hsem π hpart h

/-- A move of an environment beside a pool is equivariant. -/
theorem EMove.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Q : Type u} [SMul (FinPerm 𝔸) Q] {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    (hpart : ∀ q, part (π • q) = π • part q)
    (hmv : ∀ q B N l q', mv q B N l q' →
      mv (π • q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • q'))
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove (S := S) sem part mv u u') :
    EMove sem part mv (stSmul π u) (stSmul π u') :=
  EMove.proof_smul hsem π hpart hmv h

section Named

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G D : Finset 𝔸} {π : FinPerm 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q}

/-- **The runs beside an environment with names are equivariant**, for the permutations that fix the
names that it has for good. -/
theorem sys_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hπ : ∀ a ∈ G, π a = a) :
    Sys.Sim (sys M sem E) (sys M sem E) (fun u v => v = stSmul π u) :=
  proof_sys_smul hE hsem hN hπ

theorem Ends.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hπ : ∀ a ∈ G, π a = a) (h : Ends M sem E D σ q σ' q') :
    Ends M sem E (D.map π.toEmbedding) (π • σ) (π • q) (π • σ') (π • q') :=
  Ends.proof_smul hE hsem hN hπ h

theorem Covers.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hπ : ∀ a ∈ G, π a = a) (h : Covers M sem E D σ q q') :
    Covers M sem E (D.map π.toEmbedding) (π • σ) (π • q) (π • q') := by
  obtain ⟨D', σ', hr⟩ := h
  obtain ⟨_, hr', rfl⟩ := (sys_smul hE hsem hN hπ).reach (R := fun u v => v = stSmul π u) rfl hr
  exact ⟨_, _, hr'⟩

theorem DivAt.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hπ : ∀ a ∈ G, π a = a) (h : DivAt M sem E D σ q q') :
    DivAt M sem E (D.map π.toEmbedding) (π • σ) (π • q) (π • q') := by
  obtain ⟨D', σ', hr, hd⟩ := h
  obtain ⟨_, hr', rfl⟩ := (sys_smul hE hsem hN hπ).reach (R := fun u v => v = stSmul π u) rfl hr
  exact ⟨_, _, hr', (sys_smul hE hsem hN hπ).div (R := fun u v => v = stSmul π u) rfl hd⟩

theorem Infs.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hπ : ∀ a ∈ G, π a = a) (h : Infs M sem E D σ q) :
    Infs M sem E (D.map π.toEmbedding) (π • σ) (π • q) :=
  (sys_smul hE hsem hN hπ).inf (R := fun u v => v = stSmul π u) rfl h

/-- From a state whose names are known, a run to a state of the environment renamed is a run to
the state: the permutation fixes the names known. -/
theorem Covers.rename (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hπ : ∀ a ∈ D, π a = a) (h : Covers M sem E D σ q (π • q')) :
    Covers M sem E D σ q q' := by
  have hπ' : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
  have h1 := h.smul hE hsem hK.env hπ'
  rwa [FinPerm.map_eq_of_fixes hπ', hK.pool π⁻¹ hπ', hK.state π⁻¹ hπ', inv_smul_smul] at h1

/-- The same, for a divergence at the state. -/
theorem DivAt.rename (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hπ : ∀ a ∈ D, π a = a) (h : DivAt M sem E D σ q (π • q')) :
    DivAt M sem E D σ q q' := by
  have hπ' : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
  have h1 := h.smul hE hsem hK.env hπ'
  rwa [FinPerm.map_eq_of_fixes hπ', hK.pool π⁻¹ hπ', hK.state π⁻¹ hπ', inv_smul_smul] at h1

end Named

end Pool

end SSA
