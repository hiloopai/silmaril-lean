module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolFreshSim.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolFreshSim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFreshSim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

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
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- The names of the whole are known. -/
theorem Known.supports_whole
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} (hK : Known E D σ q)
    (hF : FitsAt sem σ (E.part q) z) : Supports (↑D : Set 𝔸) z :=
  Known.proof_supports_whole hsem hK hF

/-- The names known after a step or a move, renamed so that those that are new are off `s`, are
off `s`. -/
theorem fresh_names {D B N s : Finset 𝔸} {π π' : FinPerm 𝔸} {z : Part 𝔸 W Fml}
    (hz : supp z.1 ⊆ D) (hds : Disjoint (D.map π.toEmbedding) s)
    (eD : D.map π'.toEmbedding = D.map π.toEmbedding)
    (hdis : Disjoint (((B ∪ N) \ D).map π'.toEmbedding)
      (D.map π.toEmbedding ∪ s ∪ supp (π' • z).1)) :
    Disjoint ((D ∪ N ∪ supp z.1).map π'.toEmbedding) s :=
  proof_fresh_names hz hds eD hdis

/-- **A run that never has the names `s`.**  A run beside an environment with names, from a state
whose names are known, is, renamed, a run with the names `s` known besides, of which no state has a
name of `s`.  The renaming fixes the names known at the start. -/
theorem fresh_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) (s : Finset 𝔸) :
    Sys.Sim (sys M sem E) (sys M sem E) (FreshRel E D₀ s) :=
  proof_fresh_sim hW hE hsem hN s

/-- The names of the run renamed are those known, but `s`. -/
theorem FreshRel.known {D₀ s : Finset 𝔸} (hN : E.Named D₀)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : FreshRel E D₀ s u v) :
    ∃ F : Finset 𝔸, D₀ ⊆ F ∧ Disjoint F s ∧ v.1 = F ∪ s ∧ Known E F v.2.1 v.2.2 :=
  FreshRel.proof_known hN h

theorem RenRel.more {D₀ : Finset 𝔸} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : RenRel E D₀ u v) :
    ∃ v₁, MoreRel E D₀ ∅ u v₁ ∧ v.1 ⊆ v₁.1 ∧ v.2 = v₁.2 :=
  RenRel.proof_more h

theorem RenRel.of_more {D₀ : Finset 𝔸} {u v v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : MoreRel E D₀ ∅ u v₁) (h1 : v.1 ⊆ v₁.1) (h2 : v.2 = v₁.2) : RenRel E D₀ u v :=
  RenRel.proof_of_more h h1 h2

/-- **A run renamed, with fewer names known.** -/
theorem ren_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) :
    Sys.Sim (sys M sem E) (sys M sem E) (RenRel E D₀) :=
  proof_ren_sim hW hE hsem hN

/-- **Two pools in a relation with an index, up to a renaming.**  The steps and the moves keep the
relation.  States in it have the same state of the environment, up to a renaming that fixes the
names known at the start, and the same pool, up to it, when the first has no thread. -/
theorem PoolLe.of_isim_ren (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).ISim (sys M sem E) R) {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}
    (hK' : Known E D σ' q)
    (hq : ∀ n u v, R n u v → ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ v.2.2 = π • u.2.2 ∧
      (u.2.1.pool.dom = ∅ → v.2.1 = π • u.2.1))
    {n : ℕ} (hR : R n (D, σ, q) (D, σ', q)) : PoolLe M sem E D σ σ' q :=
  PoolLe.proof_of_isim_ren hE hsem h hK' hq hR

end Pool

end SSA
