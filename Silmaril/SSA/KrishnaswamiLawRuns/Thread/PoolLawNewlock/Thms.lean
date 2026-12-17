module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawNewlock.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLawRuns.Thread.PoolLawNewlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawNewlock.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8. See docs/ssa/ssa-v2/comparisons/krishnaswami-law-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml X} {t : 𝔸} {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Allocate a fresh lock and destroy it in a fitting pool. The table, part and observer are restored. -/
theorem nd_sreach_of {D : Finset 𝔸}
    (hn : Precise sem R ∧ ∃ pR p₀ : Part 𝔸 W Fml, pR ∈ sem R ∧ Join pR p₀ p)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hF : Fits sem (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q) (D₂, Cfg.one T t r p o, q) :=
  Proofs.nd_sreach_of hn hF

/-- Threadwise safety supplies precision and the split needed for the two lock steps. -/
theorem nd_sreach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ (newlockN R fun ℓ => destroyN ℓ r) p)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hF : Fits sem (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q) (D₂, Cfg.one T t r p o, q) := by
  obtain ⟨hP, pR, p₀, hpR, hj, -⟩ := hs.unfold.newlock R _ rfl
  exact nd_sreach_of ⟨hP, pR, p₀, hpR, hj⟩ hF

end LawRuns.SC.Pool

end SSA

namespace SSA.SC.Pool
export _root_.SSA.LawRuns.SC.Pool (nd_sreach_of)
end SSA.SC.Pool
