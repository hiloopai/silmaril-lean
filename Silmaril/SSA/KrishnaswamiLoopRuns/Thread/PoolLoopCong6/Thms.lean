module

public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong5.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolValidSafe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong6

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLoopCong6.lean
   Revision 5681a2c5c2862dfde90b9e54086289850220bc8f.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-loop-runs.md. -/

/-! Preservation of silent divergence at a specified observer state. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C X Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 C] [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

section Stage

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p : Part 𝔸 W Fml}

theorem bdry_div_stage_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hd : DivF M sem E F (D, σ.setThr t (Tree.dagger c a) p, q)) (ℓ : ℕ) :
    DivF M sem E F (D_R, σ, q) ∨
      ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
        (p₂ : Part 𝔸 W Fml),
        (sys M sem E).Reach (D_R, σ, q) s₃ ∧ F s₃.2.2 ∧
          BdrySound M sem E JL JR sd c' lam rho t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
          DivF M sem E F (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2) ∧
          ((∀ m, ℓ ≤ m → ∀ b', Tree.rounds c' m b ≠ Tree.ret (Sum.inr b')) →
            ∃ v₁ v₂, (sys M sem E).Reach (D_R, σ, q) v₁ ∧ (sys M sem E).step v₁ v₂ ∧
              (sys M sem E).Reach v₂ s₃) :=
  proof_lr_bdry_div_stage_runs H hF hmk hstuck hB hd ℓ

theorem divF_loop_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hd : DivF M sem E F (D, σ.setThr t (Tree.dagger c a) p, q)) :
    DivF M sem E F (D_R, σ, q) :=
  proof_lr_divF_loop_runs H hF hmk hstuck hB hd

/-- Transfer autonomous pool divergence at the same observer state `q'`. -/
theorem divAt_loop_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) {T : Tbl 𝔸 W Fml}
    {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (q' : E.Q) (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' b) p o) q q' :=
  proof_lr_divAt_loop_runs H hsd ha hb heq hmL hmR hK hF q' hd

end Stage

section Congruence

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

theorem LoopHypRuns.same (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c a) (c' a) p) :
    LoopHypRuns M sem J J Set.univ sd c c' id id :=
  LoopHypRuns.proof_lr_same hW hM hE hI hsem hJ hcs hcs' hc hc' hle

end Congruence

end Pool

end SSA

namespace SSA.SC.Pool
export _root_.SSA.Pool (bdry_div_stage_runs divF_loop_runs divAt_loop_runs)
end SSA.SC.Pool

namespace SSA.SC.Pool.LoopHypRuns
export _root_.SSA.Pool.LoopHypRuns (same)
end SSA.SC.Pool.LoopHypRuns
