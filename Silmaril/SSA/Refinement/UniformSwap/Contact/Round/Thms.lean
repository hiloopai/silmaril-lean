module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Loop.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Round

/-! Delaying a feedback collection in Neel Krishnaswami’s gated test. -/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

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

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

/-- Every sufficiently long batch can postpone resumption until after a mark. -/
theorem RunSquare.ready (H : RunSquare M sem J J' sd c c' τ)
    (hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) :
    ∃ n, ∀ m ≥ n, (sys M sem (E.loop M sem c fun _ => False)).Inf
      (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), false)) :=
  Proofs.ready H hB hside hi

end SSA.Pool.UniformSwap.Contact
