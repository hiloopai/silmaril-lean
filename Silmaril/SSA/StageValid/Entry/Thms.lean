module

public import Silmaril.SSA.StageValid.Defs
import Silmaril.Proofs.SSA.StageValid.Entry

/-! Specializing Neel Krishnaswami's round validity at the actual observers.
See `docs/ssa/ssa-v2/comparisons/stage-valid.md`. -/

public section

universe u

namespace SSA.Pool.StageValid

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {G sd D sn : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {R : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {a : A} {T : Tbl 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {p : Part 𝔸 W Fml}
  {o : LibSt 𝔸 S W Fml Y E.Q}

/-- From a supported invariant state and one fitting lazy start, obtain
validity at each observer. The marking must respect permutations fixing
`D`. No refinement, backward reader or validity of old threads is assumed. -/
theorem entries (H : UnifHypR M sem J J' sd c c' τ) (sdD : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (named : E.Named D) (mark : ∀ π : FinPerm 𝔸, (∀ b ∈ D, π b = b) → ∀ q, F q → F (π • q)) :
    let g := (SSA.SC.Pool.Env.liberal M sem E F).part o
    Start (Env.lazyOf M sem E G R F) D T t p tk (.inl (LzSt.start S Y g o sn)) →
    Fits sem (Cfg.one T t (c a) p tk) g → Entries M sem E G R F J J' c c' τ D T t a p tk o sn :=
  Proofs.entries H sdD ha mem named mark

end SSA.Pool.StageValid
