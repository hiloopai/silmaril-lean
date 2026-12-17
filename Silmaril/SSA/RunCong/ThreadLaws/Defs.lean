module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawR.Thms

/-!
Current instructions and the five observations at valid starts.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril proofs, 17 December 2026.
-/

@[expose] public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

/-- At a reachable state, the requirements of the current instruction hold.
The continuation predicate is unrestricted. -/
abbrev RunHead (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) (fun _ => Set.univ) D c p


variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- A sound pool gives the head requirements at each live thread. -/
theorem Sound.runHead {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {t : 𝔸}
    (h : Sound M sem E (D, σ, q)) (ht : σ.pool.val t = some (c, p)) :
    RunHead M sem D c p := by
  obtain ⟨z, hf⟩ := h.here.fits
  exact safeDF_of_not_thrFault hf ht (h.thread ht).1 (h.thread ht).2
    (fun _ _ => trivial) (fun _ _ => trivial)

/-- The five observations at each compatible start, with validity in both pools. -/
def ValidPools (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q →
    Known E D₁ (Cfg.one T t c p o) q → Known E D₁ (Cfg.one T t c' p o) q →
    Valid M sem E (fun _ => Set.univ) Sp t (D₁, Cfg.one T t c p o, q) →
    Valid M sem E (fun _ => Set.univ) Sp t (D₁, Cfg.one T t c' p o, q) →
    PoolLeR M sem E D₁ (Cfg.one T t c p o) (Cfg.one T t c' p o) q

end SSA.Pool
