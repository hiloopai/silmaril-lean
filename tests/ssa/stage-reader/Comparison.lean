module

import Silmaril.SSA.StageReader.Thms
import Silmaril.SSA.StageBatch.Thms

/-! Integration example for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, revision
`b8884ccbb1015da71537e83bd9d5c1c0ff11c642`.
See `NOTICES/KrishnaswamiSSA` in Silmaril.
This example assumes the gated batch comparison. -/

universe u

namespace SSA.Pool.StageReader.Client

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {D G : Finset 𝔸} {t : 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {own : W → Finset 𝔸}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

/-- A transfer at each positive width suffices even if no single
width works for all original inputs. -/
theorem progress_of_compare (w1 : NomSepAlg.W1 𝔸 W)
    (compare : ∀ K T a p tk q π v m, D ⊆ K → (sys M sem E).Reach s v →
      Supports (↑K : Set 𝔸) a → (a, p) ∈ Machine.namesPost J₀ K →
      Next M sem E own J₀ J' sd G c b τ K T t a p tk q π v m →
      let L := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
      let H := Env.lazyOf M sem E G (StageLink.Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
      ∀ n : ℕ, 0 < n →
        (sys M sem (L.loop M sem c fun _ => False)).Inf
          (K, Cfg.one T t (Tree.rounds c n a) p tk, ((SSA.V15c66f83.SC.Pool.cfg0 S Y, L.part q, q), false)) →
        Infs M sem (H.gate fun _ => False) K (Cfg.one T t (Tree.rounds b n (τ a)) p tk)
          (.inl (LzSt.start S Y (L.part q) q K), false)) :
    BatchProgress M sem E own J₀ J' sd G c b τ D t s := by
  intro K T a p tk q π v m sub reach ha mem entry
  obtain ⟨n, pos, all⟩ := StageBatch.eventually_inf w1 entry.ready.known.start.id
    entry.valid.loop.sound entry.original
  exact ⟨n, pos, compare K T a p tk q π v m sub reach ha mem entry n pos (all n le_rfl)⟩

end SSA.Pool.StageReader.Client
