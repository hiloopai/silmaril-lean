module

public import Silmaril.SSA.DeterministicDoneBind.Localize.Thms
public import Silmaril.SSA.DeterministicDoneBind.Depth.Thms
import Silmaril.Proofs.SSA.DeterministicDoneBind.Loop

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {G D : Finset A}

variable {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {p : Part A W F} {Post : Finset A → Set (Y × Part A W F)}

variable {b : Z → Tree (thrSigF A F S).R (Y ⊕ Z)}
  {J : Finset A → Set (Z × Part A W F)} {D₀ : Finset A} {a : Z}
  (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
  (valid : ∀ K a r, D₀ ⊆ K → (a, r) ∈ J K →
    ValidRuns M sem (fun L => sumPost Set.univ (J L)) (fun _ => ∅) K (b a) r)
  (through : ∀ K a r, D₀ ⊆ K → (a, r) ∈ J K → DetThruDone M sem K (b a) r)

include hW hP hE hI hsem valid through

/-- Bound progress by action depth. Both comparisons and the clean solo path use the full loop. -/
theorem of_depth_end (n : ℕ) (sub₀ : D₀ ⊆ D) (hm : (a, p) ∈ J D)
    (sub : D ⊆ G) (st : Start E G T t p o q)
    (full : Sound M sem E (G, Cfg.one T t (Tree.dagger b a) p o, q))
    (fixed : Sound M sem E.noMv (G, Cfg.one T t (Tree.dagger b a) p o, q))
    (he : ∃ σ q', Ends M sem E G (Cfg.one T t (takeActions n (Tree.dagger b a)) p o) q σ q') :
    ShowsReturn M sem E G q T t o (Tree.dagger b a) p :=
  Proofs.of_depth_end hW hP hE hI hsem valid through n sub₀ hm sub st full fixed he

/-- Revised (T5) for an arbitrary body function and initial index. Alongside the body premises,
run validity of the initial loop suffices. -/
theorem loop (hm : (a, p) ∈ J D₀)
    (bound : ValidRuns M sem Post (fun _ => ∅) D₀ (Tree.dagger b a) p) :
    DetThruDone M sem D₀ (Tree.dagger b a) p :=
  Proofs.loop hW hP hE hI hsem valid through hm bound

end SSA.Pool.DoneBind
