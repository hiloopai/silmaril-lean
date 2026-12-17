module

public import Silmaril.SSA.DeterministicDoneBind.Bind.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.DeterministicThrough.Base.Thms
import Silmaril.Proofs.SSA.DeterministicDoneBind.Iter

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
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

variable {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {p r : Part A W F} {c : Tree (thrSigF A F S).R Z} {z : Z}
  {Mid : Finset A → Set (Z × Part A W F)} {Post : Finset A → Set (Y × Part A W F)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
/-- No interactive run from bottom can empty the pool. -/
theorem no_bottom_end :
    ¬ ∃ σ q', Ends M sem E G (Cfg.one T t (⊥ : Tree (thrSigF A F S).R Y) p o) q σ q' :=
  Proofs.no_bottom_end

variable {b : Z → Tree (thrSigF A F S).R (Y ⊕ Z)}
  {J : Finset A → Set (Z × Part A W F)} {sd : Finset A} {a : Z}
  (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
  (body : FunSupports (↑sd : Set A) b)
  (valid : ∀ K a r, sd ⊆ K → Supports (↑K : Set A) (Tree.ret a : Tree (thrSigF A F S).R Z) →
    (a, r) ∈ J K → ValidRuns M sem (fun L => sumPost Set.univ (J L)) (fun _ => ∅) K (b a) r)
  (through : ∀ K a r, sd ⊆ K → Supports (↑K : Set A) (Tree.ret a : Tree (thrSigF A F S).R Z) →
    (a, r) ∈ J K → DetThruDone M sem K (b a) r)

include hW hP hE hI hsem body valid through

/-- Use a finite unfolding only to bound the rounds. The returned path and comparisons are for the full loop. -/
theorem of_cut_end (n : ℕ) (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Z)) (hm : (a, p) ∈ J D)
    (sub : D ⊆ G) (st : Start E G T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger b a) p o) (E.part q))
    (he : ∃ σ q', Ends M sem E G (Cfg.one T t (Tree.cutOff b (fun _ => ⊥) n a) p o) q σ q') :
    ShowsReturn M sem E G q T t o (Tree.dagger b a) p :=
  Proofs.of_cut_end hW hP hE hI hsem body valid through n hsd ha hm sub st fit he

/-- Revised (T5) at the invariant. Body validity supplies validity of the entire loop. -/
theorem dagger (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Z)) (hm : (a, p) ∈ J D) :
    DetThruDone M sem D (Tree.dagger b a) p :=
  Proofs.dagger hW hP hE hI hsem body valid through hsd ha hm

end SSA.Pool.DoneBind
