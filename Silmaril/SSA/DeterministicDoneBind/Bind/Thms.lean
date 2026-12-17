module

public import Silmaril.SSA.DeterministicDoneBind.Anchor.Thms
import Silmaril.Proofs.SSA.DeterministicDoneBind.Bind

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

/-- Compose a clean path and both comparisons with a common replay witness. -/
theorem prepend {a b : Tree (thrSigF A F S).R Y}
    (path : (sys M sem E).SReach (G, Cfg.one T t a p o, q) (K, Cfg.one T t b r o, q))
    (sh : ShLeB387 M sem E G (G, Cfg.one T t a p o, q) (K, Cfg.one T t b r o, q))
    (frozen : ShLeB387 M sem E.noMv G (G, Cfg.one T t a p o, q) (K, Cfg.one T t b r o, q))
    (next : ShowsReturn M sem E K q T t o b r) : ShowsReturn M sem E G q T t o a p :=
  Proofs.prepend path sh frozen next

variable (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hP hE hI hsem

/-- Cross a clean prefix using soundness at this start for the original and frozen observers. -/
theorem advance_sound (hdG : FunSupports (↑G : Set A) d)
    (valid : ValidRuns M sem Mid (fun _ => ∅) D c p)
    (through : DetThruDone M sem D c p)
    (sub : D ⊆ G) (hk : Start E G T t p o q)
    (hv : Sound M sem E (G, Cfg.one T t (Tree.bind c d) p o, q))
    (hv' : Sound M sem E.noMv (G, Cfg.one T t (Tree.bind c d) p o, q))
    (done : (sys M sem (Env.quiet A W F Z)).SReach (G, Cfg.one T t c p o, E.part q)
      (K, Cfg.oneRet T t z r o, E.part q)) :
    (z, r) ∈ Mid K ∧ Supports (↑K : Set A) z ∧ Start E K T t r o q ∧
    Fits sem (Cfg.one T t (d z) r o) (E.part q) ∧
    (sys M sem E).SReach (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) ∧
    ShLeB387 M sem E G (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) ∧
    ShLeB387 M sem E.noMv G (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) :=
  Proofs.advance_sound hW hP hE hI hsem hdG valid through sub hk hv hv' done

/-- Cross a clean prefix at its exact reservation, both with and without observer moves. -/
theorem advance (hd : FunSupports (↑D : Set A) d)
    (valid : ValidRuns M sem Mid (fun _ => ∅) D c p)
    (through : DetThruDone M sem D c p)
    (bound : ValidRuns M sem Post (fun _ => ∅) D (Tree.bind c d) p)
    (sub : D ⊆ G) (hk : Start E G T t p o q) (hf : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (done : (sys M sem (Env.quiet A W F Z)).SReach (G, Cfg.one T t c p o, E.part q)
      (K, Cfg.oneRet T t z r o, E.part q)) :
    (z, r) ∈ Mid K ∧ Supports (↑K : Set A) z ∧ Start E K T t r o q ∧
    Fits sem (Cfg.one T t (d z) r o) (E.part q) ∧
    (sys M sem E).SReach (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) ∧
    ShLeB387 M sem E G (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) ∧
    ShLeB387 M sem E.noMv G (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) :=
  Proofs.advance hW hP hE hI hsem hd valid through bound sub hk hf done

/-- Revised (T4) for a supported continuation. Only the post at the actual return is tested. -/
theorem bind (hd : FunSupports (↑D : Set A) d)
    (valid : ValidRuns M sem Mid (fun _ => ∅) D c p)
    (through : DetThruDone M sem D c p)
    (next : ∀ K z r, D ⊆ K → Supports (↑K : Set A) z → supp r ⊆ K →
      (z, r) ∈ Mid K → DetThruDone M sem K (d z) r)
    (bound : ValidRuns M sem Post (fun _ => ∅) D (Tree.bind c d) p) :
    DetThruDone M sem D (Tree.bind c d) p :=
  Proofs.bind hW hP hE hI hsem hd valid through next bound

end SSA.Pool.DoneBind
