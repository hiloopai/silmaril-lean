module

public import Silmaril.SSA.LoopConversion.Factor.Defs

/-!
# Finite and infinite tests of a loop simulation

Case (c) of Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ghost.md`,
lines 237–283 and 315–331 at `40205948d21147ae5b2b42aff969102051e0c930`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
universe u
namespace SSA.LoopConversion.Cuts
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {p : Part A W F} {D : Finset A}

/-- Completed pools, observer reachability and joint deadlock. -/
abbrev FiniteTests [Nominal A Y] (M : Machine A S W) (sem : F → Set (Part A W F))
    (D : Finset A) (a b : Tree (thrSigF A F S).R Y) (p : Part A W F) : Prop :=
  ShowsFinS M sem (fun _ => ∅) D a b p ∧ ShowsStuckS M sem (fun _ => ∅) D a b p

end SSA.LoopConversion.Cuts

namespace SSA.LoopConversion.Labels
open Nom SepAlg Pool Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- The switched return order at each named input of the designated label type. -/
def Ordered (J : LTyR T.parts Γ m) (a b : CTm T Γ ξ l (.lab m)) : Prop :=
  ∀ γ x, ∀ q ∈ J.at γ x, ∀ D : Finset A, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
    LeRet I.Mt T.sem D (a.den γ x) (b.den γ x) q.1

/-- Krishnaswami’s one-way silence test with the final loop result type. -/
def SilentAt (l : S.LTy) (J : LTyR T.parts Γ m) (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  ∀ γ x, ∀ q ∈ J.at γ x, ∀ D : Finset A, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
    LeRet I.Mt T.sem D (Tree.bind (h.den γ x) (fun _ => (⊥ : T.Tr (I.lab l)))) ⊥ q.1

/-- Inclusion of all three finite pool observations at each input. -/
def FiniteAt (J : LTyR T.parts Γ m) (a b : CTm T Γ ξ l (.lab m)) : Prop :=
  ∀ γ x, ∀ q ∈ J.at γ x, ∀ D : Finset A, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
    Cuts.FiniteTests I.Mt T.sem D (a.den γ x) (b.den γ x) q.1

/-- Inclusion of both autonomous divergence and infinitely many marked moves
at each input, with the same quantification over observers as the finite tests. -/
def InfiniteAt (J : LTyR T.parts Γ m) (a b : CTm T Γ ξ l (.lab m)) : Prop :=
  ∀ γ x, ∀ q ∈ J.at γ x, ∀ D : Finset A, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
    ShowsInfS I.Mt T.sem (fun _ => ∅) D (a.den γ x) (b.den γ x) q.1

/-- Execute at most `n` rounds, routing exits to `e` and exhausted backedges to `d`. -/
def unfoldN (e : CTm T Γ ξ l (.lab k)) (t : CTm T Γ ξ (.prod k m) (.lab m))
    (d : CTm T Γ ξ l (.lab m)) : ℕ → CTm T Γ ξ l (.lab m)
  | 0 => d
  | n + 1 => .slet (.pair e (unfoldN e t d n)) t

end SSA.LoopConversion.Labels
