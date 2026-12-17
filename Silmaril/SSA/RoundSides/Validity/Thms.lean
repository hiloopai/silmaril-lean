module

public import Silmaril.SSA.RoundSides.Run.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
import Silmaril.Proofs.SSA.RoundSides.Validity

/-! Result ownership on valid runs in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {s t : State S E} {es : List (Event A W F X × State S E)}
  {Post : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {p : Part A W F} {o : Option F} {T : Tbl A W F} {a : A}

/-- Discharge the receipt condition if every reachable result belongs to the cut. -/
theorem old_results (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (fixed : FixedKeys sem)
    (h : Maintained sem E D₀ false m s) (path : Path M sem E s es t)
    (out : ∀ v, (sys M sem E).Reach s v → v.2.1.out.dom ⊆ D₀) :
    Admissible sem false m s es :=
  Proofs.old_results hW named fixed h path out

/-- (X-one) at every recorded endpoint of a valid round, without a receipt premise. -/
theorem valid_round (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (fixed : FixedKeys sem)
    (valid : ValidRuns M sem Post Sp D₀ c p) (sub : D₀ ⊆ D)
    (st : Start E D T a p o q) (stop : StopOk sem Sp o) (fit : Fits sem (Cfg.one T a c p o) (E.part q))
    (path : Path M sem E (D, Cfg.one T a c p o, q) es t) :
    Maintained sem E D false (track (Sides.start {a}) es) t :=
  Proofs.valid_round hW named fixed valid sub st stop fit path

end SSA.Pool.RoundSides
