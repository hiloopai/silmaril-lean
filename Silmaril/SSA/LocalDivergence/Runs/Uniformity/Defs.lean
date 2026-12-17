module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolUnifEqRuns.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Contact.Swap.Thms

/-!
# Data of the commuting square in the equality on runs

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.Ref.RunLimit

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 B W} {T : ThrModel I.toInterpretation N}
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- The input data of Krishnaswami's unrestricted `EqSemRuns.Unif`.
Only transport of the invariant has a fitting-start premise. -/
structure Square (R : EqSemRuns T) (Q : Set (Y × Part 𝔸 W T.Fml)) (J : Set (X × Part 𝔸 W T.Fml))
    (J' : Set (Z × Part 𝔸 W T.Fml)) (sc : Finset 𝔸) (c : X → T.Tr (Y ⊕ X))
    (c' : Z → T.Tr (Y ⊕ Z)) (τ : X → Z) : Prop where
  exitSupp : Supports (↑sc : Set 𝔸) Q
  leftSupp : Supports (↑sc : Set 𝔸) J
  rightSupp : Supports (↑sc : Set 𝔸) J'
  left : FunSupports (↑sc : Set 𝔸) c
  right : FunSupports (↑sc : Set 𝔸) c'
  map : FunSupports (↑sc : Set 𝔸) τ
  transport : ∀ x p, (x, p) ∈ J → HasStart I.sig Z T.sem ∅ p → (τ x, p) ∈ J'
  valid : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) →
    (x, p) ∈ Machine.namesPost J D →
    ValidRuns I.Mt T.sem (fun V => sumPost (Machine.namesPost Q V) (Machine.namesPost J V))
      (fun _ => ∅) D (c x) p
  valid' : ∀ D z p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret z : T.Tr Z) →
    (z, p) ∈ Machine.namesPost J' D →
    ValidRuns I.Mt T.sem (fun V => sumPost (Machine.namesPost Q V) (Machine.namesPost J' V))
      (fun _ => ∅) D (c' z) p
  commutes : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) →
    (x, p) ∈ Machine.namesPost J D →
    R.Rel (fun V => sumPost (Machine.namesPost Q V) (Machine.namesPost J' V))
      (fun _ => ∅) D (Tree.bind (c x) (Tree.rmap τ)) (c' (τ x)) p

/-- A specific named test distinguishing the two loops on infinitely
many marks. Both runs use the same reservation, table, token and part. -/
def MarkTest (T : ThrModel I.toInterpretation N) (D : Finset 𝔸) (u v : T.Tr Y)
    (p : Part 𝔸 W T.Fml) : Prop :=
  ∃ (E : Pool.Env 𝔸 W T.Fml Y) (_ : MulAction (FinPerm 𝔸) E.Q)
    (U : Finset 𝔸) (q : E.Q) (t : 𝔸) (L : Tbl 𝔸 W T.Fml) (o : Option T.Fml),
    D ⊆ U ∧ Start E U L t p o q ∧ Fits T.sem (Cfg.one L t u p o) (E.part q) ∧
    Infs I.Mt T.sem E U (Cfg.one L t u p o) q ∧ ¬ Infs I.Mt T.sem E U (Cfg.one L t v p o) q

/-- One fitting, named observer distinguishes *every* unprojected
batch at the two inputs. The observer can consume feedback results. -/
def BatchTest (T : ThrModel I.toInterpretation N) (D : Finset 𝔸)
    (c : X → T.Tr (Y ⊕ X)) (x y : X) (p : Part 𝔸 W T.Fml) : Prop :=
  ∃ (E : Pool.Env 𝔸 W T.Fml (Y ⊕ X)) (_ : MulAction (FinPerm 𝔸) E.Q)
    (U : Finset 𝔸) (q : E.Q) (t : 𝔸) (L : Tbl 𝔸 W T.Fml) (o : Option T.Fml),
    D ⊆ U ∧ Start E U L t p o q ∧ ∀ n,
      Fits T.sem (Cfg.one L t (Tree.rounds c n x) p o) (E.part q) ∧
      Infs I.Mt T.sem E U (Cfg.one L t (Tree.rounds c n x) p o) q ∧
      ¬ Infs I.Mt T.sem E U (Cfg.one L t (Tree.rounds c n y) p o) q

/-- A test of just the source loop. One swap outside the parameters,
the projected value and the part changes an infinitely marked observation.
Every finite batch followed by projection still agrees on all five tests. -/
structure SwapWitness (T : ThrModel I.toInterpretation N) (J : Set (X × Part 𝔸 W T.Fml))
    (sc : Finset 𝔸) (c : X → T.Tr (Y ⊕ X)) (τ : X → Z)
    (D : Finset 𝔸) (x : X) (p : Part 𝔸 W T.Fml) (i j : 𝔸) : Prop where
  bound : sc ∪ supp x ⊆ D
  reserved : j ∈ D
  entry : (x, p) ∈ Machine.namesPost J D
  swap : Pool.UniformSwap.Contact.PrivateSwap sc τ x p i j
  names : supp (FinPerm.swap i j • x) ⊆ D
  other : (FinPerm.swap i j • x, p) ∈ Machine.namesPost J D
  image : τ (FinPerm.swap i j • x) = τ x
  projected : ∀ n, EquivRet I.Mt T.sem D (Tree.bind (Tree.rounds c n x) (Tree.rmap τ))
    (Tree.bind (Tree.rounds c n (FinPerm.swap i j • x)) (Tree.rmap τ)) p
  marked : MarkTest T D (Tree.dagger c x) (Tree.dagger c (FinPerm.swap i j • x)) p
  unprojected : BatchTest T D c x (FinPerm.swap i j • x) p

/-- A private transposition detected on the source side despite
agreement of every projected batch. -/
def SourceTest (T : ThrModel I.toInterpretation N) (J : Set (X × Part 𝔸 W T.Fml))
    (sc : Finset 𝔸) (c : X → T.Tr (Y ⊕ X)) (τ : X → Z) : Prop :=
  ∃ D x p i j, SwapWitness T J sc c τ D x p i j

/-- A body square with a marked separation, recurring contacts and
a single-atom source test. Their starts need not coincide. -/
def MarkedObstruction (R : EqSemRuns T) : Prop :=
  ∃ (X Y Z : Type) (_ : Nominal 𝔸 X) (_ : Nominal 𝔸 Y) (_ : Nominal 𝔸 Z)
    (Q : Set (Y × Part 𝔸 W T.Fml)) (J : Set (X × Part 𝔸 W T.Fml))
    (J' : Set (Z × Part 𝔸 W T.Fml)) (sc : Finset 𝔸) (c : X → T.Tr (Y ⊕ X))
    (c' : Z → T.Tr (Y ⊕ Z)) (τ : X → Z),
    Square R Q J J' sc c c' τ ∧ SourceTest T J sc c τ ∧ Pool.UniformSwap.Contact.Recurs I.Mt T.sem J sc c τ ∧
    ∃ (D : Finset 𝔸) (x : X) (p : Part 𝔸 W T.Fml), sc ∪ supp x ⊆ D ∧ (x, p) ∈ Machine.namesPost J D ∧
      MarkTest T D (Tree.dagger c x) (Tree.dagger c' (τ x)) p

end SSA.Designated.Ref.RunLimit
