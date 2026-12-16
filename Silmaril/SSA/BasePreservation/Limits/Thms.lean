module

public import Silmaril.SSA.BasePreservation.Limits.Defs
import Silmaril.Proofs.SSA.BasePreservation.Limits.Direction

/-! Non-root stoup β in both directions for Neel Krishnaswami’s pinned base judgment.
See `NOTICES/KrishnaswamiSSA`. These are new proofs. -/

public section

namespace SSA.BasePreservation.Limits

open Nom Ref SSA.Std BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- Any intervening label binding forces standalone availability for some address. -/
theorem split_needs_availability {T : Specs (model N)} {E : EffAlg (model N)}
    {k : sig.LTy} {A : sig.Ty} {Q : Assn (model N) (A :: loc :: Γ)} {P : Assn (model N) Γ}
    {t : RTm (model N) (loc :: Γ) l (.lab k)} {r : RTm (model N) (A :: loc :: Γ) k .reg}
    {L : LTyR (model N) Γ l} {ε : E.E Γ}
    (d : Der T E (.reg .tot L (.new (.slet t (.inhale A Q r))) P ε))
    (γ : (model N).env Γ) (w : Heap N) (hw : w ∈ P.sat γ) :
    ∃ a : N, ∀ g : Heap N, ∃ (v : (model N).ty A) (p h : Heap N),
      p ∈ Q.sat ((γ, a), v) ∧ Join g p h :=
  Proofs.split_needs_availability d γ w hw

variable (N)

/-- A contraction immediately inside the scope of the generated location. -/
theorem under_new : Contract (separated N) (adjacent N) :=
  .new (.reg (.slet .stoup (takeCell N)))

/-- Totality from the fresh-name availability rule. The proof is regular. -/
theorem adjacent_total :
    On (specs N) (HeapTypicality.effects N) Regular
      (.reg .tot (finish N) (adjacent N) .emp (Fx.detNb.both (Fx.none.both Fx.one))) :=
  Proofs.adjacent_total N

/-- No derivation by any of the 123 rules restores totality, even changing
the contracts, effect algebra, grade, exit or inhabited precondition. -/
theorem no_total {Sg : Specs (model N)} {E : EffAlg (model N)}
    (L : LTyR (model N) [] out) (P : Assn (model N) []) (ε : E.E [])
    (hne : ∃ γ w, w ∈ P.sat γ) :
    ¬ Der Sg E (.reg .tot L (separated N) P ε) :=
  Proofs.no_total N L P ε hne

/-- The partial grade and the equation both survive expansion. -/
theorem separated_partial :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .part (finish N) (separated N) .emp (Fx.detNb.both (Fx.none.both Fx.one))) ∧
    Der (specs N) (HeapTypicality.effects N) (.eqReg (finish N) (separated N) (adjacent N) .emp) :=
  Proofs.separated_partial N

/-- Stoup β immediately inside a lambda. -/
theorem under_lam : Contract (before N) (after N) :=
  .lam (.reg (.slet _ _))

/-- In the other direction the read-only example loses even partial typing,
and the equation fails for every entry effect. Uses the base S4 counterexample. -/
theorem read_failure :
    let L := LTyR.arr (I := model N) .unit .top Fx.one
    (∃ φ, Der (specs N) (HeapTypicality.effects N) (.lab .tot L (before N) (entry N φ))) ∧
    (∀ m φ, ¬ Der (specs N) (HeapTypicality.effects N) (.lab m L (after N) (entry N φ))) ∧
    (∀ φ, ¬ Der (specs N) (HeapTypicality.effects N) (.eqLab L (before N) (after N) (entry N φ))) :=
  Proofs.read_failure N

end SSA.BasePreservation.Limits
