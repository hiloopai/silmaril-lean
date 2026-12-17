module

public import Silmaril.SSA.LoopConversion.Defs
public import Silmaril.SSA.Krishnaswami.Run.Sim.Thms

/-! Semantic loop typings for Neel Krishnaswami's case (c). -/

@[expose] public section
universe u
namespace SSA.LoopConversion

open Nom SepAlg Machine

variable {A W X Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

variable (M : Machine A S W) (s : Finset A)

/-- The body may diverge and make choices. Every backedge preserves its invariant. -/
structure Body (I : X → W → Prop) (c : X → Tree S.R (Y ⊕ X)) : Prop where
  support : FunSupports (↑s : Set A) c
  actions : ∀ x, Acts (StableAct M) (c x)
  safe : ∀ x w, I x w → ¬ M.Faults (c x) w
  next : ∀ {x w a v}, I x w → M.Exits (c x) w ∅ (.inr a) v → I a v

/-- A terminating conversion. With I0 and no invention it has at least one result.
Determinacy of the result *and* final part is a separate hypothesis. -/
structure Conversion (I : X → W → Prop) (J : Z → W → Prop) (m : X → Tree S.R Z) : Prop where
  support : FunSupports (↑s : Set A) m
  actions : ∀ x, Acts (StableAct M) (m x)
  safe : ∀ x w, I x w → ¬ M.Faults (m x) w
  ends : ∀ x w, I x w → ¬ M.Diverges (m x) w
  post : ∀ {x w z v}, I x w → M.Exits (m x) w ∅ z v → J z v

/-- A forward simulation between *different* owned parts. At a backedge the
new pair must itself be related. On exit both the value and part must match. -/
structure RoundMatch (R : X → W → Z → W → Prop)
    (c : X → Tree S.R (Y ⊕ X)) (d : Z → Tree S.R (Y ⊕ Z)) : Prop where
  done : ∀ {x w z v y r}, R x w z v →
    M.Exits (c x) w ∅ (.inl y) r → M.Exits (d z) v ∅ (.inl y) r
  more : ∀ {x w z v a r}, R x w z v → M.Exits (c x) w ∅ (.inr a) r →
    ∃ b t, M.Exits (d z) v ∅ (.inr b) t ∧ R a r b t
  div : ∀ {x w z v}, R x w z v → M.Diverges (c x) w → M.Diverges (d z) v

end SSA.LoopConversion
