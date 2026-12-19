module

public import Silmaril.SSA.RecordSaturation.Thms

/-! # Where can a recursive comparison be reused?

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

@[expose] public section
namespace SSA.FeedbackMeet

open Ref BaseRuleRepair RecordSaturation
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}

/-- Inclusion of entries, with no condition on their grades. -/
def Inside (U V : LTyR I Γ k) : Prop := ∀ γ x, U.at γ x ⊆ V.at γ x

/-- Bind the same feedback handler twice, leaving each call site its own refinement. -/
def split (b : RTm I Γ (.prod j (.prod k k)) (.lab k)) : RTm I Γ (.prod j k) (.lab k) :=
  .slet (.pair (.fst .stoup) (.pair (.snd .stoup) (.snd .stoup))) b

/-- One round at a fixed seed and feedback handler. Neither is inlined under a binder. -/
def round (s : RTm I Γ l (.lab j)) (r : RTm I Γ (.prod j k) (.lab k))
    (x : RTm I Γ l (.lab k)) : RTm I Γ l (.lab k) :=
  .slet (.pair s x) r

/-- Finite backward propagation within an invariant B, starting at the two
premise records M and V. A loop may run indefinitely. The backward argument
stops when a call can use an existing comparison, possibly in a frame.
There are no label equation premises in this test. -/
inductive Reach (Sg : Specs I) (E : EffAlg I) (K : LTyR I Γ j)
    (r : RTm I Γ (.prod j k) (.lab k)) (B M V : LTyR I Γ k) : LTyR I Γ k → Prop
  | left : Inside M B → Reach Sg E K r B M V M
  | right : Inside V B → Reach Sg E K r B M V V
  | frame {U D} : Reach Sg E K r B M V U → Inside D B → Inside D (close U) →
      Reach Sg E K r B M V D
  | cover {U T} : Reach Sg E K r B M V U → Reach Sg E K r B M V T →
      BaseRecordEquality.Covered U T → Reach Sg E K r B M V (U.meet T)
  | next {U D} : Reach Sg E K r B M V U → Inside D B →
      Der Sg E (.lab .part (K.prod (U.set .none)) r (D.set .none)) → Reach Sg E K r B M V D
  | calls {U T D b} : Reach Sg E K r B M V U → Reach Sg E K r B M V T →
      Inside D B → r = split b →
      Der Sg E (.lab .part (K.prod ((U.set .none).prod (T.set .none))) b (D.set .none)) →
      Reach Sg E K r B M V D

variable {z : S.LTy}

/-- One left round with the mediator applied at the back edge. -/
def via (r : RTm I Γ (.prod j k) (.lab k)) (h : RTm I Γ z (.lab k)) :
    RTm I Γ (.prod j z) (.lab k) :=
  .slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) r

/-- Partial typings needed to bind a single round of either loop. -/
structure Rounds (Sg : Specs I) (E : EffAlg I) (K : LTyR I Γ j)
    (r : RTm I Γ (.prod j k) (.lab k)) (v : RTm I Γ (.prod j z) (.lab z))
    (h : RTm I Γ z (.lab k)) (B : LTyR I Γ k) (X : LTyR I Γ z) : Prop where
  first : Der Sg E (.lab .part (K.prod (B.set .none)) r (B.set .none))
  second : Der Sg E (.lab .part (K.prod (X.set .none)) v (X.set .none))
  map : Der Sg E (.lab .part (X.set .none) h (B.set .none))

/-- The original simulation test on one invariant. It is checked
independently at each of the two premise domains. -/
structure Grades (Sg : Specs I) (E : EffAlg I) (K : LTyR I Γ j)
    (r : RTm I Γ (.prod j k) (.lab k)) (v : RTm I Γ (.prod j z) (.lab z))
    (h : RTm I Γ z (.lab k)) (M : LTyR I Γ k) (X : LTyR I Γ z) (a b c : Fx) : Prop where
  first : Der Sg E (.lab .part ((K.prod M).set .one) r (M.set a))
  second : Der Sg E (.lab .part ((K.prod X).set .one) v (X.set b))
  map : Der Sg E (.lab .tot (X.set .one) h (M.set c))
  side : c.det ∨ (a.det ∧ b.nb)

end SSA.FeedbackMeet
