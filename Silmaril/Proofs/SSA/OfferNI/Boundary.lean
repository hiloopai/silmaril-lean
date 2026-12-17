module

public import Silmaril.SSA.OfferNI.Defs

/-! Predicates on the letters of the separating test. They inspect the
outside part, so are the same on both sides of literal history inclusion. -/

@[expose] public section

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

abbrev Safe (w : A) (Q : Std.Fml A) (r : Payload A) := w ∉ supp Q → w ∉ supp r

def Clear (w : A) (T : Table A) : Prop := ∀ i Q r, Holds T i Q r → Safe w Q r

def Sends (w : A) (g : Payload A) : MvLbl A (Heap A) (Std.Fml A) X → Prop
  | .node (.newlock _ Q r) => Safe w Q r
  | .node (.release a r) => ∀ cl, g.2.2.1.val a = some cl → Safe w cl.fml r
  | .node (.stop a r) => ∀ Q, g.2.2.2.val a = some ⟨Q⟩ → Safe w Q r
  | _ => True

def Reads (w : A) (g : Payload A) : MvLbl A (Heap A) (Std.Fml A) X → Prop
  | .node (.acquire a r) | .node (.destroy a r) => ∀ cl, g.2.2.1.val a = some cl → Safe w cl.fml r
  | .node (.join a r) => ∀ Q, g.2.1.val a = some ⟨Q⟩ → Safe w Q r
  | .cont t x p o => w ∉ (MvLbl.cont t x p o).given
  | _ => True

end SSA.Pool.OfferNI.Proofs
