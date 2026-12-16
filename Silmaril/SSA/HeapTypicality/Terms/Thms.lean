module

public import Silmaril.SSA.HeapTypicality.Terms.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Terms

/-! # A uniform interpretation of derivable region classes -/

public section

namespace SSA.HeapTypicality.Terms

open Ref SSA.Std Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}

/-- The representative is irrelevant even in an implementation that extends the
standard machine on missing cells. -/
theorem respects (I : Class N) (r s : Region L P) (e : r ≈ s) : observe I r = observe I s :=
  Proofs.respects I r s e

@[expose] noncomputable def interpret (I : Class N) : Regions L P → Observation l P :=
  Quotient.lift (observe I) (respects I)

theorem uniform (I J : Class N) (t : Regions L P) : interpret I t = interpret J t :=
  Quotient.inductionOn t fun r => (Proofs.independent I r).trans (Proofs.independent J r).symm

/-- Restriction to either side of a disjunction jointly detects equality. -/
theorem separate {Q : Assn (model N) Γ} (r s : Regions L (P.or Q))
    (hl : P.Entails (P.or Q)) (hr : Q.Entails (P.or Q))
    (h : restrict hl r = restrict hl s) (h' : restrict hr r = restrict hr s) : r = s :=
  Proofs.separate r s hl hr h h'

variable {A : sig.Ty} {U : Assn (model N) (A :: Γ)} {φ : Fx} {d n d' n' : ℕ}

/-- Every partially correct block with a bounded owned heap has a representative. -/
theorem represented {r : Reg sig Γ (.arr A)} (hr : Block A d n (realize (model N) r))
    (hp : Named P) (ht : TypReg (.arr A U φ) (realize (model N) r) P) :
    ∃ t : Region (.arr A U φ) P, t.term = r :=
  ⟨⟨r, .effEq (block_total hr hp ((local_iff_typ hr hp).mpr ht)).forgetReg.reflReg rfl⟩, rfl⟩

/-- For these blocks, equality in any one of the implementations is exactly
equality in the same quotient of real syntax by standard derivations. -/
theorem faithful {r s : Region (.arr A U φ) P}
    (hr : Block A d n (realize (model N) r.term)) (hs : Block A d' n' (realize (model N) s.term))
    (hp : Named P) (hb : OneLive n (realize (model N) r.term) P) (I : Class N) :
    interpret I (Quotient.mk' r) = interpret I (Quotient.mk' s) ↔ Quotient.mk' r = Quotient.mk' s :=
  ⟨Proofs.faithful hr hs hp hb I, congrArg (interpret I)⟩

end SSA.HeapTypicality.Terms
