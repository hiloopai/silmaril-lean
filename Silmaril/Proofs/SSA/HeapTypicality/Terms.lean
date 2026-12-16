module

public import Silmaril.SSA.HeapTypicality.Terms.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Graph
import Silmaril.Proofs.SSA.HeapTypicality.Transfer

/-! One syntactic quotient has the same interpretation throughout the fixed class. -/

public section

namespace SSA.HeapTypicality.Proofs

open Ref SSA.Std Terms Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}

theorem independent (I : Class N) (r : Region L P) :
    observe I r = observe (distinguished N) r := by
  funext γ w hw g z hj
  exact safe_out I.property r.term γ z ((sound r.cert).1.typ γ w hw g z hj).1

theorem respects (I : Class N) (r s : Region L P) (e : r ≈ s) : observe I r = observe I s := by
  rw [independent I r, independent I s]
  funext γ w hw g z hj
  exact (sound e).2.2 γ w hw g z hj

theorem separate {Q : Assn (model N) Γ} (r s : Regions L (P.or Q))
    (hl : P.Entails (P.or Q)) (hr : Q.Entails (P.or Q))
    (h : restrict hl r = restrict hl s) (h' : restrict hr r = restrict hr s) : r = s := by
  induction r using Quotient.inductionOn with | _ r =>
  induction s using Quotient.inductionOn with | _ s =>
  exact Quotient.sound (Der.orEq (Quotient.exact h) (Quotient.exact h'))

theorem faithful {A : sig.Ty} {U : Assn (model N) (A :: Γ)} {φ : Fx}
    {r s : Region (.arr A U φ) P} {d n d' n' : ℕ}
    (hr : Block A d n (realize (model N) r.term)) (hs : Block A d' n' (realize (model N) s.term))
    (hp : Named P) (hb : OneLive n (realize (model N) r.term) P)
    (I : Class N) (he : observe I r = observe I s) : Quotient.mk' r = Quotient.mk' s := by
  rw [independent I r, independent I s] at he
  have ha : AgreeReg (realize (model N) r.term) (realize (model N) s.term) P := by
    intro γ w hw g z hj
    exact congrArg (fun f : Observation (.arr A) P => f γ w hw g z hj) he
  exact Quotient.sound ((equation_iff hr hs hp hb).mp ⟨(sound r.cert).1, (sound s.cert).1, ha⟩)

end SSA.HeapTypicality.Proofs
