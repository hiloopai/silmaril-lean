module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Context.Defs
public import Silmaril.SSA.Refinement.ClosedOverPlus.Closed
import Silmaril.Proofs.SSA.Refinement.ClosedOverPlus.Context

/-!
# Contextual adequacy for deadlock-sensitive RA observations

Neel Krishnaswami, *ssa-v2*, concurrent refinement §§4.7, 4.14.
Reflection and preservation use the same hole types, contexts and SC parts.
-/

public section

namespace SSA.Refinement.ClosedOverPlus

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W Mem X : Type} [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A X]
  {M : Machine A S W}

variable {F : Type} [Nominal A F] {H : ActSig.{0}}
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]

variable (R : Over M Mem) {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {s D : Finset A} {r r' : Fill A S F H}
  {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
  {Q : Finset A → Set (X × Part A W F)} {h : W} {V : RA.View A} {m : Mem}

/-- Every typed filling in a safe, returning context gives a fault-free pool
with the same extended observations as SC. The return post need not grow. -/
theorem holed (hr : Fill.HasRev M sem ty s r)
    (ht : HoledRev M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hs : s ⊆ D) (hc : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget (Φ r)), Views.init V) m ∧
      closed R (Φ r) V m = M.withSched.outPlus (run (St.init (Tree.forget (Φ r)))) (R.erase m) :=
  Proofs.holed R hr ht hs hc

/-- Contextual inclusion for out⁺ is both preserved and reflected. -/
theorem ctxLe_iff : CtxLe R sem ty s r r' ↔ Fill.CtxLeR M sem ty s r r' :=
  Proofs.compare_iff R (@OutLe)

/-- (RA-E⁺) Contextual equality for out⁺ is both preserved and reflected.
This comparison of two machines requires neither I0 nor an equation rule. -/
theorem ctxEq_iff : CtxEq R sem ty s r r' ↔ Fill.CtxEqR M sem ty s r r' :=
  Proofs.compare_iff R (fun a b => a = b)

variable (h0 : ∀ a w, M.step a w ≠ some ∅)
  (he : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hr : Fill.HasRev M sem ty s r) (hr' : Fill.HasRev M sem ty s r')

include h0 he hr hr'

/-- Run order at the holes suffices in any such context, even without bounding
the support of the idle frame. I0 is for the SC run-order comparison. -/
theorem holed_le (hl : Fill.LeR M sem ty s r r')
    (ht : HoledRev M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hs : s ⊆ D) (hc : R.CurAt V h m) :
    OutLe (closed R (Φ r) V m) (closed R (Φ r') V m) :=
  le h0 (ht.leR R.sc_w1 (fun a => (R.sc_localAct a).persAct) R.sc_equivariant R.sc_noInvent
    he (fun _ _ _ => subset_rfl) hr hr' hl hs) hc

/-- Mutual run order at the holes gives equality also for arbitrary idle frames. -/
theorem holed_equiv (eq : Fill.EquivR M sem ty s r r')
    (ht : HoledRev M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hs : s ⊆ D) (hc : R.CurAt V h m) :
    closed R (Φ r) V m = closed R (Φ r') V m :=
  equiv h0 (ht.equivR R.sc_w1 (fun a => (R.sc_localAct a).persAct) R.sc_equivariant R.sc_noInvent
    he (fun _ _ _ => subset_rfl) hr hr' eq hs) hc

/-- The original testing domain, with inclusion of the extended observations. -/
theorem ctxLe (hl : Fill.LeR M sem ty s r r') : CtxLe R sem ty s r r' :=
  ⟨hr, hr', fun _ _ _ _ _ _ _ _ _ ht hs _ _ _ hc => holed_le R h0 he hr hr' hl ht hs hc⟩

/-- The original testing domain, with equality of the extended observations. -/
theorem ctxEq (eq : Fill.EquivR M sem ty s r r') : CtxEq R sem ty s r r' :=
  ⟨hr, hr', fun _ _ _ _ _ _ _ _ _ ht hs _ _ _ hc => holed_equiv R h0 he hr hr' eq ht hs hc⟩

end SSA.Refinement.ClosedOverPlus
