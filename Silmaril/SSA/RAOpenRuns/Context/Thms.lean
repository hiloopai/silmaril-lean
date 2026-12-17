module

public import Silmaril.SSA.RAOpenRuns.Context.Defs
public import Silmaril.SSA.RAOpenRuns.Order.Thms
public import Silmaril.SSA.StandardClosedRuns.Equations.Thms

/-!
# Open RA substitution and closed contextual consequences

Silmaril corollaries of Neel Krishnaswami's run calculus. Closing a
program uses I0, which is unnecessary for the open comparison.
-/

public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {H : ActSig.{0}} [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]
  {R : Over M Mem} {ty : HoleTy A W F H} {s D : Finset A} {r r' : Fill A S F H}
  {Φ : Fill A S F H → Tree (thrSigF A F S).R X} {p : Part A W F}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}

/-- A pointwise comparison needs no sixth SC clause. -/
theorem fillLe_iff (R : Over M Mem) : FillLe R sem ty s r r' ↔ Fill.LeR M sem ty s r r' := by
  simp only [FillLe, Fill.LeR, RAOpenRuns.LeRet, Pool.LeRet, leR_iff]

/-- Lift a pair of well-typed equivalent SC fillings. -/
theorem equation (R : Over M Mem)
    (a : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r) (b : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r')
    (e : Fill.EquivR M sem ty s r r') : Equation R sem ty s r r' :=
  ⟨a, b, (fillLe_iff R).mpr fun i γ d p s g h m => (e i γ d p s g h m).1,
    (fillLe_iff R).mpr fun i γ d p s g h m => (e i γ d p s g h m).2⟩

variable (hf : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
include hf

/-- Open contextual refinement, including when the program itself may stop.
The postconditions of intermediate binds need not be monotone. -/
theorem holed (le : FillLe R sem ty s r r')
    (a : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r) (b : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r')
    (test : V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q Sp D p) (hd : s ⊆ D) :
    LeR R sem Sp D (Φ r) (Φ r') p :=
  (leR_iff R).mpr (test.leR R.sc_w1 (fun a => (R.sc_localAct a).persAct)
    R.sc_equivariant R.sc_noInvent hf a b ((fillLe_iff R).mp le) hd)

/-- Compare the two filled programs in every compatible open observer. -/
theorem Equation.holed (eq : Equation R sem ty s r r')
    (test : V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q Sp D p) (hd : s ⊆ D) :
    LeR R sem Sp D (Φ r) (Φ r') p ∧ LeR R sem Sp D (Φ r') (Φ r) p :=
  ⟨RAOpenRuns.holed hf eq.forward eq.left eq.right test hd,
    RAOpenRuns.holed hf eq.backward eq.right eq.left test hd⟩

/-- Consequence for the original closed RA scheduler, erasing returned histories. -/
theorem closed (h0 : ∀ a w, M.step a w ≠ some ∅) (le : FillLe R sem ty s r r')
    (a : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r) (b : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r') :
    RARunContexts.CtxLe R sem ty s r r' :=
  RARunContexts.ctxLe R hf h0 a b ((fillLe_iff R).mp le)

/-- With no defined empty base actions, both inclusions give equality of closed outcomes. -/
theorem Equation.closed (h0 : ∀ a w, M.step a w ≠ some ∅) (eq : Equation R sem ty s r r') :
    RARunContexts.CtxEq R sem ty s r r' :=
  (RARunContexts.eq_iff_both R hf).mpr ⟨RAOpenRuns.closed hf h0 eq.forward eq.left eq.right,
    RAOpenRuns.closed hf h0 eq.backward eq.right eq.left⟩

end SSA.RAOpenRuns

namespace SSA.RAOpenRuns

open Designated Designated.Ref Designated.SC Designated.SC.Std RunEffects.Judgment
open scoped ProdAlg

variable {A Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A Mem]
  (R : RAV.Over (model A).Mt Mem) {K : Bool → SSA.Ref.CRuleD16 → Prop} {b : Bool}
  {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {N : LTyR (thr A).parts Γ k}

/-- Standard region equations, at either flag, on open RA pools. -/
theorem regionEq {r u : CTm (thr A) Γ ξ l .reg} {P : CAssn (thr A) Γ}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) K (.eqReg b L r u P)) :
    Equation R (thr A).sem (regTy L P) ∅ (regFill r) (regFill u) := by
  have e : CEqRegRuns (poolEqRuns A) L r u P := standard_semOrder d
  exact equation R (V4b3f8f5b.Ref.validRegRuns_hasRuns e.left) (V4b3f8f5b.Ref.validRegRuns_hasRuns e.right)
    (V4b3f8f5b.SC.PoolEqAtRuns.equivR fun γ q m D g h => (e γ q m D g h).2.2)

/-- A label hole can receive a different incoming value on each call. -/
theorem labelEq {t v : CTm (thr A) Γ ξ l (.lab k)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) K (.eqLab b L t v N)) :
    Equation R (thr A).sem (Label.ty L N) ∅ (Label.fill t) (Label.fill v) := by
  have e : CEqLabRuns (poolEqRuns A) L t v N := standard_semOrder d
  exact equation R (Label.valid_iff.mpr e.left) (Label.valid_iff.mpr e.right) (StandardClosedRuns.labelEquiv e)

end SSA.RAOpenRuns
