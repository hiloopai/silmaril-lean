module

public import Silmaril.SSA.RARunContexts.Defs
public import Silmaril.SSA.RARunContexts.Grammar.Thms
public import Silmaril.SSA.StandardClosedRuns.Framing.Thms
public import Silmaril.SSA.RAStandardOrder.Thms
import Silmaril.Proofs.SSA.RARunContexts.Context

/-!
# RA adequacy in Neel Krishnaswami's unrestricted run contexts

See `docs/ssa/ssa-v2/comparisons/ra-run-contexts.md` for the two
program grammars and the roles of name supports and postcondition growth.
-/

public section

namespace SSA.RARunContexts

open Nom SepAlg Pool RAV
open Refinement.ClosedOverPlus (closed)
open scoped ProdAlg

variable {A W Mem F : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] {S H : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)] {M : Machine A S W}
  (R : Over M Mem) {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {s D : Finset A} {r r' : Fill A S F H} {X : Type} [Nominal A X]
  {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
  {Q : Finset A → Set (X × Part A W F)} {h : W} {V : RA.View A} {m : Mem}

/-- Every independent closing test can be retyped by forgetting its return post. -/
theorem CtxLe.independent {R : Over M Mem} (a : CtxLe R sem ty s r r') :
    RAStandardOrder.CtxLe R sem ty s r r' :=
  ⟨a.left, a.right, fun ctx _ hc =>
    a.test (toAuthor ctx (fun _ => Set.subset_univ _) monotone_const) hc⟩

/-- If the hole posts grow, both grammars give the same RA refinement. -/
theorem le_iff_independent (holes : ∀ k γ, Monotone (ty.post k γ)) :
    CtxLe R sem ty s r r' ↔ RAStandardOrder.CtxLe R sem ty s r r' :=
  ⟨CtxLe.independent, fun b => ⟨b.left, b.right, fun ctx hc =>
    b.test (toIndependent R.sc_w1 holes (ctx.mono Finset.subset_union_left) monotone_const)
      Finset.subset_union_right hc⟩⟩

variable (hf : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
include hf

/-- Substitution gives SC validity for the actual main, hence no reachable RA
fault and agreement on exits, divergence and possible blocking. -/
theorem holed (hr : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r)
    (ctx : V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hc : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Φ r).forget, Views.init V) m ∧
      closed R (Φ r) V m = M.withSched.outPlus (run (St.init (Φ r).forget)) (R.erase m) :=
  Proofs.holed R hf hr ctx hc

/-- RA preserves and reflects the author's SC contextual comparison. The SC
bounds on the supports of the input and frame are unnecessary on the RA side. -/
theorem ctxLe_iff : CtxLe R sem ty s r r' ↔ V4b3f8f5b.SC.Pool.Fill.CtxLeRuns M sem ty s r r' :=
  Proofs.compare_iff R hf (@OutLe)

/-- No growth hypotheses on the hole posts are needed for this equivalence. -/
theorem ctxEq_iff : CtxEq R sem ty s r r' ↔ V4b3f8f5b.SC.Pool.Fill.CtxEqRuns M sem ty s r r' :=
  Proofs.compare_iff R hf (fun x y => x = y)

/-- Neither side can fault, so equality is exactly mutual refinement. -/
theorem eq_iff_both : CtxEq R sem ty s r r' ↔ CtxLe R sem ty s r r' ∧ CtxLe R sem ty s r' r :=
  Proofs.eq_iff_both R hf

/-- The compared programs may use arbitrary intermediate posts at binds. -/
theorem eq_iff_independent (holes : ∀ k γ, Monotone (ty.post k γ)) :
    CtxEq R sem ty s r r' ↔ RAStandardOrder.CtxEq R sem ty s r r' :=
  (eq_iff_both R hf).trans (and_congr (le_iff_independent R holes) (le_iff_independent R holes))

/-- Pointwise SC order suffices for every RA test under I0. -/
theorem ctxLe (h0 : ∀ a w, M.step a w ≠ some ∅)
    (a : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r) (b : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r')
    (le : Fill.LeR M sem ty s r r') : CtxLe R sem ty s r r' :=
  (ctxLe_iff R hf).2 (V4b3f8f5b.SC.Pool.Fill.ctxLeR_runs R.sc_w1 (fun k => (R.sc_localAct k).persAct)
    R.sc_equivariant R.sc_noInvent h0 hf a b le)

end SSA.RARunContexts

namespace SSA.RARunContexts

open Designated Designated.Ref Designated.SC Designated.SC.Std RunEffects.Judgment
open scoped ProdAlg

variable {A Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A Mem]
  (R : RAV.Over (model A).Mt Mem) {K : Bool → SSA.Ref.CRuleD16 → Prop} {b : Bool}
  {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {N : LTyR (thr A).parts Γ k}

/-- Unrestricted standard region equations in the author's run grammar. -/
theorem regionEq {r u : CTm (thr A) Γ ξ l .reg} {P : CAssn (thr A) Γ}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) K (.eqReg b L r u P)) :
    CtxEq R (thr A).sem (regTy L P) ∅ (regFill r) (regFill u) :=
  (eq_iff_independent R (thr A).sem_smul (fun _ _ => monotone_const)).2 (RAStandardOrder.regionEq R d)

/-- The incoming value of a label can vary from call to call. -/
theorem labelEq {t v : CTm (thr A) Γ ξ l (.lab k)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) K (.eqLab b L t v N)) :
    CtxEq R (thr A).sem (Label.ty L N) ∅ (Label.fill t) (Label.fill v) :=
  (eq_iff_independent R (thr A).sem_smul (fun _ _ => monotone_const)).2 (RAStandardOrder.labelEq R d)

end SSA.RARunContexts
