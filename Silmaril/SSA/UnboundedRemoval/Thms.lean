module

public import Silmaril.SSA.UnboundedRemoval.Defs
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqAt.Defs
public import Silmaril.SSA.HavocResponse.Free.Defs
import Silmaril.Proofs.SSA.UnboundedRemoval.Semantics

/-! # Unbounded exhale exchange in Neel Krishnaswami's original standard heap

Independent Silmaril derivations in the unchanged concurrent rules of
*ssa-v2* at `80df7eaef18731316a51ccf036a32b6eb662b033`. See
[the guide](../../../docs/ssa/ssa-v2/comparisons/unbounded-removal.md)
and [the notice](../../../NOTICES/KrishnaswamiSSA). -/

public section
noncomputable section

namespace SSA.UnboundedRemoval

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {ε : Fx}

local notation "spec" => Specs.sp (specs 𝔸)
variable {f : SEOp} {a : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg}

variable {s : CTm (thr 𝔸) Γ k .reg}

/-- Remove the precise part before a suffix in either typing mode. -/
theorem remove_type {μ : Mode} (hd : PrecisePart Q) (h : D (.reg μ L s F ε)) :
    D (.reg μ L (remove Q s) ((liftA T Q).star F) Fx.none) :=
  Proofs.remove_type hd h

/-- Both orders are partially typable at the split, even for allocation. -/
theorem typed (hd : PrecisePart Q)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt a e)).star F.wk) ε)) :
    D (.reg .part L (remove Q (.op f a r)) (input Q ((spec f).preAt a e) F) Fx.none) ∧
      D (.reg .part L (.op f a (remove Q.wk r)) (input Q ((spec f).preAt a e) F) Fx.none) :=
  Proofs.typed hd h

/-- Move the **removal** through read, write, free or choice. The
suffix retains the action response and may use thread operations.
Neither the removed part nor the concurrent frame has a size bound. -/
theorem exchange (hn : f ≠ .alloc) (hd : PrecisePart Q)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt a e)).star F.wk) ε)) :
    D (.eqReg true L (remove Q (.op f a r)) (.op f a (remove Q.wk r))
      (input Q ((spec f).preAt a e) F)) :=
  Proofs.exchange hn hd h

section Producers

variable {P R : FmlIn (thr 𝔸) Γ} {c : CTm (thr 𝔸) Γ (.arr .unit) .reg} {δ : Fx}

/-- Run a local total producer on a separate part. Only its input
and output need thread formulas. The removed part stays in the parent. -/
theorem producer (hd : PrecisePart Q) (hl : c.Local)
    (hc : D (.reg .tot (.arr .unit R.wk.assn Fx.none) c P.assn δ))
    (h : D (.reg .part L s (R.assn.star F) ε)) :
    D (.eqReg true L (remove Q (before c s)) (before c (remove Q s))
      ((liftA T Q).star (P.assn.star F))) :=
  Proofs.transfer hd hl hc h

end Producers

/-- Factor the original havoc syntax, including both unit weakenings. -/
theorem split_reset (Q : Assn (model 𝔸) Γ) (s : CTm T Γ k .reg) :
    CTm.havoc Q s = remove Q (refill Q s) :=
  Proofs.split_reset Q s

section Havoc

variable (hn : f ≠ .alloc) (hd : PrecisePart Q)
  (h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
    (.reg .part L.wk r (input Q.wk (((specs 𝔸).sp f).postAt a e) F.wk) ε))

include hn hd h

/-- Factor the trailing reset across the primitive, leaving refill after the action. -/
theorem after :
    D (.eqReg true L (.op f a (CTm.havoc Q.wk r)) (remove Q (.op f a (refill Q.wk r)))
      (input Q ((spec f).preAt a e) F)) :=
  Proofs.after hn hd h

/-- Exact residual for exchange. The common removal remains in
both terms. In particular there is no cancellation inference here. -/
theorem commute_iff :
    D (.eqReg true L (CTm.havoc Q (.op f a r)) (.op f a (CTm.havoc Q.wk r))
      (input Q ((spec f).preAt a e) F)) ↔
    D (.eqReg true L (remove Q (refill Q (.op f a r))) (remove Q (.op f a (refill Q.wk r)))
      (input Q ((spec f).preAt a e) F)) :=
  Proofs.commute_iff hn hd h

/-- Exact residual for absorption at the given suffix. An
initial reset now stands immediately before removal of the same part. -/
theorem past_iff :
    D (.eqReg true L (CTm.havoc Q (.op f a (CTm.havoc Q.wk r))) (.op f a (CTm.havoc Q.wk r))
      (input Q ((spec f).preAt a e) F)) ↔
    D (.eqReg true L (CTm.havoc Q (remove Q (.op f a (refill Q.wk r))))
      (remove Q (.op f a (refill Q.wk r))) (input Q ((spec f).preAt a e) F)) :=
  Proofs.past_iff hn hd h

end Havoc

/-- The unit-return test characterizes reset deletion for all
frames and partially typed suffixes at the outer flag. -/
theorem erase_iff (hd : PrecisePart Q) :
    eraseTest Q true ↔
      ∀ (k : sig.LTy) (L : LTyR (T).parts Γ k) (s : CTm T Γ k .reg) (F : CAssn T Γ) (ε : Fx),
        D (.reg .part L s F ε) →
        D (.eqReg true L (CTm.havoc Q (remove Q s)) (remove Q s) ((liftA T Q).star F)) :=
  Proofs.erase_iff hd

/-- A single derivation on the removed part implies absorption
at every split for each of the four nonallocating primitives. -/
theorem past_of_erase (hn : f ≠ .alloc) (hd : PrecisePart Q) (test : eraseTest Q true)
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt a e) F.wk) ε)) :
    D (.eqReg true L (CTm.havoc Q (.op f a (CTm.havoc Q.wk r))) (.op f a (CTm.havoc Q.wk r))
      (input Q ((spec f).preAt a e) F)) :=
  Proofs.past_of_erase hn hd test h

/-- A single named cell passes the reset deletion test. -/
theorem cell_test (x : Tm sig .pure Γ (.base .loc)) : eraseTest (ptAny (𝔸 := 𝔸) x) true :=
  Proofs.cell_test x

/-- With ownership of precisely the part to be removed, the
reset is redundant for typed tree comparison and for open pools. -/
theorem erase_semantics (hd : PrecisePart Q) (h : D (.reg .part L s F ε)) :
    TEqAt L (CTm.havoc Q (remove Q s)) (remove Q s) ((liftA T Q).star F) ∧
      PoolEqAt (CTm.havoc Q (remove Q s)) (remove Q s) ((liftA T Q).star F) :=
  Proofs.erase_semantics hd h

/-- Full-table independence of the unit-return equation. The
released free counterexample gives an inhabited precise predicate
whose reset cannot be deleted before removing that very predicate. -/
theorem no_eraseTest (b : Bool) : ¬ eraseTest (HavocResponse.Free.footprint 𝔸) b :=
  Proofs.no_test b

end SSA.UnboundedRemoval
