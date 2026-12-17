module

public import Silmaril.SSA.HavocAllocation.Binder.Thms
public import Silmaril.SSA.HavocDerivations.Boundary.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Response

/-!
# When allocation crosses a precise havoc in the inner calculus

**Neel Krishnaswami**, *ssa-v2*, concurrent §4.8 and L1 at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See [the notice](../../../../NOTICES/KrishnaswamiSSA/README.md) and
[the guide](../../../../docs/ssa/ssa-v2/comparisons/havoc-depth.md).

New Silmaril independence results for the original standard heap table.
The two placements are `.before` (exchange) and `.both` (absorption).
The action returns its private fresh address. Only the incoming part
is bounded. These results do not restrict the sizes of refills.
-/

public section

namespace SSA.HavocDepth

open Ref SSA.Std Nom SepAlg HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "Loc" => Ty.base SBase.loc

variable {Q P : Assn (model 𝔸) Γ} {w : Tm sig .pure Γ (.base .val)}
  {L : LTyR (thr 𝔸).parts Γ (.arr Loc)} {R : CAssn (thr 𝔸) Γ}
  {p : Placement} {γ : (model 𝔸).env Γ} {u g : Heap 𝔸} {c : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml}

/-- Necessary at even one input, with any return contract and any remainder.
Only determinacy at this environment is needed. The action returns directly
to the stoup, and the address is bound on both sides. -/
theorem response_bound (ne : p ≠ .after)
    (d : ((Q.wk (A := .unit)).fam γ).Determinate) (hc : c ∈ R.sat γ)
    (hu : u ∈ Q.sat γ) (j : Join u g c.1.1)
    (h : D (.eqReg false L (p.region Q SEOp.alloc w (response Loc))
      (Placement.after.region Q SEOp.alloc w (response Loc)) R)) :
    u.dom.card ≤ 1 :=
  Proofs.response_bound ne d hc hu j h

/-- Sharp inner criterion for the private response. The input can specify a
stronger heap predicate than the precise predicate used for refill. -/
theorem response_iff (ne : p ≠ .after) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) :
    D (.eqReg false (resultType Q SEOp.alloc w .unit)
      (p.region Q SEOp.alloc w (response Loc)) (Placement.after.region Q SEOp.alloc w (response Loc))
      (liftA T P)) ↔ ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1 :=
  Proofs.response_iff ne hd sub

/-- The same cutoff for the expanded terms under a common fresh-name binder.
Opening the binder instead gives the stricter empty-heap criterion. -/
theorem private_iff (ne : p ≠ .after) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    D (.eqReg false (resultType Q SEOp.alloc w .unit) (.new (HavocAllocation.body p Q w (response Loc)))
      (.new (HavocAllocation.body .after Q w (response Loc))) (liftA T Q)) ↔
    ∀ γ u, u ∈ Q.sat γ → u.dom.card ≤ 1 :=
  Proofs.private_iff ne hd

variable {F : CAssn (thr 𝔸) Γ}
local notation "post" => Spec.postAt (Specs.sp (specs 𝔸) SEOp.alloc)

/-- At any guarded concurrent input, the law for all split-typed suffixes
holds precisely when the reset part can always be chosen of size at most one.
This is a universal suffix test. An individual suffix can hide the distinction. -/
theorem suffix_iff (ne : p ≠ .after) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (guard : R.Entails ((liftA T Q).star F)) :
    (∀ (k : sig.LTy) (K : LTyR (thr 𝔸).parts Γ k) (r : CTm T (Loc :: Γ) k .reg) (ε : Fx),
      D (.reg .part K.wk r (input Q.wk (post w .unit) F.wk) ε) →
      D (.eqReg false K (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r) R)) ↔
    R.Entails ((liftA T (upToSize Q 1)).star F) :=
  Proofs.suffix_iff ne hd guard

end SSA.HavocDepth
