module

public import Silmaril.SSA.RestrictiveExits.HavocDepth.Thms
public import Silmaril.SSA.RestrictiveExits.Partial.Defs
public import Silmaril.SSA.RestrictiveExits.Outer.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.HavocOuter.Response

/-!
# Which outer laws can move allocation past a precise havoc?

**Neel Krishnaswami**, *ssa-v2*, concurrent §4.8 and L1 at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See [the notice](../../../../NOTICES/KrishnaswamiSSA/README.md) and
[the guide](../../../../docs/ssa/ssa-v2/comparisons/havoc-outer.md).

These new Silmaril results concern the laws needed for derivability.
The original heap axioms, typing rules and inner theory are fixed.
`Outer.Der` varies only the additional laws allowed at the outer flag.
-/

public section

namespace SSA.HavocOuter

open Ref SSA.Std Nom SepAlg HavocDerivations Silmaril.SSA.RestrictiveExits
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "Selected" => Outer.Der (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "Loc" => Ty.base SBase.loc

variable {A : Outer.Law → Prop} {Q P : Assn (model 𝔸) Γ} {w : Tm sig .pure Γ (.base .val)}
  {L : LTyR (thr 𝔸).parts Γ (.arr Loc)} {R : CAssn (thr 𝔸) Γ}
  {p : Placement} {γ : (model 𝔸).env Γ} {u g : Heap 𝔸} {c : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml}

/-- A single token-free input with at least two cells in the reset
part requires both a fork cancellation and a fork motion law. The
remainder heap, obligations and return contract may be arbitrary.
Only determinacy at the given environment is needed. -/
theorem needs_forks (ne : p ≠ .after)
    (d : ((Q.wk (A := .unit)).fam γ).Determinate) (hc : c ∈ R.sat γ) (ht : c.1.2 = emp)
    (hu : u ∈ Q.sat γ) (j : Join u g c.1.1) (big : 1 < u.dom.card)
    (h : Selected A (.eqReg true L (p.region Q SEOp.alloc w (response Loc))
      (Placement.after.region Q SEOp.alloc w (response Loc)) R)) :
    (A .forkJoin ∨ A .forkFirst) ∧ (A .forkFork ∨ A .forkPast) :=
  Proofs.needs_forks ne d hc ht hu j big h

variable (sel : (∀ a, A a → Partial.withoutForkCancellation a) ∨
    (∀ a, A a → Partial.withoutForkMotion a))
  (ne : p ≠ .after) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
  (sub : P.Entails Q)

include sel ne hd sub

/-- When either pair of fork laws is missing, one cell is the
exact upper bound on the incoming part. Both placements return the
fresh address. The size of the refill is unrestricted. -/
theorem response_iff :
    Selected A (.eqReg true (resultType Q SEOp.alloc w .unit)
      (p.region Q SEOp.alloc w (response Loc)) (Placement.after.region Q SEOp.alloc w (response Loc))
      (liftA T P)) ↔ ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1 :=
  Proofs.response_iff sel ne hd sub

local notation "post" => Spec.postAt (Specs.sp (specs 𝔸) SEOp.alloc)

/-- The same criterion for all concurrent remainders and all
partially typed suffixes at the split postcondition. A particular
suffix need not reveal the address. -/
theorem suffix_iff :
    (∀ (F : CAssn T Γ) (k : sig.LTy) (K : LTyR (thr 𝔸).parts Γ k) (r : CTm T (Loc :: Γ) k .reg) (ε : Fx),
      D (.reg .part K.wk r (input Q.wk (post w .unit) F.wk) ε) →
      Selected A (.eqReg true K (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r)
        ((liftA T P).star F))) ↔ ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1 :=
  Proofs.suffix_iff sel ne hd sub

/-- The criterion still applies after expanding allocation under a
common private name binder, including at a stronger entry predicate. -/
theorem private_iff :
    Selected A (.eqReg true (resultType Q SEOp.alloc w .unit) (.new (HavocAllocation.body p Q w (response Loc)))
      (.new (HavocAllocation.body .after Q w (response Loc))) (liftA T P)) ↔
    ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1 :=
  Proofs.private_iff sel ne hd sub

end SSA.HavocOuter
