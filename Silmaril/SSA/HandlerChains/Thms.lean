module

public import Silmaril.SSA.HandlerChains.Defs
public import Silmaril.SSA.HandlerChains.Walk.Thms
public import Silmaril.SSA.RecordDerivations.Thms
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.SSA.RuleCorrespondence.Heap
import Silmaril.Proofs.SSA.HandlerChains.Merge
import Silmaril.Proofs.SSA.HandlerChains.Extract
import Silmaril.Proofs.SSA.HandlerChains.Senders
import Silmaril.Proofs.SSA.HandlerChains.Table

/-! # Derive binary label meet across independent chains of stoup lets

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains
open Ref SSA.Std BaseStructure RecordDerivations Nom SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {l : sig.LTy} {A B : sig.Ty} {bs : List sig.Ty}
    {L : LTyR (model N) Γ l} {P Q : Assn (model N) (A :: Γ)}
    {p q : Chain N Γ l A bs} {φ ψ : Fx}

variable {S : Specs (model N)}
local notation "I" => model N

/-! ## Sender typing -/

theorem NoPrivate.of_noChoice {U : Assn I (A :: B :: Γ)} (u : NoChoice U) : NoPrivate U :=
  fun _ _ _ h => u.supp_subset_fam h

theorem Sender.jump (v : Tm sig .pure Γ B) : Sender N (.app .stoup v) :=
  .real (r := .app .stoup v) trivial

/-- A compatible offered part really can be acquired in *every* frame.
The offer carries no private names, so the machine step binds none. -/
theorem NoPrivate.acquire {r : RTm I (A :: Γ) l .reg} {U : Assn I (A :: Γ)} (u : NoPrivate U)
    {γ : (model N).env Γ} {x : (model N).ty A} {h w z : Heap N} (a : h ∈ U.sat (γ, x))
    (j : Join w h z) : (model N).M.Step ((RTm.inhale A U r).den γ) w ∅ (r.den (γ, x)) z :=
  Proofs.acquire u a j

/-- Such acquisitions preserve typing completeness of the continuation. -/
theorem Complete.inhale {U : Assn I (A :: Γ)} {r : RTm I (A :: Γ) l .reg}
    (u : NoPrivate U) (hr : Complete S r) : Complete S (.inhale A U r) :=
  Proofs.inhale u hr

/-- Semantic partial typing suffices for these senders, at every exit record. -/
theorem Sender.complete {r : RTm I Γ l .reg} (h : Sender N r) : Complete (specs N) r :=
  Proofs.complete h

theorem Supported.anchors (s : Supported p q) : Anchors (specs N) p q :=
  Proofs.anchors s

/-! ## Extract and combine label proofs -/

theorem Walk.refl (h : D (specs N) (.lab .part L (label p) (.arr A P φ))) : Walk (specs N) L P p p :=
  Proofs.walk_refl h

/-- Recover intermediate stages without assuming their forms, typings or
membership in the endpoint grammar. -/
theorem extract (d : Outer StageRule (.eqLab L (label p) (label q) (.arr A P φ))) :
    Walk (specs N) L P p q :=
  Proofs.extract d

/-- Independent cuts through stoup congruence, with one sender
admitting semantic typing reconstruction at each depth. -/
theorem combine (c : SoundContracts S) (a : Anchors S p q)
    (d : Walk S L P p q) (e : Walk S L Q p q) :
    D S (.eqLab L (label p) (label q) (port (P.or Q))) :=
  Proofs.combine c a d e

/-- Binary label meet at an arrow in the original base calculus.
Both premise proofs allow transitivity and stoup congruence with different
cuts. Exclude the seven rules in `StageRule` along label equations only.
At each internal jump check one sender on either endpoint. -/
theorem meet (s : Supported p q)
    (d : Outer StageRule (.eqLab L (label p) (label q) (.arr A P φ)))
    (e : Outer StageRule (.eqLab L (label p) (label q) (.arr A Q ψ))) :
    Der (specs N) (HeapTypicality.effects N)
      (.eqLab L (label p) (label q) ((LTyR.arr A P φ).meet (.arr A Q ψ))) :=
  (combine (standard N) s.anchors (extract d) (extract e)).effEqLab rfl rfl

section Jump
variable {x y : Chain N Γ l A (B :: bs)}

/-- Both halves of the new union cut, and a typing of its middle term.
Exchange the endpoints when the known sender is on the right. -/
theorem through_cross (c : SoundContracts S) (f : Complete S x.1) (a : Anchors S x.2 y.2)
    (d : Walk S L P x y) (e : Walk S L Q x y) :
    D S (.eqLab L (label x) (cross x y) (port (P.or Q))) ∧
    D S (.lab .part L (cross x y) (port (P.or Q))) ∧
    D S (.eqLab L (cross x y) (label y) (port (P.or Q))) :=
  Proofs.through_cross c f a d e

/-- A necessary condition for this particular normalization. Equivalence
of entire clients does not generally imply agreement of their senders. -/
theorem Walk.head_agree (d : Walk S L P x y) (c : SoundContracts S) : AgreeReg x.1 y.1 P :=
  Proofs.head_agree d c

end Jump

/-! ## Additional region equations -/

/-- An empty-table derivation lifts regardless of the added equations. -/
theorem extend (T : Specs I) {j : Judg I (HeapTypicality.effects N)}
    (d : D (specs N) j) : D (extended T) j :=
  Proofs.extend T d

/-- Here the region proofs *may use* additional equations. Require
soundness of each such instance and the §4.1 endpoint typings in Block. -/
theorem meet_with_table (T : Specs I)
    (ht : ∀ {Δ k} (X : LTyR I Δ k) (r s : RTm I Δ k .reg) R, T.ax X r s R → EqReg X r s R)
    (h : Supported p q) (d : Walk (extended T) L P p q) (e : Walk (extended T) L Q p q)
    (φ ψ : Fx) :
    D (extended T) (.eqLab L (label p) (label q) ((LTyR.arr A P φ).meet (.arr A Q ψ))) :=
  (combine (S := extended T) ⟨specs_valid, ht⟩ (Proofs.lift_anchors T h) d e).effEqLab rfl rfl

open RuleCorrespondence

/-- The walks may use the released heap equations. Keep both endpoint
derivations at every region comparison. -/
theorem meet_heap (h : Supported p q) (d : Walk (baseSpecs N) L P p q)
    (e : Walk (baseSpecs N) L Q p q) (φ ψ : Fx) :
    D (baseSpecs N) (.eqLab L (label p) (label q) ((LTyR.arr A P φ).meet (.arr A Q ψ))) :=
  meet_with_table (baseSpecs N) (fun _ _ _ _ a => heap_valid a.1 a.2.1 a.2.2) h d e φ ψ

end SSA.HandlerChains
