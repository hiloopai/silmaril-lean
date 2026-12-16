module

public import Silmaril.SSA.BaseInsertion.Signature.RecordTests.Defs
import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Data
import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Equation
import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Outcomes
import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Tests

/-!
# Which redirected inputs can test a final label equation?

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.1, 4.11 and
theory and proof §1.9. The signature retains the five built-in actions
and adds `reserve`. All 123 rules are available. See the accompanying
`README.md` and `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseInsertion.Signature.RecordTests

open Ref Nom SepAlg BaseRuleRepair

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {L : LTyR (model N) Γ l} {M R : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}
  {γ : (model N).env Γ} {x : (model N).lab k} {p f w : Heap N} {a : N}

/-! ## The pair that rules out hidden targets -/

/-- The original labels have both partial typings and an equation at every stoup and record. -/
theorem test_eq (L : LTyR (model N) Γ l) (M : LTyR (model N) Γ k) :
    TypedEquation (specs N) (effects N) L (test .opaque) (test .direct) M :=
  Proofs.test_eq L M

/-- Both redirected endpoints still have derivable typings, even at contracts mentioning the target. -/
theorem external_type (s : Source) (L : LTyR (model N) (loc :: Γ) l)
    (M : LTyR (model N) (loc :: Γ) k) :
    Der (specs N) (effects N) (.lab .part L (external (test s)) (M.set .none)) :=
  Proofs.external_type s L M

/-- No fault, successful exit or possible divergence. The frame may already own the target. -/
theorem opaque_out (γ : (model N).env Γ) (a : N) (ha : a ∉ supp γ)
    (x : (model N).lab k) (w : Heap N) :
    (model N).M.out ((external (test (l := l) .opaque)).den (γ, a) x) w = some ∅ :=
  Proofs.opaque_out γ a ha x w

/-- No fault and exactly the divergence outcome. -/
theorem direct_out (γ : (model N).env Γ) (a : N) (x : (model N).lab k) (w : Heap N) :
    (model N).M.out ((external (test (l := l) .direct)).den (γ, a) x) w = some {none} :=
  Proofs.direct_out γ a x w

/-- A selector sound at even one point must choose a name already in the environment.
An address supplied only by the entry argument, footprint or frame cannot qualify. -/
theorem SoundAt.visible (h : SoundAt L M γ x w a) : a ∈ supp γ :=
  Proofs.visible h

/-! ## Addresses in the old context -/

theorem Exposed.of_var (v : Var Γ loc) : Exposed γ ((model N).var v γ) :=
  Proofs.of_var v

theorem Exposed.lift {A : sig.Ty} (e : Exposed γ a) (y : (model N).ty A) :
    Exposed (Γ := A :: Γ) (γ, y) a :=
  Proofs.lift_exposed e y

theorem Exposed.of_data (hc : ∀ B ∈ Γ, DataSort B) (ha : a ∈ supp γ) : Exposed γ a :=
  Proofs.data_exposed hc ha

/-- The full equation suffices. No redirected typing premise is needed. -/
theorem Exposed.matches (e : Exposed γ a) (d : Der (specs N) (effects N) (.eqLab L t u M))
    (hp : p ∈ M.at γ x) (j : Join p f w) : Matches t u γ x w a :=
  Proofs.exposed_match d e hp j

/-- At any admitted and framed input in a sequential data context this criterion is exact. -/
theorem soundAt_iff (hc : ∀ B ∈ Γ, DataSort B) (hp : p ∈ M.at γ x) (j : Join p f w) :
    SoundAt L M γ x w a ↔ a ∈ supp γ :=
  ⟨SoundAt.visible, fun ha _ _ d _ _ => (Exposed.of_data hc ha).matches d.equation hp j⟩

/-! ## The two final records -/

/-- No condition on the context sorts if the particular name is exposed. -/
theorem Exposed.meet (e : Exposed γ a)
    (d : TypedEquation (specs N) (effects N) L t u M)
    (d' : TypedEquation (specs N) (effects N) L t u R)
    (hp : p ∈ (M.meet R).at γ x) (j : Join p f w) : Matches t u γ x w a :=
  Proofs.exposed_meet d.equation d'.equation e hp j

/-- The witness may have arbitrary support and need not be unique. -/
theorem Exposed.ex {A : sig.Ty} {B : LTyR (model N) (A :: Γ) k} (e : Exposed γ a)
    (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk B)
    (hp : p ∈ B.ex.at γ x) (j : Join p f w) : Matches t u γ x w a :=
  Proofs.exposed_ex d.equation e hp j

/-- The selector need only be sound at the conclusion. No coherence with the two premises is assumed. -/
theorem SoundAt.meet (hc : ∀ C ∈ Γ, DataSort C) (h : SoundAt L (M.meet R) γ x w a)
    (d : TypedEquation (specs N) (effects N) L t u M)
    (d' : TypedEquation (specs N) (effects N) L t u R)
    (hp : p ∈ (M.meet R).at γ x) (j : Join p f w) : Matches t u γ x w a :=
  (Exposed.of_data hc h.visible).meet d d' hp j

/-- Only the old context must be a data context. No selector in the witness context is needed. -/
theorem SoundAt.ex {A : sig.Ty} {B : LTyR (model N) (A :: Γ) k}
    (hc : ∀ C ∈ Γ, DataSort C) (h : SoundAt L B.ex γ x w a)
    (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk B)
    (hp : p ∈ B.ex.at γ x) (j : Join p f w) : Matches t u γ x w a :=
  (Exposed.of_data hc h.visible).ex d hp j

end SSA.BaseInsertion.Signature.RecordTests
