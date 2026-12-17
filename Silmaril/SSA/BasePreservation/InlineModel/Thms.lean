module

public import Silmaril.SSA.BasePreservation.InlineModel.Defs
public import Silmaril.SSA.BasePreservation.JointExits.Example.Thms
import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Scheduler

/-! # A sound interpretation and a counterexample to syntactic weakening

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A B : sig.Ty} {l k : sig.LTy} {T : sig.CTy}
local notation "Md" => model N

/-- Reindex the terms and the three parameters together. -/
theorem instrument_subst (r : RTm Md Γ l T) {a : Keys Γ} {b : Keys Δ} {σ : Subst Γ Δ}
    (e : Keys.Rel (N := N) a σ b) :
    instrument b (r.subst σ) = (instrument a r).subst σ :=
  Proofs.instrument_subst r e

/-- Instrumentation respects substitution for the stoup. -/
theorem instrument_ssubst (r : RTm Md Γ l T) (a : Keys Γ) (s : RTm Md Γ k (.lab l)) :
    instrument a (r.ssubst s) = (instrument a r).ssubst (instrument a s) :=
  Proofs.instrument_ssubst r a s

/-- All 123 base rules with the standard heap contracts and effects respect the interpretation. -/
theorem sound {j : Site.J N} (h : Proven j) : Interpreted j :=
  Proofs.sound h

variable {ε δ : Fx} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {r s : RTm (model N) Γ l .reg}

/-- A derivable region equation agrees on all framed inputs in the interpretation. -/
theorem agree (h : Proven (.eqReg L r s P)) (a : Keys Γ) :
    AgreeReg (instrument a r) (instrument a s) (P.star (a.cells none)) :=
  (sound h a).2.2

/-- At a total, noncrossing exit even the original number in the record cell is preserved. -/
theorem fixed_total (h : Proven (.reg .tot L r P ε)) (a : Keys Γ) (e : a.Clear L) (n : ℕ) :
    ValidReg .tot (L.star (a.cells (some n))) (instrument a r) (P.star (a.cells (some n))) ε :=
  sound h a (some n) (fun _ => ⟨rfl, e⟩)

/-- A reusable refutation test. Require an inhabited entry, one total writer and one partial
preserver. Their postconditions and grades may differ. The equation may use any stoup. -/
theorem separate {M L' : LTyR Md Γ l} (a : Keys Γ)
    (h : ValidReg .tot (L.star (a.cells (some 1))) (instrument a r) (P.star (a.cells (some 0))) ε)
    (k : ValidReg .part (M.star (a.cells (some 0))) (instrument a s) (P.star (a.cells (some 0))) δ)
    {γ : (Md).env Γ} (p : ((P.star (a.cells (some 0))).sat γ).Nonempty) :
    ¬ Proven (.eqReg L' r s P) :=
  fun d => Proofs.distinguish a h k p (agree d a)

/-! ## Counterexample with one isolated cell -/

open ObservedBlock.Example

/-- On all shifted inputs the left side is totally typed and the right side partially typed,
both at the actual stoup of the weakened equation. -/
theorem endpoints (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    let L : LTyR (model N) Params (.arr .unit) := .arr .unit .top .one
    Proven (wk Addr (.reg .tot L (inlined N k).c (input N) Fx.nbOnly)) ∧
    Proven (wk Addr (.reg .part L (RTm.specTm (input N) (output N k)) (input N) Fx.none)) :=
  Proofs.endpoints N k

/-- The interpretation rejects any comparison of the shifted producer with
an unchanged partially valid term, provided the input admits the fresh entries. -/
theorem rejects (k : ℕ) {K M : LTyR Md (Addr :: Params) (.arr .unit)}
    {u : RTm Md (Addr :: Params) (.arr .unit) .reg} {H : Assn Md (Addr :: Params)}
    (p : ((input N).wk.and .fresh).Entails H) (d : ValidReg .part M u H ε)
    (e : ∀ a, instrument a u = u) :
    ¬ Interpreted (.eqReg K (inlined N k).c.wk u H) :=
  Proofs.rejects k p d (e _)

/-- At fresh entries no choice of exit assertion or grade makes the equation derivable. -/
theorem not_at (k : ℕ) (K : LTyR Md (Addr :: Params) (.arr .unit)) :
    ¬ Proven (.eqReg K (inlined N k).c.wk (RTm.specTm (input N) (output N k)).wk
      ((input N).wk.and .fresh)) :=
  Proofs.not_at k K

/-- Even restricting the shifted equation to fresh entries cannot make it derivable. -/
theorem not_fresh (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    ¬ Proven (ProducerTest.fresh (inlined N k)) :=
  not_at k (.arr .unit .top .one)

/-- The literal weakening of the region equation fails in the unrestricted base calculus. -/
theorem not_shifted (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    ¬ Proven (wk Addr (ProducerTest.equation (inlined N k))) :=
  fun h => not_fresh N k ((ProducerTest.fresh_iff (p := inlined N k)
    (ProtectedNames.original (inline_trial N k))).mp h)

/-- The label call inside this fresh allocation cannot be inlined by any equation proof. -/
theorem not_inline (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    ¬ Proven (.eqReg (.arr .unit .top .one) (inlined N k).c.wk (code N k).c.wk
      (((input N).wk (A := Addr)).and Assn.fresh)) :=
  fun h => not_fresh N k ((inline_iff N k).mpr h)

/-- The private name escapes only in its own cell, on every input. This producer also
belongs to the exact residual class of the weakening reduction. -/
theorem isolated (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    let p := inlined N k
    ProducerTest.Escaping p ∧ (∀ γ, IsolatedCell.Hidden p.Q γ) ∧ IsolatedCell.Remaining p :=
  ⟨live N k, hidden N k, fun _ e h => not_fresh N k
    (ProtectedNames.trial_edited (inline_trial N k) e (.inl h)), .inl (fun γ _ => hidden N k γ)⟩

/-- The original equation is derivable. Its weakening is valid but underivable. -/
theorem counterexample (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    let j := ProducerTest.equation (inlined N k)
    Proven j ∧ (wk Addr j).Valid ∧ ¬ Proven (wk Addr j) :=
  ⟨ProducerTest.before (ProtectedNames.original (inline_trial N k)), inline_valid N k, not_shifted N k⟩

/-- Unrestricted S2 is false for the five contracts and the empty region axiom table. -/
theorem s2_false (N : Type) [DecidableEq N] [Infinite N] :
    ¬ (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) :=
  fun h => not_shifted N 0 (h _ Addr (counterexample N 0).1)

/-- Parameterized replacement proves the very same equation, strictly extending the base rules. -/
theorem strict_extension (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    let j := wk Addr (ProducerTest.equation (inlined N k))
    Parameters.Checked j ∧ ¬ Proven j :=
  ⟨(Parameters.Checked.of_base (counterexample N k).1).weaken Addr, not_shifted N k⟩

/-! ## Each judgment form fails separately -/

/-- The direct implementation has a deterministic total proof with no replacement. -/
theorem direct_type (k : ℕ) :
    On (specs N) (HeapTypicality.effects N) (fun b => b ≠ Rule.replace)
      (.reg .tot (.arr .unit (freshExit (output N k)) .one) (direct N k) (input N) Fx.detNb) :=
  Proofs.direct_type k

/-- Combine total nonblocking implementations by physical scheduler choice. -/
theorem schedule_type (h : Proven (.reg .tot L r P Fx.nbOnly)) (g : Proven (.reg .tot L s P Fx.nbOnly)) :
    Proven (.reg .tot L (schedule r s) P Fx.nbOnly) :=
  Proofs.schedule_type h g

/-- Determinism of a physical scheduler at any exit implies agreement of its
translated branches, provided both branches have total typings on the input. -/
theorem schedule_agree {K M : LTyR Md Γ l} {m : Mode} {φ ψ : Fx}
    (hr : Proven (.reg .tot L r P φ)) (hs : Proven (.reg .tot K s P ψ))
    (h : Proven (.reg m M (schedule r s) P ε)) (hd : ε.det) (a : Keys Γ) :
    AgreeReg (instrument a r) (instrument a s) (P.star (a.cells none)) :=
  Proofs.schedule_agree hr hs h hd a

/-- At any grade, equality of the constant address labels fails to weaken.
Calling them on the new address would recover the forbidden body equation. -/
theorem label_counterexample (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) (φ : Fx) :
    let j := labelEquation N k φ
    Proven j ∧ (wk Addr j).Valid ∧ ¬ Proven (wk Addr j) :=
  let d := Proofs.label_comparison (N := N) k φ
  ⟨d, Weakening.valid_wk (heapSubst N) (Proofs.valid d) Addr,
    fun h => not_shifted N k (Abstraction.reflect h)⟩

/-- The scheduler retains a total nonblocking typing after adding an address. -/
theorem region_nb (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    Proven (wk Addr (regionTyping N k .tot .nbOnly)) :=
  Proofs.region_nb k

/-- No deterministic grade works for the shifted region or label, even in partial mode. -/
theorem no_determinism (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) (m : Mode) (ε : Fx) (hd : ε.det) :
    ¬ Proven (wk Addr (regionTyping N k m ε)) ∧ ¬ Proven (wk Addr (labelTyping N k m ε)) :=
  ⟨Proofs.no_region_det k m ε hd, fun h => Proofs.no_region_det k m ε hd (Abstraction.reflect_type h)⟩

/-- Deterministic total typings of both the scheduler and its constant label are
derivable in the old context. Weakening preserves their semantics but loses derivability. -/
theorem typing_counterexamples (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    let j := regionTyping N k .tot .detNb
    let i := labelTyping N k .tot .detNb
    (Proven j ∧ (wk Addr j).Valid ∧ ¬ Proven (wk Addr j)) ∧
    (Proven i ∧ (wk Addr i).Valid ∧ ¬ Proven (wk Addr i)) :=
  let e := no_determinism N k .tot .detNb trivial
  ⟨⟨Proofs.region_total k, Weakening.valid_wk (heapSubst N) (Proofs.valid (Proofs.region_total k)) Addr, e.1⟩,
    ⟨Proofs.label_total k, Weakening.valid_wk (heapSubst N) (Proofs.valid (Proofs.label_total k)) Addr, e.2⟩⟩

end SSA.BasePreservation.InlineModel
