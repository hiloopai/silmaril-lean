module

public import Silmaril.SSA.BasePreservation.StagedObservation.Defs
import Silmaril.Proofs.SSA.BasePreservation.StagedObservation.Barrier

/-! # Staging observations at the original base contracts

New S2 proofs for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.BasePreservation.StagedObservation
open Ref SSA.Std BaseStructure Standard Escape Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {i : sig.CTy}
  {r : RTm (model N) Γ l .reg} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {p : Code N Γ} {m : Mode} {ε : Fx} {b : Bool} {R : Rule → Prop}

/-- Stage just the head. The witness and premise are those of the original observation rule. -/
theorem at_witness {A : sig.Ty} {Q : Assn (model N) (A :: Γ)} {t : RTm (model N) (A :: Γ) l .reg}
    (e : Tm sig .pure Γ A) (hf : ∀ γ, (Q.fam γ).Functional)
    (d : Proven (.reg m L.wk t (((Q.subst e).star P).wk.and (Assn.eqTop e)) ε)) :
    Proven (.reg m L (bind Q t) ((Q.subst e).star P) (Fx.one.both ε)) ∧
      Proven (.eqReg L (.observe A Q t) (bind Q t) ((Q.subst e).star P)) :=
  Proofs.atWitness e hf d

/-- The witness proof uses only standard effects, for arbitrary contracts and equations. -/
theorem at_witness_of {S : Specs (model N)} {A : sig.Ty} {Q : Assn (model N) (A :: Γ)} {t : RTm (model N) (A :: Γ) l .reg}
    (e : Tm sig .pure Γ A) (hf : ∀ γ, (Q.fam γ).Functional)
    (d : Der S (HeapTypicality.effects N) (.reg m L.wk t (((Q.subst e).star P).wk.and (Assn.eqTop e)) ε)) :
    Der S (HeapTypicality.effects N) (.reg m L (bind Q t) ((Q.subst e).star P) (Fx.one.both ε)) ∧
      Der S (HeapTypicality.effects N) (.eqReg L (.observe A Q t) (bind Q t) ((Q.subst e).star P)) :=
  Proofs.atWitness e hf d

/-- No free or bound witness is captured by the new label. -/
theorem stage_subst (b : Bool) (t : RTm (model N) Γ l i) (σ : Subst Γ Δ) :
    stage b (t.subst σ) = (stage b t).subst σ :=
  Proofs.reindex b t σ

/-- Stop at allocation. Keep the mode, refinement and full grade with no rule restriction. -/
theorem before_alloc (d : Proven (.reg m L r P ε)) :
    Proven (.reg m L (stage false r) P ε) ∧ Proven (.eqReg L r (stage false r) P) :=
  Proofs.applyStage (fun _ => rfl) (toOn d)

/-- Cross allocation if the proof uses only the ordinary action rule there. -/
theorem through_alloc (hn : ¬ R .opFresh) (d : On (specs N) (HeapTypicality.effects N) R (.reg m L r P ε)) :
    Proven (.reg m L (stage true r) P ε) ∧ Proven (.eqReg L r (stage true r) P) :=
  Proofs.applyStage (fun h => (hn h).elim) d

/-- Prove the unmodified equation at a substitution from one total typing at
the ordinary exit. The input grade can be arbitrary. -/
theorem equation (σ : Subst Γ Δ) (ok : R .opFresh → b = false) (hq : AllocationKeys.Allocated p.P p.Q)
    (h : AllocationKeys.Check false (stage b p.c))
    (d : On (specs N) (HeapTypicality.effects N) R
      (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) (p.P.substS σ) ε)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ ok hq h d

/-- Derive the one-address comparison without identifying the private key on return. -/
theorem comparison (ok : R .opFresh → b = false) (hq : AllocationKeys.Allocated p.P p.Q)
    (h : AllocationKeys.Check false (stage b p.c))
    (d : On (specs N) (HeapTypicality.effects N) R (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  Proofs.comparison ok hq h d

/-- Unrestricted trial on the isolated branch. Only the code after staging is tested. -/
theorem isolated (hq : ∀ γ, (p.P.sat γ).Nonempty → IsolatedCell.Hidden p.Q γ)
    (h : AllocationKeys.Check false (stage false p.c)) (d : Proven (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  comparison (fun _ => rfl) (AllocationKeys.allocated hq) h (toOn d)

namespace Retain
variable (N) (k : ℕ)

/-- The ordinary trial of the two-allocation program needs no `opFresh` rule. -/
theorem trial : On (specs N) (HeapTypicality.effects N) (fun a => a ≠ .opFresh) (ProtectedNames.trial (code N k)) :=
  Proofs.Retain.trial N k

/-- Keep the original observation immediately before free in the conclusion. -/
theorem comparison : Proven (ProducerTest.fresh (code N k)) :=
  Proofs.Retain.comparison N k

/-- The comparison also holds in every caller context, without restricting the input to fresh parameters. -/
theorem specialized (σ : Subst [] Γ) :
    Proven (subst (heapSubst N) (ProducerTest.equation (code N k)) σ) :=
  Proofs.Retain.specialized N k σ

/-- Use the original program in any separately typed caller, with its frame and final exits. -/
theorem call (u : Parameters.Call (code N k) Γ) {d e : Fx}
    (a : Proven (u.site d e).left) (c : Proven (u.site d e).right) : Proven (u.site d e).equation :=
  ProducerTest.call u (specialized N k u.args) a c

/-- Every derivable exit must allow the retained singleton at *any* chosen key,
including names of parameters. The effect algebra is arbitrary. -/
theorem forced {H : EffAlg (model N)} {ν : H.E Γ} {K : LTyR (model N) Γ (.arr .unit)}
    {γ : (model N).env Γ} (d : Der (specs N) H (.reg m K (program N k Γ) P ν))
    (hp : SepAlg.emp ∈ P.sat γ) (z : N) : Heap.single z (.num k) ∈ K.at γ () :=
  Proofs.Retain.forced d hp z

/-- The necessity result is tight, even for total deterministic nonblocking typing. -/
theorem typed_iff (X : Assn (model N) (.unit :: Γ)) :
    Proven (.reg .tot (.arr .unit X .one) (program N k Γ) .emp Fx.detNb) ↔
      ∀ γ z, Heap.single z (.num k) ∈ X.sat (γ, ()) :=
  Proofs.Retain.typed_iff X

/-- Direct replacement in the larger context fails even if we drop totality
and permit every effect. The comparison above has a different derivation. -/
theorem no_target (H : EffAlg (model N)) (m : Mode) (ν : H.E [Addr]) :
    let σ := Subst.ofRen (Ren.wk (A := Addr) (Γ := []))
    ¬ Der (specs N) H (.reg m (.arr .unit (freshExit ((code N k).Q.substS σ.lift.lift)) .one)
      (program N k []).wk (Assn.emp.and .fresh) ν) :=
  Proofs.Retain.no_target N k H m ν

/-- Both earlier code tests fail even after any disjoint edit. -/
theorem resists {u : RTm (model N) [] (.arr .unit) .reg} (g : ChangeExits.Edit (program N k []) u) :
    ¬ ProtectedNames.Check true u ∧ ¬ AllocationKeys.Check false u :=
  Proofs.Retain.resists g

/-- This live producer belongs to the isolated branch of the S2 residual. -/
theorem remaining : ProducerTest.Escaping (code N k) ∧ IsolatedCell.Remaining (code N k) :=
  ⟨IsolatedCell.allocation_live N k, fun _ f => (resists N k f).1,
    .inl (fun γ _ => AllocationKeys.Overwrite.hidden N k γ)⟩

end Retain

end SSA.BasePreservation.StagedObservation
