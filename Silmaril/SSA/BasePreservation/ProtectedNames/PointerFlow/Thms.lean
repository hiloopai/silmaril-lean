module

public import Silmaril.SSA.BasePreservation.ProtectedNames.PointerFlow.Defs
public import Silmaril.SSA.BaseRuleRepair.StandardRecords.Thms
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.PointerFlow.Records

/-! # Recover freshness by tracking how ghost witnesses are used

Independent proofs for **Neel Krishnaswami**'s *ssa-v2* base calculus.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.BasePreservation.PointerFlow
open Nom Ref SSA.Std BaseStructure Standard Escape Visibility IsolatedCell

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {P : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)} {R : Assn (model N) Δ}
  {c : RTm (model N) Γ (.arr A) .reg} {m : Mode} {ε : Fx} (σ : Subst Γ Δ)

/-- Any assertion exact at its parameters (including the witness) passes. -/
theorem Agrees.of_exact (h : HeapTypicality.Exact P) : Agrees P :=
  fun γ _ _ _ _ a b hw => h γ a b ▸ hw

/-- Keys may vary arbitrarily. New isolated cells may even point to themselves. -/
theorem Agrees.of_links (h : ∀ γ w, w ∈ P.sat γ → ∀ k v, w.val k = some (.name v) → k = v ∨ v ∈ supp γ) :
    Agrees P :=
  fun γ _ _ _ e _ hv _ => Proofs.incoming e (h γ _ hv)

/-- Use all components of the acquired witness if they are already in scope. -/
theorem Checked.inhale {l : sig.LTy} {H : Assn (model N) (A :: Γ)} {r : RTm (model N) (A :: Γ) l .reg}
    (ok : Acquires H (Subst.id _)) (h : Checked r) : Checked (.inhale A H r) := by
  simpa only [RuleCorrespondence.subst_identity] using Checked.acquire (Subst.id _) ok h

/-- If the reply and incoming pointers do not expose the extra names, every visible old
output also satisfies the stronger fresh exit. No code premise. -/
theorem output (δ : (model N).env Δ) {a : (model N).ty A} {w : Heap N}
    (q : NoChoice Q) (vis : ¬ Hidden Q ((model N).substEnv σ δ))
    (h : w ∈ ((freshExit Q).substS σ.lift).sat (δ, a))
    (arg : Disjoint (supp (𝔸 := N) a) (AddressTest.extra σ δ))
    (heap : NoIncoming (AddressTest.extra σ δ) w) :
    w ∈ (freshExit (Q.substS σ.lift.lift)).sat (δ, a) :=
  Proofs.output σ δ q vis h arg heap

/-- Keep the mode (also partial) and every effect. The input need only exclude incoming
pointers to protected names. Frames, hidden variants and both effect transfers are allowed. -/
theorem typed (hc : Checked c) (q : NoChoice Q)
    (ok : ∀ δ, (R.sat δ).Nonempty → ¬ Hidden Q ((model N).substEnv σ δ))
    (input : ∀ δ w, w ∈ R.sat δ → NoIncoming (AddressTest.extra σ δ) w)
    (d : Proven (.reg m (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) R ε)) :
    Proven (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) R ε) :=
  Proofs.typed σ hc q ok input d

variable {p : Parameters.Code N Γ} {t : RTm (model N) Γ (.arr p.A) .reg}

/-- Check just the right side of an ordinary comparison after substitution.
The equation supplies its own partial endpoint typing. -/
theorem equation (ht : Checked t) (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ)
    (d : Proven (subst (heapSubst N) p.typing σ))
    (e : Proven (.eqReg (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) (t.subst σ) (p.P.substS σ))) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ ht ok d e

/-- One comparison at the ordinary exit on fresh inputs suffices. No totality or
nonblocking requirement on the alternate program. -/
theorem compare (ht : Checked t) (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ)
    (d : Proven (ProtectedNames.trial p))
    (e : Proven (.eqReg (LTyR.arr p.A (freshExit p.Q) .one).wk p.c.wk t.wk (p.P.wk.and (Assn.fresh (A := Addr))))) :
    Proven (ProducerTest.fresh p) :=
  Proofs.compare ht ok d e

/-- Solve the one-address test directly from the trial of a checked producer. -/
theorem fresh (hc : Checked p.c) (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ)
    (d : Proven (ProtectedNames.trial p)) : Proven (ProducerTest.fresh p) :=
  compare hc ok d (.reflReg (.forgetReg d))

/-- Apply an earlier typed edit and stage observations before allocation. -/
theorem staged (edit : ChangeExits.Edit p.c t) (h : Checked (ObservationRelay.relay false t))
    (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ) (d : Proven (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  Proofs.staged edit h ok d

/-! ## Weakening and the two record equations -/

variable {j : Site.J N} {l k : sig.LTy} {L : LTyR (model N) Γ l} {X Y : LTyR (model N) Γ k}
  {u v : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (A :: Γ) k}

/-- Allow every inference. At each replacement check the code and enabled outputs. -/
theorem WithSites.substitute (d : WithSites j) (τ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j τ) :=
  ProtectedNames.WithSites.substitute Proofs.passes d τ

theorem WithSites.weaken (d : WithSites j) (C : sig.Ty) : Proven (wk C j) :=
  wk_subst j C ▸ WithSites.substitute d (Subst.ofRen (Ren.wk (A := C)))

theorem WithSites.der (d : WithSites j) : Proven j := by
  have h := WithSites.substitute d (Subst.id (ctx j))
  cases j <;> simp only [subst, ctx, LTyR.substS_id, Assn.substS_id, RuleCorrespondence.subst_identity] at h <;> exact h

/-- No restriction on the overlap of record domains. -/
theorem meet (a : WithSites (.eqLab L u v X)) (b : WithSites (.eqLab L u v Y)) :
    Proven (.eqLab L u v (X.meet Y)) :=
  BaseRuleRepair.meet_at_arguments a.der b.der (fun C _ => a.weaken C) (fun C _ => b.weaken C)

/-- Hide an arbitrary witness, including one with names. -/
theorem ex (d : WithSites (.eqLab L.wk u.wk v.wk B)) :
    Proven (.eqLab L u v B.ex) :=
  BaseRuleRepair.ex_at_arguments d.der (fun C _ => d.weaken C)

end SSA.BasePreservation.PointerFlow
