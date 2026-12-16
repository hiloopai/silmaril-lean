module

public import Silmaril.SSA.AssertionPowerset.Equations.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Equations.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Spec

open _root_.SSA SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L E M N : S.LTy} {P : S.CTy} {p q : C.Point L} {γ : C.Env Γ}
    {U : Set H} {Q : Post H (C.Exit L)} {ext fr : Bool}

theorem eqder_typed (d : C.EqDer G ext fr p q U Q) : p.der U Q ∧ q.der U Q :=
  Proofs.eqder_typed d

theorem back_run (h : Lbl S Γ N M) :
    C.run (back (K := E) h) γ = liftSim (C.run h γ) :=
  Proofs.back_run h

theorem fix_sim {s : Lbl S Γ L E} {t : Lbl S Γ (.prod E M) M}
    {d : Lbl S Γ (.prod E N) N} {h : Lbl S Γ N M}
    {K : Post H (C.Exit E)} {I : Post H (C.Exit M)} {J : Post H (C.Exit N)}
    (ts : ∀ y, Triple (K y) (C.run s γ y) Q)
    (tc : Invariant I (C.run t γ) K) (td : Invariant J (C.run d γ) K)
    (tm : ∀ a, Triple (I a) (C.run h γ a) J)
    (sq : ∀ a, Agree (I a) (C.run (t.ssubst (back h)) γ a) (C.run (h.ssubst d) γ a))
    (x : C.Exit M) :
    Equal (I x) (C.run (.fix s t) γ x) (C.run (h.ssubst (.fix s d)) γ x) Q :=
  Proofs.fix_sim ts tc td tm sq x

theorem eqder_sound (cv : C.Valid) (gv : C.Models G) (e : C.EqDer G ext fr p q U Q) :
    Equal U p.eval.1 q.eval.1 Q :=
  Proofs.eqder_sound cv gv e

theorem lift_steps {p' q' : C.Point L} (a : Step p p') (b : Step q q')
    (e : C.EqDer G ext fr p' q' U Q) : C.EqDer G ext fr p q U Q :=
  Proofs.lift_steps a b e

variable {t s : LTm S Γ L P} {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}

theorem proves_typed (d : C.Proves G ext t s W R) : C.Typed t W R ∧ C.Typed s W R :=
  Proofs.proves_typed d

theorem proves_sound (cv : C.Valid) (gv : C.Models G) (e : C.Proves G ext t s W R) :
    C.Equivalent t s W R :=
  Proofs.proves_sound cv gv e

/-- (C4) Completeness on two derivably typed endpoints. -/
theorem proves_test_iff (cv : C.Valid) (gv : C.Models G) :
    C.Proves G true t s W R ↔ C.Typed t W R ∧ C.Typed s W R ∧ C.Equivalent t s W R :=
  Proofs.proves_test_iff cv gv

/-- (C4) For all valid equations at a fixed refinement, typing completeness is also necessary. -/
theorem complete_iff_typing (cv : C.Valid) (gv : C.Models G) :
    (∀ t s : LTm S Γ L P, C.Equivalent t s W R → C.Proves G true t s W R) ↔
      (∀ t : LTm S Γ L P, C.Correct t W R → C.Typed t W R) :=
  Proofs.complete_iff_typing cv gv

theorem proves_ren (ρ : Ren Γ Δ) (e : C.Proves G ext t s W R) :
    C.Proves G ext (t.ren ρ) (s.ren ρ) (W ∘ C.interp.ren ρ) (R ∘ C.interp.ren ρ) :=
  Proofs.proves_ren ρ e

theorem proves_subst (σ : Subst Γ Δ) (e : C.Proves G ext t s W R) :
    C.Proves G ext (t.subst σ) (s.subst σ) (W ∘ C.interp.subst σ) (R ∘ C.interp.subst σ) :=
  Proofs.proves_subst σ e

theorem proves_ssubst {a b : LTm S Γ M P} {u v : Lbl S Γ L M} {K : C.Refine Γ (.lab M)}
    (e : C.Proves G ext a b W K) (d : C.Proves G ext u v K R) :
    C.Proves G ext (a.ssubst u) (b.ssubst v) W R :=
  Proofs.proves_ssubst e d

end Silmaril.SSA.AssertionPowerset.Spec
