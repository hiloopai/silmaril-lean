module

public import Silmaril.SSA.Refinement.ThreadAxioms.Defs
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Handles
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Forks
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Locks
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.First
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Past
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Classify
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Bridge

/-!
# All fifteen SC thread and lock law families

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open SC Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref.ThreadAxioms

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 𝔸 W)

include he hw

/-- Exchange the two handles in a consecutive pair of joins. -/
theorem joinJoin {P₀ : CAssn T Γ}
    (v w : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm T Γ ξ l .reg) :
    OnDomain (.join v (.join w r)) (.join w (.join v r)) P₀ :=
  Proofs.joinJoin he hw v w r

/-- Exchange detach with join. -/
theorem detachJoin {P₀ : CAssn T Γ}
    (v w : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm T Γ ξ l .reg) :
    OnDomain (.detach v (.join w r)) (.join w (.detach v r)) P₀ :=
  Proofs.detachJoin he hw v w r

/-- Exchange detach with detach. -/
theorem detachDetach {P₀ : CAssn T Γ}
    (v w : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm T Γ ξ l .reg) :
    OnDomain (.detach v (.detach w r)) (.detach w (.detach v r)) P₀ :=
  Proofs.detachDetach he hw v w r

/-- Move detach under a fresh lock binder. -/
theorem detachNewlock {P₀ : CAssn T Γ}
    (v : Tm S .pure ξ.ctx (.base T.tid)) (R : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) ξ.c l .reg) :
    OnDomain (.detach v (.newlock R r)) (.newlock R (.detach v.wk r)) P₀ :=
  Proofs.detachNewlock he hw v R r

/-- Exchange detach with acquire. -/
theorem detachAcquire {P₀ : CAssn T Γ}
    (v : Tm S .pure ξ.ctx (.base T.tid)) (w : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg) :
    OnDomain (.detach v (.acquire w r)) (.acquire w (.detach v r)) P₀ :=
  Proofs.detachAcquire he hw v w r

/-- Exchange detach with release. -/
theorem detachRelease {P₀ : CAssn T Γ}
    (v : Tm S .pure ξ.ctx (.base T.tid)) (w : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg) :
    OnDomain (.detach v (.release w r)) (.release w (.detach v r)) P₀ :=
  Proofs.detachRelease he hw v w r

/-- Exchange detach with destroy. -/
theorem detachDestroy {P₀ : CAssn T Γ}
    (v : Tm S .pure ξ.ctx (.base T.tid)) (w : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg) :
    OnDomain (.detach v (.destroy w r)) (.destroy w (.detach v r)) P₀ :=
  Proofs.detachDestroy he hw v w r

/-- Move detach into the parent, weakening the handle under the fresh binder. -/
theorem detachFork {P₀ : CAssn T Γ}
    (v : Tm S .pure ξ.ctx (.base T.tid)) (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: Γ) ξ.c l .reg) :
    OnDomain (.detach v (.fork P Q c r)) (.fork P Q c (.detach v.wk r)) P₀ :=
  Proofs.detachFork he hw v P Q c r

/-- Inline a fork immediately joined by its parent. -/
theorem forkJoin {P₀ : CAssn T Γ}
    (P Q : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T Γ ξ l .reg) :
    OnDomain (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀ :=
  Proofs.forkJoin he hw P Q c r

/-- Exchange independent children and swap the variables in the parent. -/
theorem forkFork {P₀ : CAssn T Γ}
    (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: .base T.tid :: Γ) ξ.c.c l .reg) :
    OnDomain (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r))
        (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren MRen.swap9BA))) P₀ :=
  Proofs.forkFork he hw P₁ Q₁ P₂ Q₂ c₁ c₂ r

/-- Eliminate creation and immediate destruction of a fresh lock. -/
theorem newlockDestroy {P₀ : CAssn T Γ}
    (R : FmlIn T Γ) (r : CTm T Γ ξ l .reg) :
    OnDomain (.newlock R (.destroy (.var .z) r.wk)) r P₀ :=
  Proofs.newlockDestroy he hw R r

/-- Eliminate a round trip at the original whole-lock precondition. -/
theorem acquireRelease {F : CAssn T Γ}
    {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg) :
    OnDomain (.acquire v (.release v r)) r
        (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) :=
  Proofs.acquireRelease he hw R v r

/-- Exchange acquires under the share guard, including equal keys. -/
theorem acquireAcquire {P₀ : CAssn T Γ}
    (v w : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (guard : SwapGuard (ξ := ξ) v w P₀) :
    OnDomain (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P₀ :=
  Proofs.acquireAcquire he hw v w r guard

omit he hw

section Local

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (act : ∀ a, I.mach.LocalAct a)
  {Es : EffSem I} {𝓔 : CEffAlg T}

include he hi hw act

/-- Run the local, totally typed child before the parent body. -/
theorem forkFirst {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es) :
    OnDomain (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  Proofs.forkFirst he hi hw act P Q d r hc hΦ hent hct

/-- Move a local, totally typed parent prefix before the fork. -/
theorem forkPast {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : (CJudg.reg .tot Ld d F εd).Valid Es) :
    OnDomain (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  Proofs.forkPast he hi hw act P Q c r hd hdt

/-- For each original law, prove the comparison or isolate one of
two cases. The terms exchange acquisitions without the guard, or
the law already belongs to the fragment with thread rules disabled.
The alternatives need not be disjoint. -/
theorem classify {Ax : CAx T} {L : LTyR T.parts Γ l} {x y : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CLaw 𝓔 Ax (fun j => j.Valid Es) true L x y P) :
    OnDomain x y P ∨ Unguarded x y P ∨ CLaw 𝓔 Ax (fun j => j.Valid Es) false L x y P :=
  Proofs.classify he hi hw act h

end Local

variable {P : CAssn T Γ} {x y : CTm T Γ ξ l .reg} {L : LTyR T.parts Γ l}

/-- A full lock in the precondition suffices even with an arbitrary frame. -/
theorem guard_of_full (v w : Tm S .pure ξ.ctx (.base T.lck)) (R : FmlIn T Γ)
    (h : P.Entails ((lockA 1 one_pos (le_refl 1) v.lg R).star .top)) :
    SwapGuard (ξ := ξ) v w P :=
  Proofs.guard_of_full v w R h

/-- Under the original validity premises recover the original pool
equation and joint-deadlock inclusion in both directions. -/
theorem typed (h : OnDomain x y P) (hx : CValidReg L x P) (hy : CValidReg L y P) :
    SC.PoolEqAt x y P ∧
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.ShowsStuckS I.Mt T.sem (fun _ => ∅) D (x.den γ) (y.den γ) q.1 ∧
      Pool.ShowsStuckS I.Mt T.sem (fun _ => ∅) D (y.den γ) (x.den γ) q.1 :=
  Proofs.typed h hx hy

end Ref.ThreadAxioms

end SSA.Interpreted
