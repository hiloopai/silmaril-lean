module

public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Std.Assn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Tokens

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : Ref.ThrModel I} {Γ : Ctx S}

open Ref

/-- A cell of a lock that is a variable, weakened. -/
theorem cellA_wkRev {A : S.Ty} (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (x : Var Γ (.base T.lck)) (R : FmlIn T Γ) :
    (cellARev q hq hq' s (.var x) R).wk (A := A) = cellARev q hq hq' s (.var (.s x)) R.wk :=
  proof_cellA_wkRev q hq hq' s x R

/-- `lock_(q + q')(v, R) = lock_q(v, R) ∗ lock_q'(v, R)` -/
theorem cellA_splitRev {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    lockARev r (e ▸ add_pos hq hq') hr v R =
      (lockARev q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockARev q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) :=
  proof_cellA_splitRev hq hq' hr e v R

/-- `lock_1(v, R) = lock_½(v, R) ∗ lock_½(v, R)` -/
theorem lockA_halfRev (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    lockARev 1 one_pos (le_refl 1) v R =
      (lockARev (1 / 2) half_pos' half_le_one v R).star (lockARev (1 / 2) half_pos' half_le_one v R) :=
  cellA_splitRev half_pos' half_pos' (le_refl 1) (by norm_num) v R

end Tokens

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : Ref.ThrModel I} {Sg : Ref.Specs I} {𝓔 : Ref.CEffAlgRev T}
  {Ax : Ref.CAx T}
  {Γ : Ctx S} {l : S.LTy} {L : Ref.LTyR T.parts Γ l}

open Ref

/-- A rule that a set with every rule but `eq-effect`, `det` and `fix-unif` has, where `hR` says
that. -/
local macro "ok " hr:ident : term => `($hr _ (by decide))

variable {R : CRuleRev → Prop}

/-- `join`, as syntax.md 3.11 writes it: in both modes, with the `obs`.  In the partial mode it is
the rule `join` of `CDer` with the `obs` in the frame.  For a set of rules that has every rule but
`eq-effect`, `det` and `fix-unif`. -/
theorem CDerOnRev.joinObs (hR : ∀ c, c.NoDet → R c) (μ : Mode) {Q : FmlIn T Γ}
    {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)} {r : CTm T Γ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L r (((Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsA T Γ m O).star (handle v Q)).star F)
      (𝓔.seq (𝓔.joinT v) ε)) :=
  CDerOnRev.proof_joinObs hR μ hb h

/-- `fork`, as syntax.md 3.11 writes it: in both modes, the child ends with the lockset `∅`.  In
the partial mode it is the rule `fork` of `CDer` at such a child. -/
theorem CDerOnRev.forkObs (hR : ∀ c, c.NoDet → R c) (μ : Mode) {P Q : FmlIn T Γ}
    {F : CAssn T Γ} {φ : Fx} {c : CTm T Γ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hP' : ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOnRev Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((Ref.obsA T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerOnRev Sg 𝓔 Ax R (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  CDerOnRev.proof_forkObs hR μ hP hP' hc hr

/-- A jump to the exit: the precondition has the postcondition of the exit at the value. -/
theorem CDerOnRev.exit (hR : ∀ c, c.NoDet → R c) (μ : Mode) {A : S.Ty}
    {Q : CAssn T (A :: Γ)} {φ : Fx} (v : Tm S .pure Γ A) {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hφ : φ.le (𝓔.fx ε)) (h : ∀ γ, P.sat γ ⊆ Q.sat (γ, I.val v γ)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ (.arr A Q φ) (.app .stoup v) P ε) :=
  CDerOnRev.conseq (ok hR) μ (CDerOnRev.app (ok hR) μ (CDerOnRev.stoup (ok hR) μ) v hφ) fun γ q hq => by
    rw [subst_sat]
    exact h γ hq

/-- `join`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDerRev.joinObs (μ : Mode) {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure Γ (.base T.tid)} {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerRev Sg 𝓔 Ax (.reg μ L r (((Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDerRev Sg 𝓔 Ax (.reg μ L (.join v r) (((Ref.obsA T Γ m O).star (handle v Q)).star F)
      (𝓔.seq (𝓔.joinT v) ε)) :=
  (CDerOnRev.joinObs (fun _ _ => trivial) μ hb h.toOn).toCDer

/-- `fork`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDerRev.forkObs (μ : Mode) {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hP' : ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerRev Sg 𝓔 Ax (.reg μ (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      ((Ref.obsA T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerRev Sg 𝓔 Ax (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerRev Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  (CDerOnRev.forkObs (fun _ _ => trivial) μ hP hP' hc.toOn hr.toOn).toCDer

/-- A jump to the exit, for all the rules. -/
theorem CDerRev.exit (μ : Mode) {A : S.Ty} {Q : CAssn T (A :: Γ)} {φ : Fx} (v : Tm S .pure Γ A)
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (hφ : φ.le (𝓔.fx ε))
    (h : ∀ γ, P.sat γ ⊆ Q.sat (γ, I.val v γ)) :
    CDerRev Sg 𝓔 Ax (.reg μ (.arr A Q φ) (.app .stoup v) P ε) :=
  (CDerOnRev.exit (fun _ _ => trivial) μ v hφ h).toCDer

end Rules

end Std

end SSA
