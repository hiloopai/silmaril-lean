module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/AssnLaws.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

open _root_.SSA.Std (half_pos' half_le_one)

section Tokens

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W} {T : Ref.ThrModel I 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

open Ref

/-- The handle of a variable, weakened. -/
theorem handle_wk {A : S.Ty} (x : Var Γ (.base T.tid)) (Q : FmlIn T Γ) :
    (handle (.var x) Q).wk (A := A) = handle (.var (.s x)) Q.wk :=
  proof_handle_wk x Q

/-- A cell of a lock that is a variable, weakened. -/
theorem cellA_wk {A : S.Ty} (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (x : Var Γ (.base T.lck)) (R : FmlIn T Γ) :
    (cellA q hq hq' s (.var x) R).wk (A := A) = cellA q hq hq' s (.var (.s x)) R.wk :=
  proof_cellA_wk q hq hq' s x R

theorem liftA_emp : liftA T (Assn.emp : Assn I Γ) = Assn.emp :=
  proof_liftA_emp

/-- Two cells of one lock whose cells compose are the cell that they make. -/
theorem join_cell {ℓ : 𝔸} {c₁ c₂ c : LCell T.Fml} (h : Cell.cjoin c₁ c₂ c) :
    Join (cell W ℓ c₁) (cell W ℓ c₂) (cell W ℓ c) :=
  proof_join_cell h

/-- `lock_(q + q')(v, R) = lock_q(v, R) ∗ lock_q'(v, R)` -/
theorem cellA_split {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    lockA r (e ▸ add_pos hq hq') hr v R =
      (lockA q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockA q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) :=
  proof_cellA_split hq hq' hr e v R

/-- `lock_1(v, R) = lock_½(v, R) ∗ lock_½(v, R)` -/
theorem lockA_half (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    lockA 1 one_pos (le_refl 1) v R =
      (lockA (1 / 2) half_pos' half_le_one v R).star (lockA (1 / 2) half_pos' half_le_one v R) :=
  cellA_split half_pos' half_pos' (le_refl 1) (by norm_num) v R

end Tokens

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W} {T : Ref.ThrModel I 𝒩} {Sg : Ref.Specs I} {𝓔 : Ref.CEffAlg T}
  {Ax : Ref.CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : Ref.LTyR T.parts Γ l}

open Ref

variable {R : Bool → CRuleD16 → Prop}

/-- `join`, as syntax.md 3.11 writes it: in both modes, with the `obs`.  In the partial mode it is
the rule `join` of `CDer` with the `obs` in the frame.  For a set of rules that has every rule but
`eq-effect`, `det` and `fix-unif`. -/
theorem CDerOn.joinObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {Q : FmlIn T Γ}
    {F : CAssn T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r (((Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsA T Γ m O).star (handle v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) :=
  CDerOn.proof_joinObs hR μ hb h

/-- `fork`, as syntax.md 3.11 writes it: in both modes, the child ends with the lockset `∅`, and it
is typed with a pure `Φ` that the precondition `P ∗ F` entails.  In the partial mode it is the rule
`fork` of `CDer` at such a child. -/
theorem CDerOn.forkObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {P Q : FmlIn T Γ}
    {F Φ : CAssn T Γ} {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  CDerOn.proof_forkObs hR μ hΦ hent hP hP' hc hr

/-- `join`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDer.joinObs (μ : Mode) {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDer Sg 𝓔 Ax (.reg μ L r (((Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDer Sg 𝓔 Ax (.reg μ L (.join v r) (((Ref.obsA T Γ m O).star (handle v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) :=
  (CDerOn.joinObs (fun _ _ => trivial) μ hb h.toOn).toCDer

/-- `fork`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDer.forkObs (μ : Mode) {P Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDer Sg 𝓔 Ax (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDer Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  (CDerOn.forkObs (fun _ _ => trivial) μ hΦ hent hP hP' hc.toOn hr.toOn).toCDer

end Rules

end Ref

end SSA.Designated
