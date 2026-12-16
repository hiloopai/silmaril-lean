module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Assn.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.Assn.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Tokens

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Γ : Ctx S}

open Ref

/-- The handle of a variable, weakened. -/
theorem handle_wkD16 {A : S.Ty} (x : Var Γ (.base T.tid)) (Q : FmlInD16 T Γ) :
    (handleD16 (.var x) Q).wk (A := A) = handleD16 (.var (.s x)) Q.wk :=
  proof_handle_wkD16 x Q

/-- A cell of a lock that is a variable, weakened. -/
theorem cellA_wkD16 {A : S.Ty} (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (x : Var Γ (.base T.lck)) (R : FmlInD16 T Γ) :
    (cellAD16 q hq hq' s (.var x) R).wk (A := A) = cellAD16 q hq hq' s (.var (.s x)) R.wk :=
  proof_cellA_wkD16 q hq hq' s x R

theorem liftA_empD16 : liftAD16 T (AssnD16.emp : AssnD16 I Γ) = AssnD16.emp :=
  proof_liftA_empD16

/-- Two cells of one lock whose cells compose are the cell that they make. -/
theorem join_cellD16 {ℓ : 𝔸} {c₁ c₂ c : LCell T.Fml} (h : Cell.cjoin c₁ c₂ c) :
    Join (cell W ℓ c₁) (cell W ℓ c₂) (cell W ℓ c) :=
  proof_join_cellD16 h

/-- `lock_(q + q')(v, R) = lock_q(v, R) ∗ lock_q'(v, R)` -/
theorem cellA_splitD16 {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlInD16 T Γ) :
    lockAD16 r (e ▸ add_pos hq hq') hr v R =
      (lockAD16 q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockAD16 q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) :=
  proof_cellA_splitD16 hq hq' hr e v R

/-- `lock_1(v, R) = lock_½(v, R) ∗ lock_½(v, R)` -/
theorem lockA_halfD16 (v : Tm S .pure Γ (.base T.lck)) (R : FmlInD16 T Γ) :
    lockAD16 1 one_pos (le_refl 1) v R =
      (lockAD16 (1 / 2) half_pos' half_le_one v R).star (lockAD16 (1 / 2) half_pos' half_le_one v R) :=
  cellA_splitD16 half_pos' half_pos' (le_refl 1) (by norm_num) v R

end Tokens

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Sg : Ref.SpecsD16 I} {𝓔 : Ref.CEffAlgD16 T}
  {Ax : Ref.CAxD16 T}
  {Γ : Ctx S} {l : S.LTy} {L : Ref.LTyRD16 T.parts Γ l}

open Ref

variable {R : Bool → CRuleD16 → Prop}

/-- `join`, as syntax.md 3.11 writes it: in both modes, with the `obs`.  In the partial mode it is
the rule `join` of `CDer` with the `obs` in the frame.  For a set of rules that has every rule but
`eq-effect`, `det` and `fix-unif`. -/
theorem CDerOnD16.joinObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.tid)} {r : CTmD16 T Γ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r (((Ref.obsAD16 T Γ m O).star Q.assn).star F) ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsAD16 T Γ m O).star (handleD16 v Q)).star F)
      (𝓔.seq (𝓔.joinT v) ε)) :=
  CDerOnD16.proof_joinObs hR μ hb h

/-- `fork`, as syntax.md 3.11 writes it: in both modes, the child ends with the lockset `∅`, and it
is typed with a pure `Φ` that the precondition `P ∗ F` entails.  In the partial mode it is the rule
`fork` of `CDer` at such a child. -/
theorem CDerOnD16.forkObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {P Q : FmlInD16 T Γ}
    {F Φ : CAssnD16 T Γ} {φ : Fx} {c : CTmD16 T Γ (.arr .unit) .reg}
    {r : CTmD16 T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOnD16 Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((Ref.obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  CDerOnD16.proof_forkObs hR μ hΦ hent hP hP' hc hr

/-- `join`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDerD16.joinObs (μ : Mode) {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ}
    {v : Tm S .pure Γ (.base T.tid)} {r : CTmD16 T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerD16 Sg 𝓔 Ax (.reg μ L r (((Ref.obsAD16 T Γ m O).star Q.assn).star F) ε)) :
    CDerD16 Sg 𝓔 Ax (.reg μ L (.join v r) (((Ref.obsAD16 T Γ m O).star (handleD16 v Q)).star F)
      (𝓔.seq (𝓔.joinT v) ε)) :=
  (CDerOnD16.joinObs (fun _ _ => trivial) μ hb h.toOn).toCDer

/-- `fork`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDerD16.forkObs (μ : Mode) {P Q : FmlInD16 T Γ} {F Φ : CAssnD16 T Γ} {φ : Fx}
    {c : CTmD16 T Γ (.arr .unit) .reg} {r : CTmD16 T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerD16 Sg 𝓔 Ax (.reg μ (.arr .unit ((Ref.obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Ref.obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerD16 Sg 𝓔 Ax (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerD16 Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  (CDerOnD16.forkObs (fun _ _ => trivial) μ hΦ hent hP hP' hc.toOn hr.toOn).toCDer

end Rules

end Std

end SSA
