module

public import Silmaril.SSA.Krishnaswami.Std.Assn.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Std.Assn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Laws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {Γ : Ctx S}

open Ref

theorem star_assoc (P Q R : Assn I Γ) : (P.star Q).star R = P.star (Q.star R) :=
  proof_star_assoc P Q R

theorem star_emp (P : Assn I Γ) : P.star Assn.emp = P :=
  proof_star_emp P

theorem emp_star (P : Assn I Γ) : Assn.emp.star P = P := by rw [star_comm, star_emp]

theorem star_left_comm (P Q R : Assn I Γ) : P.star (Q.star R) = Q.star (P.star R) := by
  rw [← star_assoc, star_comm P Q, star_assoc]

theorem star_right_comm (P Q R : Assn I Γ) : (P.star Q).star R = (P.star R).star Q := by
  rw [star_assoc, star_comm Q R, ← star_assoc]

theorem star_rotate (P Q R : Assn I Γ) : P.star (Q.star R) = (R.star Q).star P := by
  rw [star_comm P, star_comm Q]

/-- The shape of the premise of `acquire`, with the formula of the lock in front. -/
theorem star_acq (O A H F : Assn I Γ) :
    ((O.star A).star H).star F = A.star ((O.star H).star F) := by
  rw [star_right_comm O A H, star_right_comm (O.star H) A F]
  exact star_comm _ _

instance : _root_.Std.Associative (Assn.star (I := I) (Γ := Γ)) := ⟨star_assoc⟩

/-- An entailment from an entailment of one part: `P = A ∗ F`, `A ⊨ A'` and `A' ∗ F = P'`. -/
theorem entails_frame {P P' : Assn I Γ} (A F : Assn I Γ) {A' : Assn I Γ} (h : A.Entails A')
    (e : P = A.star F) (e' : A'.star F = P') : P.Entails P' :=
  e ▸ e' ▸ star_mono h (entails_refl F)

theorem and_entails_left (P Q : Assn I Γ) : (P.and Q).Entails P := fun _ _ h => h.1

theorem and_entails_right (P Q : Assn I Γ) : (P.and Q).Entails Q := fun _ _ h => h.2

/-- `∃` comes out of `∗`. -/
theorem ex_star {A : S.Ty} (P : Assn I (A :: Γ)) (F : Assn I Γ) :
    P.ex.star F = (P.star F.wk).ex :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨p, q, ⟨a, hp⟩, hq, hj⟩ => ⟨a, p, q, hp, hq, hj⟩,
      fun ⟨a, p, q, hp, hq, hj⟩ => ⟨p, q, ⟨a, hp⟩, hq, hj⟩⟩

theorem star_ex {A : S.Ty} (F : Assn I Γ) (P : Assn I (A :: Γ)) :
    F.star P.ex = (F.wk.star P).ex := by
  rw [star_comm, ex_star, star_comm]

theorem wk_star {A : S.Ty} (P Q : Assn I Γ) : (P.star Q).wk (A := A) = P.wk.star Q.wk := rfl

theorem wk_emp {A : S.Ty} : (Assn.emp : Assn I Γ).wk (A := A) = Assn.emp := rfl

end Laws

section Tokens

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : Ref.ThrModel I} {Γ : Ctx S}

open Ref

theorem liftA_wk {A : S.Ty} (P : Assn I Γ) : (liftA T P).wk (A := A) = liftA T P.wk := rfl

theorem obsA_wk {A : S.Ty} (m : WithTop ℕ) (O : Finset ℕ) :
    (Ref.obsA T Γ m O).wk (A := A) = Ref.obsA T (A :: Γ) m O := rfl

theorem assn_wk {A : S.Ty} (Q : FmlIn T Γ) : (Q.wk (A := A)).assn = Q.assn.wk := rfl

/-- The handle of a variable, weakened. -/
theorem handle_wk {A : S.Ty} (x : Var Γ (.base T.tid)) (Q : FmlIn T Γ) :
    (handle (.var x) Q).wk (A := A) = handle (.var (.s x)) Q.wk :=
  proof_handle_wk x Q

/-- A cell of a lock that is a variable, weakened. -/
theorem cellA_wk {A : S.Ty} (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (x : Var Γ (.base T.lck)) (R : FmlIn T Γ) :
    (cellA q hq hq' s (.var x) R).wk (A := A) = cellA q hq hq' s (.var (.s x)) R.wk :=
  proof_cellA_wk q hq hq' s x R

/-- The lift of `emp` is `emp`. -/
theorem obsA_erase_insert (m : WithTop ℕ) (n : ℕ) :
    Ref.obsA T Γ m ((insert n (∅ : Finset ℕ)).erase n) = Ref.obsA T Γ m ∅ := by
  rw [Finset.erase_insert (Finset.notMem_empty n)]

theorem liftA_emp : liftA T (Assn.emp : Assn I Γ) = Assn.emp :=
  proof_liftA_emp

theorem liftA_mono {P Q : Assn I Γ} (h : P.Entails Q) : (liftA T P).Entails (liftA T Q) :=
  fun γ _ ⟨h1, h2, h3⟩ => ⟨h γ h1, h2, h3⟩

theorem liftA_star (P Q : Assn I Γ) : liftA T (P.star Q) = (liftA T P).star (liftA T Q) :=
  Assn.ext fun γ => liftS_star (P.sat γ) (Q.sat γ)

/-- The meaning of `P[v/x]`, with the value of `v` in the model. -/
theorem subst_sat {A : S.Ty} (P : CAssn T (A :: Γ)) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (P.subst v).sat γ = P.sat (γ, I.val v γ) := by
  show P.sat (γ, T.parts.val v γ) = _
  rw [T.val_eq]

theorem liftA_ex {A : S.Ty} (P : Assn I (A :: Γ)) : liftA T P.ex = (liftA T P).ex :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨⟨a, h1⟩, h2, h3⟩ => ⟨a, h1, h2, h3⟩, fun ⟨a, h1, h2, h3⟩ => ⟨⟨a, h1⟩, h2, h3⟩⟩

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

theorem half_pos' : (0 : ℚ) < 1 / 2 := by norm_num

theorem half_le_one : (1 / 2 : ℚ) ≤ 1 := by norm_num

/-- `lock_1(v, R) = lock_½(v, R) ∗ lock_½(v, R)` -/
theorem lockA_half (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    lockA 1 one_pos (le_refl 1) v R =
      (lockA (1 / 2) half_pos' half_le_one v R).star (lockA (1 / 2) half_pos' half_le_one v R) :=
  cellA_split half_pos' half_pos' (le_refl 1) (by norm_num) v R

end Tokens

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : Ref.ThrModel I} {Sg : Ref.Specs I} {𝓔 : Ref.CEffAlg T}
  {Ax : Ref.CAx T}
  {Γ : Ctx S} {l : S.LTy} {L : Ref.LTyR T.parts Γ l}

open Ref

/-- A rule that a set with every rule but `eq-effect` has, where `hR` says that. -/
local macro "ok " hr:ident : term => `($hr _ (by decide))

variable {R : CRule → Prop}

/-- `join`, as syntax.md 3.11 writes it: in both modes, with the `obs`.  In the partial mode it is
the rule `join` of `CDer` with the `obs` in the frame.  For a set of rules that has every rule but
`eq-effect`. -/
theorem CDerOn.joinObs (hR : ∀ c, c.NoEqEffect → R c) (μ : Mode) {Q : FmlIn T Γ}
    {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)} {r : CTm T Γ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r (((Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsA T Γ m O).star (handle v Q)).star F)
      (𝓔.seq (𝓔.joinT v) ε)) :=
  CDerOn.proof_joinObs hR μ hb h

/-- `fork`, as syntax.md 3.11 writes it: in both modes, the child ends with the lockset `∅`.  In
the partial mode it is the rule `fork` of `CDer` at such a child. -/
theorem CDerOn.forkObs (hR : ∀ c, c.NoEqEffect → R c) (μ : Mode) {P Q : FmlIn T Γ}
    {F : CAssn T Γ} {φ : Fx} {c : CTm T Γ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hP' : ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((Ref.obsA T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  CDerOn.proof_forkObs hR μ hP hP' hc hr

/-- A jump to the exit: the precondition has the postcondition of the exit at the value. -/
theorem CDerOn.exit (hR : ∀ c, c.NoEqEffect → R c) (μ : Mode) {A : S.Ty}
    {Q : CAssn T (A :: Γ)} {φ : Fx} (v : Tm S .pure Γ A) {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hφ : φ.le (𝓔.fx ε)) (h : ∀ γ, P.sat γ ⊆ Q.sat (γ, I.val v γ)) :
    CDerOn Sg 𝓔 Ax R (.reg μ (.arr A Q φ) (.app .stoup v) P ε) :=
  CDerOn.conseq (ok hR) μ (CDerOn.app (ok hR) μ (CDerOn.stoup (ok hR) μ) v hφ) fun γ q hq => by
    rw [subst_sat]
    exact h γ hq

/-- `join`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDer.joinObs (μ : Mode) {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure Γ (.base T.tid)} {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDer Sg 𝓔 Ax (.reg μ L r (((Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDer Sg 𝓔 Ax (.reg μ L (.join v r) (((Ref.obsA T Γ m O).star (handle v Q)).star F)
      (𝓔.seq (𝓔.joinT v) ε)) :=
  (CDerOn.joinObs (fun _ _ => trivial) μ hb h.toOn).toCDer

/-- `fork`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDer.forkObs (μ : Mode) {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hP' : ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      ((Ref.obsA T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDer Sg 𝓔 Ax (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDer Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  (CDerOn.forkObs (fun _ _ => trivial) μ hP hP' hc.toOn hr.toOn).toCDer

/-- A jump to the exit, for all the rules. -/
theorem CDer.exit (μ : Mode) {A : S.Ty} {Q : CAssn T (A :: Γ)} {φ : Fx} (v : Tm S .pure Γ A)
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (hφ : φ.le (𝓔.fx ε))
    (h : ∀ γ, P.sat γ ⊆ Q.sat (γ, I.val v γ)) :
    CDer Sg 𝓔 Ax (.reg μ (.arr A Q φ) (.app .stoup v) P ε) :=
  (CDerOn.exit (fun _ _ => trivial) μ v hφ h).toCDer

end Rules

end Std

end SSA
