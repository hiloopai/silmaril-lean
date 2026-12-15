module

public import Silmaril.SSA.Krishnaswami.Std.Assn.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Laws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {Γ : Ctx S}

open Ref

theorem proof_star_assoc (P Q R : Assn I Γ) : (P.star Q).star R = P.star (Q.star R) :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨_, r, ⟨p, q, hp, hq, hj⟩, hr, hj'⟩ => by
        obtain ⟨qr, h1, h2⟩ := join_assoc hj hj'
        exact ⟨p, qr, hp, ⟨q, r, hq, hr, h1⟩, h2⟩,
      fun ⟨p, _, hp, ⟨q, r, hq, hr, hj⟩, hj'⟩ => by
        obtain ⟨pq, h1, h2⟩ := SepAlg.join_assoc' hj' hj
        exact ⟨pq, r, ⟨p, q, hp, hq, h1⟩, hr, h2⟩⟩

theorem proof_star_emp (P : Assn I Γ) : P.star Assn.emp = P :=
  Assn.ext fun _ => Set.ext fun w =>
    ⟨fun ⟨p, q, hp, hq, hj⟩ => by
        obtain rfl : q = emp := hq
        rwa [join_func hj (join_emp p)],
      fun hw => ⟨w, emp, hw, rfl, join_emp w⟩⟩

end Laws

section Tokens

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : Ref.ThrModel I} {Γ : Ctx S}

open Ref

theorem proof_handle_wk {A : S.Ty} (x : Var Γ (.base T.tid)) (Q : FmlIn T Γ) :
    (handle (.var x) Q).wk (A := A) = handle (.var (.s x)) Q.wk :=
  Assn.ext fun γ => by
    show {q : LPart 𝔸 W T.Fml | q.1 = hdl W (T.tidN.nm (I.val (.var x) γ.1)) (Q.at γ.1) ∧
        q.2 = Obs.none} =
      {q | q.1 = hdl W (T.tidN.nm (I.val (.var (.s x)) γ)) (Q.at γ.1) ∧ q.2 = Obs.none}
    simp only [Model.val, Model.var]

theorem proof_cellA_wk {A : S.Ty} (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (x : Var Γ (.base T.lck)) (R : FmlIn T Γ) :
    (cellA q hq hq' s (.var x) R).wk (A := A) = cellA q hq hq' s (.var (.s x)) R.wk :=
  Assn.ext fun γ => by
    show {p : LPart 𝔸 W T.Fml | p.1 = cell W (T.lckN.nm (I.val (.var x) γ.1))
        ⟨q, s, R.at γ.1, hq, hq'⟩ ∧ p.2 = Obs.none} =
      {p | p.1 = cell W (T.lckN.nm (I.val (.var (.s x)) γ)) ⟨q, s, R.at γ.1, hq, hq'⟩ ∧
        p.2 = Obs.none}
    simp only [Model.val, Model.var]

theorem proof_liftA_emp : liftA T (Assn.emp : Assn I Γ) = Assn.emp :=
  Assn.ext fun _ => Set.ext fun q =>
    ⟨fun ⟨h1, h2, h3⟩ => Prod.ext (Prod.ext h1 h2) h3, fun h => by
      obtain rfl : q = emp := h
      exact ⟨rfl, rfl, rfl⟩⟩

theorem proof_join_cell {ℓ : 𝔸} {c₁ c₂ c : LCell T.Fml} (h : Cell.cjoin c₁ c₂ c) :
    Join (cell W ℓ c₁) (cell W ℓ c₂) (cell W ℓ c) := by
  refine ⟨join_emp _, join_emp _, fun a => ?_, join_emp _⟩
  show OJoin ((FMap.single ℓ c₁).val a) ((FMap.single ℓ c₂).val a) ((FMap.single ℓ c).val a)
  by_cases ha : a = ℓ
  · subst ha
    rw [FMap.val_single_self, FMap.val_single_self, FMap.val_single_self]
    exact OJoin.some_iff.2 h
  · rw [FMap.val_single_of_ne ha, FMap.val_single_of_ne ha, FMap.val_single_of_ne ha]
    exact OJoin.none_left _

theorem proof_cellA_split {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    lockA r (e ▸ add_pos hq hq') hr v R =
      (lockA q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockA q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) := by
  refine Assn.ext fun γ => Set.ext fun p => ?_
  have hj : Join
      (cellAt q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) false v R γ)
      (cellAt q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) false v R γ)
      (cellAt r (e ▸ add_pos hq hq') hr false v R γ) :=
    proof_join_cell ⟨rfl, rfl, e, fun h => Bool.false_ne_true h.1, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(_, Obs.none), (_, Obs.none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
    · show Join _ _ p.1
      rw [h1]
      exact hj
    · show Join Obs.none Obs.none p.2
      rw [h2]
      exact Obs.join_none_left _
  · rintro ⟨p₁, p₂, ⟨h1, h1'⟩, ⟨h2, h2'⟩, hj1, hj2⟩
    constructor
    · show p.1 = _
      have hj1' : Join p₁.1 p₂.1 p.1 := hj1
      rw [h1, h2] at hj1'
      exact join_func hj1' hj
    · show p.2 = _
      have hj2' : Join p₁.2 p₂.2 p.2 := hj2
      rw [h1', h2'] at hj2'
      exact join_func hj2' (Obs.join_none_left _)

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

theorem CDerOn.proof_joinObs (hR : ∀ c, c.NoEqEffect → R c) (μ : Mode) {Q : FmlIn T Γ}
    {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)} {r : CTm T Γ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r (((Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsA T Γ m O).star (handle v Q)).star F)
      (𝓔.seq (𝓔.joinT v) ε)) := by
  cases μ with
  | tot => exact CDerOn.joinTotal (ok hR) hb h
  | part =>
    refine CDerOn.conseq (ok hR) .part (CDerOn.join (ok hR) (Q := Q) (F := (Ref.obsA T Γ m O).star F)
      (CDerOn.conseq (ok hR) .part h (entails_of_eq ?_))) (entails_of_eq ?_)
    · rw [← proof_star_assoc, star_comm Q.assn]
    · rw [← proof_star_assoc, star_comm (handle v Q)]

theorem CDerOn.proof_forkObs (hR : ∀ c, c.NoEqEffect → R c) (μ : Mode) {P Q : FmlIn T Γ}
    {F : CAssn T Γ} {φ : Fx} {c : CTm T Γ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hP' : ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((Ref.obsA T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) := by
  cases μ with
  | tot => exact CDerOn.forkTotal (ok hR) hP hP' hc hr
  | part =>
    refine CDerOn.fork (ok hR) hP (CDerOn.narrowReg (ok hR) .part hc (SubD.arr ?_ (Fx.le_refl φ))) hr
    exact star_mono (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
      (entails_refl _)

end Rules

end Std

end SSA
