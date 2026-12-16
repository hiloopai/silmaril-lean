module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/AssnLaws.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

section Tokens

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W} {T : Ref.ThrModel I 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

open Ref

theorem proof_handle_wk {A : S.Ty} (x : Var Γ (.base T.tid)) (Q : FmlIn T Γ) :
    (handle (.var x) Q).wk (A := A) = handle (.var (.s x)) Q.wk :=
  Assn.ext fun γ => by
    show {q : LPart 𝔸 W T.Fml | q.1 = hdl W (T.tidN.nm (I.val (.var x) γ.1)) (Q.at γ.1) ∧
        q.2 = Obs.none} =
      {q | q.1 = hdl W (T.tidN.nm (I.val (.var (.s x)) γ)) (Q.at γ.1) ∧ q.2 = Obs.none}
    simp only [Interpretation.val, Interpretation.var]

theorem proof_cellA_wk {A : S.Ty} (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (x : Var Γ (.base T.lck)) (R : FmlIn T Γ) :
    (cellA q hq hq' s (.var x) R).wk (A := A) = cellA q hq hq' s (.var (.s x)) R.wk :=
  Assn.ext fun γ => by
    show {p : LPart 𝔸 W T.Fml | p.1 = cell W (T.lckN.nm (I.val (.var x) γ.1))
        ⟨q, s, R.at γ.1, hq, hq'⟩ ∧ p.2 = Obs.none ∧ Precise T.sem (R.at γ.1)} =
      {p | p.1 = cell W (T.lckN.nm (I.val (.var (.s x)) γ)) ⟨q, s, R.at γ.1, hq, hq'⟩ ∧
        p.2 = Obs.none ∧ Precise T.sem (R.at γ.1)}
    simp only [Interpretation.val, Interpretation.var]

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
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(_, Obs.none), (_, Obs.none), ⟨rfl, rfl, h3⟩, ⟨rfl, rfl, h3⟩, ?_, ?_⟩
    · show Join _ _ p.1
      rw [h1]
      exact hj
    · show Join Obs.none Obs.none p.2
      rw [h2]
      exact Obs.join_none_left _
  · rintro ⟨p₁, p₂, ⟨h1, h1', h3⟩, ⟨h2, h2', -⟩, hj1, hj2⟩
    refine ⟨?_, ?_, h3⟩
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W} {T : Ref.ThrModel I 𝒩} {Sg : Ref.Specs I} {𝓔 : Ref.CEffAlg T}
  {Ax : Ref.CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : Ref.LTyR T.parts Γ l}

open Ref

set_option hygiene false in
/-- A rule that a set with every rule but `eq-effect`, `det` and `fix-unif` has, where `hR` says
that. -/
local macro "ok" : term => `(hR _ (by decide))

variable {R : Bool → CRuleD16 → Prop}

theorem CDerOn.proof_joinObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {Q : FmlIn T Γ}
    {F : CAssn T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r (((Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsA T Γ m O).star (handle v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) := by
  cases μ with
  | tot => exact CDerOn.joinTotal ok hb h
  | part =>
    refine CDerOn.conseq ok .part (CDerOn.join ok (Q := Q) (F := (Ref.obsA T Γ m O).star F)
      (CDerOn.conseq ok .part h (entails_of_eq ?_))) (entails_of_eq ?_)
    · ac_rfl
    · ac_rfl

theorem CDerOn.proof_forkObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {P Q : FmlIn T Γ}
    {F Φ : CAssn T Γ} {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) := by
  cases μ with
  | tot => exact CDerOn.forkTotal ok hΦ hent hP hP' hc hr
  | part =>
    refine CDerOn.fork ok hΦ hent hP
      (CDerOn.narrowReg ok .part hc (SubD.arr ?_ (Fx.le_refl φ))) hr
    exact star_mono (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
      (entails_refl _)

end Rules

end Ref

end SSA.Designated
