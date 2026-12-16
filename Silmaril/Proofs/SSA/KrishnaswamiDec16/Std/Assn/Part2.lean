module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Assn.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Tokens

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Γ : Ctx S}

open Ref

theorem proof_handle_wkD16 {A : S.Ty} (x : Var Γ (.base T.tid)) (Q : FmlInD16 T Γ) :
    (handleD16 (.var x) Q).wk (A := A) = handleD16 (.var (.s x)) Q.wk :=
  AssnD16.ext fun γ => by
    show {q : LPart 𝔸 W T.Fml | q.1 = hdl W (T.tidN.nm (I.val (.var x) γ.1)) (Q.at γ.1) ∧
        q.2 = Obs.none} =
      {q | q.1 = hdl W (T.tidN.nm (I.val (.var (.s x)) γ)) (Q.at γ.1) ∧ q.2 = Obs.none}
    simp only [ModelD16.val, ModelD16.var]

theorem proof_cellA_wkD16 {A : S.Ty} (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (x : Var Γ (.base T.lck)) (R : FmlInD16 T Γ) :
    (cellAD16 q hq hq' s (.var x) R).wk (A := A) = cellAD16 q hq hq' s (.var (.s x)) R.wk :=
  AssnD16.ext fun γ => by
    show {p : LPart 𝔸 W T.Fml | p.1 = cell W (T.lckN.nm (I.val (.var x) γ.1))
        ⟨q, s, R.at γ.1, hq, hq'⟩ ∧ p.2 = Obs.none ∧ Precise T.sem (R.at γ.1)} =
      {p | p.1 = cell W (T.lckN.nm (I.val (.var (.s x)) γ)) ⟨q, s, R.at γ.1, hq, hq'⟩ ∧
        p.2 = Obs.none ∧ Precise T.sem (R.at γ.1)}
    simp only [ModelD16.val, ModelD16.var]

theorem proof_liftA_empD16 : liftAD16 T (AssnD16.emp : AssnD16 I Γ) = AssnD16.emp :=
  AssnD16.ext fun _ => Set.ext fun q =>
    ⟨fun ⟨h1, h2, h3⟩ => Prod.ext (Prod.ext h1 h2) h3, fun h => by
      obtain rfl : q = emp := h
      exact ⟨rfl, rfl, rfl⟩⟩

theorem proof_join_cellD16 {ℓ : 𝔸} {c₁ c₂ c : LCell T.Fml} (h : Cell.cjoin c₁ c₂ c) :
    Join (cell W ℓ c₁) (cell W ℓ c₂) (cell W ℓ c) := by
  refine ⟨join_emp _, join_emp _, fun a => ?_, join_emp _⟩
  show OJoin ((FMap.single ℓ c₁).val a) ((FMap.single ℓ c₂).val a) ((FMap.single ℓ c).val a)
  by_cases ha : a = ℓ
  · subst ha
    rw [FMap.val_single_self, FMap.val_single_self, FMap.val_single_self]
    exact OJoin.some_iff.2 h
  · rw [FMap.val_single_of_ne ha, FMap.val_single_of_ne ha, FMap.val_single_of_ne ha]
    exact OJoin.none_left _

theorem proof_cellA_splitD16 {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlInD16 T Γ) :
    lockAD16 r (e ▸ add_pos hq hq') hr v R =
      (lockAD16 q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockAD16 q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) := by
  refine AssnD16.ext fun γ => Set.ext fun p => ?_
  have hj : Join
      (cellAtD16 q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) false v R γ)
      (cellAtD16 q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) false v R γ)
      (cellAtD16 r (e ▸ add_pos hq hq') hr false v R γ) :=
    proof_join_cellD16 ⟨rfl, rfl, e, fun h => Bool.false_ne_true h.1, rfl⟩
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Sg : Ref.SpecsD16 I} {𝓔 : Ref.CEffAlgD16 T}
  {Ax : Ref.CAxD16 T}
  {Γ : Ctx S} {l : S.LTy} {L : Ref.LTyRD16 T.parts Γ l}

open Ref

set_option hygiene false in
/-- A rule that a set with every rule but `eq-effect`, `det` and `fix-unif` has, where `hR` says
that. -/
local macro "ok" : term => `(hR _ (by decide))

variable {R : Bool → CRuleD16 → Prop}

theorem CDerOnD16.proof_joinObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.tid)} {r : CTmD16 T Γ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r (((Ref.obsAD16 T Γ m O).star Q.assn).star F) ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsAD16 T Γ m O).star (handleD16 v Q)).star F)
      (𝓔.seq (𝓔.joinT v) ε)) := by
  cases μ with
  | tot => exact CDerOnD16.joinTotal ok hb h
  | part =>
    refine CDerOnD16.conseq ok .part (CDerOnD16.join ok (Q := Q) (F := (Ref.obsAD16 T Γ m O).star F)
      (CDerOnD16.conseq ok .part h (entails_of_eqD16 ?_))) (entails_of_eqD16 ?_)
    · ac_rfl
    · ac_rfl

theorem CDerOnD16.proof_forkObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {P Q : FmlInD16 T Γ}
    {F Φ : CAssnD16 T Γ} {φ : Fx} {c : CTmD16 T Γ (.arr .unit) .reg}
    {r : CTmD16 T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOnD16 Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((Ref.obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) := by
  cases μ with
  | tot => exact CDerOnD16.forkTotal ok hΦ hent hP hP' hc hr
  | part =>
    refine CDerOnD16.fork ok hΦ hent hP
      (CDerOnD16.narrowReg ok .part hc (SubDD16.arr ?_ (Fx.le_refl φ))) hr
    exact star_monoD16 (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
      (entails_reflD16 _)

end Rules

end Std

end SSA
