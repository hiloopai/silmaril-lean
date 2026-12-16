module

public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Tokens

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : Ref.ThrModel I} {Γ : Ctx S}

open Ref

theorem proof_cellA_wkRev {A : S.Ty} (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (x : Var Γ (.base T.lck)) (R : FmlIn T Γ) :
    (cellARev q hq hq' s (.var x) R).wk (A := A) = cellARev q hq hq' s (.var (.s x)) R.wk :=
  Assn.ext fun γ => by
    show {p : LPart 𝔸 W T.Fml | p.1 = cell W (T.lckN.nm (I.val (.var x) γ.1))
        ⟨q, s, R.at γ.1, hq, hq'⟩ ∧ p.2 = Obs.none ∧ Precise T.sem (R.at γ.1)} =
      {p | p.1 = cell W (T.lckN.nm (I.val (.var (.s x)) γ)) ⟨q, s, R.at γ.1, hq, hq'⟩ ∧
        p.2 = Obs.none ∧ Precise T.sem (R.at γ.1)}
    simp only [Model.val, Model.var]

theorem proof_cellA_splitRev {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    lockARev r (e ▸ add_pos hq hq') hr v R =
      (lockARev q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockARev q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) := by
  refine Assn.ext fun γ => Set.ext fun p => ?_
  have hj : Join
      (cellAt q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) false v R γ)
      (cellAt q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) false v R γ)
      (cellAt r (e ▸ add_pos hq hq') hr false v R γ) :=
    join_cell ⟨rfl, rfl, e, fun h => Bool.false_ne_true h.1, rfl⟩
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
  {I : Ref.Model 𝔸 S W} {T : Ref.ThrModel I} {Sg : Ref.Specs I} {𝓔 : Ref.CEffAlgRev T}
  {Ax : Ref.CAx T}
  {Γ : Ctx S} {l : S.LTy} {L : Ref.LTyR T.parts Γ l}

open Ref

/-- A rule that a set with every rule but `eq-effect`, `det` and `fix-unif` has, where `hR` says
that. -/
local macro "ok " hr:ident : term => `($hr _ (by decide))

variable {R : CRuleRev → Prop}

theorem CDerOnRev.proof_joinObs (hR : ∀ c, c.NoDet → R c) (μ : Mode) {Q : FmlIn T Γ}
    {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)} {r : CTm T Γ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L r (((Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsA T Γ m O).star (handle v Q)).star F)
      (𝓔.seq (𝓔.joinT v) ε)) := by
  cases μ with
  | tot => exact CDerOnRev.joinTotal (ok hR) hb h
  | part =>
    refine CDerOnRev.conseq (ok hR) .part (CDerOnRev.join (ok hR) (Q := Q) (F := (Ref.obsA T Γ m O).star F)
      (CDerOnRev.conseq (ok hR) .part h (entails_of_eq ?_))) (entails_of_eq ?_)
    · ac_rfl
    · ac_rfl

theorem CDerOnRev.proof_forkObs (hR : ∀ c, c.NoDet → R c) (μ : Mode) {P Q : FmlIn T Γ}
    {F : CAssn T Γ} {φ : Fx} {c : CTm T Γ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hP' : ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOnRev Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((Ref.obsA T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerOnRev Sg 𝓔 Ax R (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) := by
  cases μ with
  | tot => exact CDerOnRev.forkTotal (ok hR) hP hP' hc hr
  | part =>
    refine CDerOnRev.fork (ok hR) hP (CDerOnRev.narrowReg (ok hR) .part hc (SubDRev.arr ?_ (Fx.le_refl φ))) hr
    exact star_mono (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
      (entails_refl _)

end Rules

end Std

end SSA
