module

public import Silmaril.SSA.BaseStructure.Standard.Thms

/-! Partial typings of both endpoints of Krishnaswami's base equations.
Work with a common suffix on all label entries, including intermediate stoups. -/

public section

namespace SSA.BasePreservation.Endpoints.Proofs

open Ref SSA.Std BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {S : Specs (model N)} {L X : LTyR (model N) Γ l} {M Y : LTyR (model N) Γ k}
  {r s : RTm (model N) Γ l .reg} {t u : RTm (model N) Γ l (.lab k)}
  {P : Assn (model N) Γ} {ε : Fx} {m : Mode}

abbrev D (S : Specs (model N)) := Der S (HeapTypicality.effects N)

private theorem drop (d : D S (.reg .part L r P ε)) : D S (.reg .part L r P Fx.none) :=
  .subEffectReg d (Fx.le_none _)

private def Test (S : Specs (model N)) : Judg (model N) (HeapTypicality.effects N) → Prop
  | .reg .. | .lab .. => True
  | .eqReg L r s P => D S (.reg .part (L.seq .none) r P Fx.none) ∧ D S (.reg .part (L.seq .none) s P Fx.none)
  | .eqLab L t u M => D S (.lab .part (L.seq .none) t (M.seq .none)) ∧ D S (.lab .part (L.seq .none) u (M.seq .none))

private theorem reg (d : D S (.reg .part L r P ε)) : D S (.reg .part (L.seq .none) r P Fx.none) :=
  drop (.thenReg d Fx.none)

private theorem lab (d : D S (.lab .part L t M)) : D S (.lab .part (L.seq .none) t (M.seq .none)) :=
  .thenLab d Fx.none

private theorem both_none (φ : Fx) : φ.both .none = .none := by
  simp only [Fx.both, Fx.none, and_false]

set_option maxHeartbeats 2000000 in
private theorem test {j} (ha : ∀ {Γ l} L (r s : RTm (model N) Γ l .reg) P, ¬ S.ax L r s P)
    (d : D S j) : Test S j := by
  induction d <;> try exact trivial
  case ax h => exact (ha _ _ _ _ h).elim
  case symmReg h | symmLab h => exact ⟨h.2, h.1⟩
  case transReg h g | transLab h g => exact ⟨h.1, g.2⟩
  case conseqEq hp h => exact ⟨.conseq h.1 hp, .conseq h.2 hp⟩
  case narrowEq he h => exact ⟨.narrowReg h.1 (he.seq_mono _), .narrowReg h.2 (he.seq_mono _)⟩
  case narrowEqLab he h => exact ⟨.narrowLab h.1 (he.seq_mono _), .narrowLab h.2 (he.seq_mono _)⟩
  case subEq he h => exact ⟨.subLab h.1 (he.seq_mono _), .subLab h.2 (he.seq_mono _)⟩
  case orEq h g => exact ⟨.or h.1 g.1, .or h.2 g.2⟩
  case botEq => exact ⟨drop .bot, drop .bot⟩
  case frameEq F h =>
    simp only [Test, ← LTyR.seq_star]
    exact ⟨.frameReg h.1 F, .frameReg h.2 F⟩
  case frameEqLab F h =>
    simp only [Test, ← LTyR.seq_star]
    exact ⟨.frameLab h.1 F, .frameLab h.2 F⟩
  case effEq e h => simpa only [Test, Standard.seq_none, e] using h
  case effEqLab e f h => simpa only [Test, Standard.seq_none, e, f] using h
  case congFst h => exact ⟨.fst h.1, .fst h.2⟩
  case congSnd h => exact ⟨.snd h.1, .snd h.2⟩
  case congPair h g => exact ⟨.pair h.1 g.1, .pair h.2 g.2⟩
  case congFix h g => exact ⟨.fix h.1 g.1, .fix h.2 g.2⟩
  case congSletReg h g => exact ⟨.sletReg h.1 g.1, .sletReg h.2 g.2⟩
  case congSletLab h g => exact ⟨.sletLab h.1 g.1, .sletLab h.2 g.2⟩
  case fixUnique _ hf _ _ _ h => exact ⟨h.1, lab hf⟩
  case ghostAssnObserve e d _ | ghostAssnInhale e d _ | ghostAssnExhale e d _ =>
    cases Assn.ext e
    exact ⟨reg d, reg d⟩
  case exEq h =>
    simp only [Test, ← LTyR.seq_wk] at h
    exact ⟨.exReg h.1, .exReg h.2⟩
  case congLam h =>
    simp only [Test, LTyR.seq, both_none]
    simp only [Test, ← LTyR.seq_wk] at h
    exact ⟨.lam h.1, .lam h.2⟩
  case congInhale h =>
    simp only [Test, ← LTyR.seq_wk] at h
    exact ⟨drop (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.none) h.1),
      drop (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.none) h.2)⟩
  case congNew h =>
    simp only [Test, ← LTyR.seq_wk] at h
    exact ⟨drop (.new (𝓔 := HeapTypicality.effects N) (ε := Fx.none) h.1),
      drop (.new (𝓔 := HeapTypicality.effects N) (ε := Fx.none) h.2)⟩
  case congExhale he _ h =>
    simp only [Test, ← LTyR.seq_wk] at h
    exact ⟨drop (.exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.none) _ he h.1),
      drop (.exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.none) _ he h.2)⟩
  case congObserve he _ h =>
    simp only [Test, ← LTyR.seq_wk] at h
    exact ⟨drop (.observe (𝓔 := HeapTypicality.effects N) (ε := Fx.none) _ he h.1),
      drop (.observe (𝓔 := HeapTypicality.effects N) (ε := Fx.none) _ he h.2)⟩
  case congApp P φ t t' v v' _ e h =>
    simp only [Test, LTyR.seq, both_none] at h
    have hp : P.subst v = P.subst v' :=
      Assn.ext fun γ => by simp only [Assn.subst, e γ]
    exact ⟨.app h.1 v (Fx.le_none _), hp.symm ▸ Der.app h.2 v' (Fx.le_none _)⟩
  case congLet v v' r r' e _ h =>
    simp only [Test, ← LTyR.seq_wk] at h
    have hp : Assn.eqTop (I := model N) v = Assn.eqTop v' :=
      Assn.ext fun γ => by simp only [Assn.eqTop, Assn.pure, e γ.1]
    exact ⟨.let_ h.1, .let_ (hp ▸ h.2)⟩
  case congLetpair v v' r r' e _ h =>
    simp only [Test, ← LTyR.seq_wk] at h
    have hp : Assn.pairTop (I := model N) v = Assn.pairTop v' :=
      Assn.ext fun γ => by simp only [Assn.pairTop, Assn.pure, e γ.1.1]
    exact ⟨.letpair h.1, .letpair (hp ▸ h.2)⟩
  case congCase v v' r r' s s' e _ _ h g =>
    simp only [Test, ← LTyR.seq_wk] at h g
    have hp : Assn.inlTop (I := model N) v = Assn.inlTop v' :=
      Assn.ext fun γ => by simp only [Assn.inlTop, Assn.pure, e γ.1]
    have hq : Assn.inrTop (I := model N) v = Assn.inrTop v' :=
      Assn.ext fun γ => by simp only [Assn.inrTop, Assn.pure, e γ.1]
    exact ⟨drop (.case (𝓔 := HeapTypicality.effects N) (ε := Fx.none) (ε' := Fx.none) h.1 g.1),
      drop (.case (𝓔 := HeapTypicality.effects N) (ε := Fx.none) (ε' := Fx.none) (hp ▸ h.2) (hq ▸ g.2))⟩
  case congOp f v v' u F r r' e _ h =>
    simp only [Test, ← LTyR.seq_wk] at h
    have hp : (S.sp f).preAt v u = (S.sp f).preAt v' u :=
      Assn.ext fun γ => by simp only [Spec.preAt, e γ]
    have hq : (S.sp f).postAt v u = (S.sp f).postAt v' u :=
      Assn.ext fun γ => by simp only [Spec.postAt, e γ.1]
    refine ⟨drop (.op (𝓔 := HeapTypicality.effects N) (ε := Fx.none) v u h.1), ?_⟩
    rw [hp]
    exact drop (.op (𝓔 := HeapTypicality.effects N) (ε := Fx.none) v' u (hq ▸ h.2))
  all_goals first
    | exact ⟨reg (by assumption), reg (by assumption)⟩
    | exact ⟨lab (by assumption), lab (by assumption)⟩

theorem region (ha : ∀ {Γ l} L (r s : RTm (model N) Γ l .reg) P, ¬ S.ax L r s P)
    (d : D S (.eqReg L r s P)) :
    D S (.reg .part L r P Fx.none) ∧ D S (.reg .part L s P Fx.none) := by
  obtain ⟨hr, hs⟩ := test ha d
  exact ⟨.narrowReg hr (.seq L _), .narrowReg hs (.seq L _)⟩

theorem label (ha : ∀ {Γ l} L (r s : RTm (model N) Γ l .reg) P, ¬ S.ax L r s P)
    (d : D S (.eqLab L t u M)) :
    D S (.lab .part L t (M.set .none)) ∧ D S (.lab .part L u (M.set .none)) := by
  rw [← Standard.seq_none]
  obtain ⟨ht, hu⟩ := test ha d
  exact ⟨.narrowLab ht (.seq L _), .narrowLab hu (.seq L _)⟩

end SSA.BasePreservation.Endpoints.Proofs
