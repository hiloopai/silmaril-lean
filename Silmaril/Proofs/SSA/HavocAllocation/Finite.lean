module

public import Silmaril.SSA.HavocAllocation.Finite.Defs
public import Silmaril.SSA.HavocDerivations.Boundary.Thms

/-!
# A finite set of law instances suffices for each derivation

Adapted from Neel Krishnaswami's induction for T2
(`lean/SSA/Conc/Sound.lean`, see `NOTICES/KrishnaswamiSSA`).
Standard validity discharges the typing subderivations. Only
equational premises contribute law instances to the list.
-/

public section

namespace SSA.HavocAllocation.Proofs

open Ref SSA.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "T" => thr A
local notation "J" => CJudg (thr A) (eff A)
local notation "D" => CDer (specs A) (eff A) (ax A)

private def Basis (j : J) : Prop :=
  ∃ xs : List J, (∀ i ∈ xs, Direct i) ∧
    ∀ E : Bool → EqSem T, (∀ i ∈ xs, i.Sem E (effSem A)) → j.Sem E (effSem A)

variable {i j k : CJudg (thr A) (eff A)}

private theorem noneNeeded (h : ∀ E, j.Sem E (effSem A)) : Basis j :=
  ⟨[], by simp, fun E _ => h E⟩

private theorem one (h : Basis i) (f : ∀ E, i.Sem E (effSem A) → j.Sem E (effSem A)) :
    Basis j := by
  obtain ⟨xs, hx, hh⟩ := h
  exact ⟨xs, hx, fun E g => f E (hh E g)⟩

private theorem two (h : Basis i) (h' : Basis j)
    (f : ∀ E, i.Sem E (effSem A) → j.Sem E (effSem A) → k.Sem E (effSem A)) : Basis k := by
  obtain ⟨xs, hx, hh⟩ := h
  obtain ⟨ys, hy, hh'⟩ := h'
  refine ⟨xs ++ ys, fun a ha => (List.mem_append.mp ha).elim (hx a) (hy a), ?_⟩
  exact fun E g => f E (hh E fun a h => g a (List.mem_append.mpr (.inl h)))
    (hh' E fun a h => g a (List.mem_append.mpr (.inr h)))

private theorem single (hl : Direct j) : Basis j :=
  ⟨[j], by simpa using hl, fun _ g => g _ (by simp)⟩

private def EqBasis : J → Prop
  | .lab .. | .reg .. => True
  | x => Basis x

private theorem fresh_spec (f : SEOp) (hf : (specs A).fresh f) :
    ((specs A).sp f).Valid True := by
  intro a b h hh g w hj
  obtain ⟨O, h1, h2, h3⟩ := specs_valid f a b h hh g w hj
  refine ⟨O, h1, h2, fun o ho => ?_⟩
  obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
  exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩

private theorem eqBasis (h : D j) : EqBasis j := by
  have hE := equivariant (𝔸 := A)
  have hW1 := Heap.w1 (𝔸 := A)
  induction h with
  | law hl ht hs ht' _ _ _ => exact single ⟨hl.mono ht, ⟨_, hs⟩, ⟨_, ht'⟩⟩
  | reflReg hs _ => exact noneNeeded fun _ => CEqReg.refl hE hW1 (OuterSoundness.standard hs).1
  | symmReg _ ih => exact one ih fun _ ih => CEqReg.symm ih
  | transReg _ _ ih ih' => exact two ih ih' fun _ ih ih' => CEqReg.trans ih ih'
  | eqConseq _ hP ih => exact one ih fun _ ih => CEqReg.conseq ih hP
  | eqNarrowReg _ hL ih => exact one ih fun _ ih => CEqReg.narrow ih hL.sound.1
  | eqOr _ _ ih ih' => exact two ih ih' fun _ ih ih' => CEqReg.or ih ih'
  | eqEx _ ih => exact one ih fun _ ih => CEqReg.ex ih
  | eqBot => exact noneNeeded fun _ => CEqReg.bot
  | eqFrameReg _ F ih => exact one ih fun _ ih => CEqReg.frame hW1 ih F
  | effReg _ hL ih =>
    exact one ih fun _ ih => CEqReg.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset
  | reflLab hs _ => exact noneNeeded fun _ => CEqLab.refl hE hW1 (OuterSoundness.standard hs).1
  | symmLab _ ih => exact one ih fun _ ih => CEqLab.symm ih
  | transLab _ _ ih ih' => exact two ih ih' fun _ ih ih' => CEqLab.trans ih ih'
  | eqSubLab _ hM ih => exact one ih fun _ ih => CEqLab.sub ih hM.sound.1
  | eqNarrowLab _ hL ih => exact one ih fun _ ih => CEqLab.narrow ih hL.sound.1
  | eqFrameLab _ F ih => exact one ih fun _ ih => CEqLab.frame hW1 ih F
  | effLab _ hL hM ih =>
    exact one ih fun _ ih => CEqLab.sub (CEqLab.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | congFst _ ih => exact one ih fun _ ih => CEqLab.fst ih
  | congSnd _ ih => exact one ih fun _ ih => CEqLab.snd ih
  | congPair _ _ ih ih' => exact two ih ih' fun _ ih ih' => CEqLab.pair ih ih'
  | congLam φ _ ih => exact one ih fun _ ih => CEqLab.lam φ ih
  | congFix _ _ ih ih' => exact two ih ih' fun _ ih ih' => CEqLab.fix ih ih'
  | congSletLab _ _ ih ih' => exact two ih ih' fun _ ih ih' => CEqLab.slet ih ih'
  | congApp _ v ih => exact one ih fun _ ih => CEqReg.app ih v
  | congLet _ ih => exact one ih fun _ ih => CEqReg.let_ ih
  | congLetpair _ ih => exact one ih fun _ ih => CEqReg.letpair ih
  | congOp v e _ ih => exact one ih fun _ ih => CEqReg.op hE hW1 noInvent localAct _ (specs_valid _) v e ih
  | congOpFresh v e hf _ ih =>
    exact one ih fun _ ih => CEqReg.opFresh hE hW1 noInvent localAct _ (fresh_spec _ hf) v e ih
  | congCase _ _ ih ih' => exact two ih ih' fun _ ih ih' => CEqReg.case ih ih'
  | congSletReg _ _ ih ih' => exact two ih ih' fun _ ih ih' => CEqReg.slet ih ih'
  | andBeta1 hs _ _ _ =>
    exact noneNeeded fun _ => CEqLab.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ => CTm.den_fst_pair _ _ γ
  | andBeta2 hs _ _ _ =>
    exact noneNeeded fun _ => CEqLab.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ => CTm.den_snd_pair _ _ γ
  | andEta hs _ _ _ =>
    exact noneNeeded fun _ => CEqLab.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ => CTm.den_pair_eta _ γ
  | topEta hs _ _ _ =>
    exact noneNeeded fun _ => CEqLab.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ => CTm.den_top_eta _ .top γ
  | arrEta hs _ _ _ =>
    exact noneNeeded fun _ => CEqLab.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ => CTm.den_lam_eta _ γ
  | stoupBetaLab hs _ _ _ =>
    exact noneNeeded fun _ => CEqLab.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ => CTm.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ r v hs _ _ _ =>
    exact noneNeeded fun _ => CEqReg.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ _ => CTm.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ r v hs _ _ _ =>
    exact noneNeeded fun _ => CEqReg.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ _ => CTm.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ r v w hs _ _ _ =>
    exact noneNeeded fun _ => CEqReg.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ _ => CTm.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ r v hs _ _ _ =>
    exact noneNeeded fun _ => CEqReg.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ _ => CTm.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ v r₁ r₂ hs _ _ _ =>
    exact noneNeeded fun _ => CEqReg.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ _ => CTm.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ v r₁ r₂ hs _ _ _ =>
    exact noneNeeded fun _ => CEqReg.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ _ => CTm.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ v r hs _ _ _ =>
    exact noneNeeded fun _ => CEqReg.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ _ => CTm.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ t r hs _ _ _ =>
    exact noneNeeded fun _ => CEqReg.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ _ => CTm.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ r r' u hs _ _ _ =>
    exact noneNeeded fun _ => CEqReg.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ _ => CTm.den_zero_eta u r r' γ
  | rewrite r hvw hs _ _ _ =>
    exact noneNeeded fun _ => CEqReg.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ hne => CTm.den_rewrite r (hvw γ hne)
  | fixBeta hs _ _ _ =>
    exact noneNeeded fun _ => CEqLab.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ => CTm.den_fix_beta _ _ γ
  | fixNat hs _ _ _ =>
    exact noneNeeded fun _ => CEqLab.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ => CTm.den_fix_nat _ _ _ γ
  | fixDiag hs _ _ _ =>
    exact noneNeeded fun _ => CEqLab.of_eq hE hW1 (OuterSoundness.standard hs).1
      fun γ => CTm.den_fix_diag _ _ γ
  | fixUnique ρ hρ hwf hs ht _ _ _ ih =>
    exact one ih fun _ ih => CEqLab.fixUnique hE hW1 ρ hρ hwf
      (OuterSoundness.standard hs).1 (OuterSoundness.standard ht).1 ih
  | congInhale _ ih => exact one ih fun _ ih => CEqReg.inhale hE hW1 ih
  | congExhale e hdet _ ih => exact one ih fun _ ih => CEqReg.exhale hE hW1 e hdet ih
  | congObserve e hfun _ ih => exact one ih fun _ ih => CEqReg.observe hE hW1 e hfun ih
  | congNew _ ih => exact one ih fun _ ih => CEqReg.new hE hW1 ih
  | ghostAssnInhale r hPP' hs _ =>
    obtain rfl := Assn.ext hPP'
    exact noneNeeded fun _ => CEqReg.refl hE hW1 (OuterSoundness.standard hs).1
  | ghostAssnExhale r hPP' hs _ =>
    obtain rfl := Assn.ext hPP'
    exact noneNeeded fun _ => CEqReg.refl hE hW1 (OuterSoundness.standard hs).1
  | ghostAssnObserve r hPP' hs _ =>
    obtain rfl := Assn.ext hPP'
    exact noneNeeded fun _ => CEqReg.refl hE hW1 (OuterSoundness.standard hs).1
  | congFork hP _ _ ih ih' => exact two ih ih' fun _ ih ih' => CEqReg.fork hE hW1 hP ih ih'
  | congJoin _ ih => exact one ih fun _ ih => CEqReg.join hE hW1 ih
  | congDetach he _ ih => exact one ih fun _ ih => CEqReg.detach hE hW1 he ih
  | congNewlock hR _ ih => exact one ih fun _ ih => CEqReg.newlock hE hW1 hR ih
  | congAcquire _ ih => exact one ih fun _ ih => CEqReg.acquire hE hW1 ih
  | congRelease _ ih => exact one ih fun _ ih => CEqReg.release hE hW1 ih
  | congDestroy _ ih => exact one ih fun _ ih => CEqReg.destroy hE hW1 ih
  | _ => trivial

theorem finite_laws (h : D j) :
    ∃ xs : List J, (∀ i ∈ xs, Direct i) ∧
      ∀ E : Bool → EqSem T, (∀ i ∈ xs, i.Sem E (effSem A)) → j.Sem E (effSem A) := by
  cases j with
  | reg | lab => exact noneNeeded fun _ => OuterSoundness.standard h
  | eqReg | eqLab => exact eqBasis h

private theorem list_bound (xs : List J) :
    ∃ n : ℕ, ∀ i ∈ xs, ∀ γ : (model A).env i.ctx, (Nom.supp (𝔸 := A) γ).card ≤ n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons i xs ih =>
    obtain ⟨n, hn⟩ := HavocDerivations.context_bound (𝔸 := A) i.ctx
    obtain ⟨m, hm⟩ := ih
    refine ⟨max n m, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact fun γ => (hn γ).trans (le_max_left _ _)
    · exact fun γ => (hm j hj γ).trans (le_max_right _ _)

theorem bounded_contexts (h : D j) :
    ∃ n : ℕ, ∀ E : Bool → EqSem T,
      (∀ i : J, Direct i → (∀ γ : (model A).env i.ctx, (Nom.supp (𝔸 := A) γ).card ≤ n) →
        i.Sem E (effSem A)) → j.Sem E (effSem A) := by
  obtain ⟨xs, hx, hh⟩ := finite_laws h
  obtain ⟨n, hn⟩ := list_bound xs
  exact ⟨n, fun E sat => hh E fun i hi => sat i (hx i hi) (hn i hi)⟩

end SSA.HavocAllocation.Proofs
