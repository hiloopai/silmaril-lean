module

public import Silmaril.SSA.MixedDesignations.Typing.Defs

public section
namespace Silmaril.Proofs.SSA.MixedDesignations
open Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.RAV SSA.Designated.Ref Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B (State 𝔸 F)}
  (T : ThrModel I N) (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸))
  (app : F → Val 𝔸 → T.Fml)

variable {T f app} {H : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {R : Bool → SSA.Ref.CRuleD16 → Prop} (hc : Compatible T f app H)

/-- The minimal name set suffices at every larger known set.
Postconditions on the mixed stage do not depend on that set. -/
theorem retain (hr : ReadCheck T f app H E Ax R)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {μ : Mode} {ε : E.E Γ}
    (hd : CDerOn H E Ax R (.reg μ L r P ε)) (hro : E.pred .ro ε)
    (hs : (relation T f app).ValidReg L r P) (F' : CAssn T Γ) :
    (relation T f app).ValidReg (L.and F') r (P.and F') := by
  rintro γ ⟨V, p, o⟩ ⟨hp, hF⟩ D hγ hk
  have hmin := hr hd hro hs γ V p o hk.1 hp
  have hsub : inputNames T γ V p ⊆ D :=
    Finset.union_subset (Finset.union_subset hγ hk.2.1) hk.2.2
  have hD := RSafeX.weaken hmin hsub (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  refine Silmaril.SSA.MixedDerivations.held_conseq ?_ hD
  rintro x q ⟨hq, π, he, rfl⟩
  rw [LTyR.at_and]
  have hF' := F'.smul_mem π γ _ hF
  rw [he] at hF'
  exact ⟨hq, hF'⟩

/-- Interpret the designated derivation itself. The two effect
conversions retain their original typing. The invariant rule uses
`retain` on its already valid premise. -/
theorem typing (hr : R false .roInv → ReadCheck T f app H E Ax R)
    {j : CJudg T E} (hd : CDerOn H E Ax R j) : j.IsTy → j.SafeIn (moded hc) := by
  let J := moded hc
  change j.IsTy → j.SafeIn J
  induction hd with
  | roInv ok μ d hro F' _ _ ih =>
    intro _
    apply SafeRel.ValidReg.then_ (J.rel μ).cons
    apply SafeRel.ValidReg.frame (J.rel μ).frame
    have hs := ih trivial
    simp only [CJudg.SafeIn, J, moded_rel] at hs
    unfold J
    rw [moded_rel hc μ]
    exact retain (hr ok) d hro hs F'
  | eqEffectReg _ _ _ _ _ ih _ _ => exact ih
  | eqEffectLab _ _ _ he _ _ ih _ _ =>
    exact fun _ => SafeRel.ValidLab.sub (ih trivial) fun γ x =>
      (LTyR.at_eq_of_set_eq he γ x).superset
  | stoup _ μ => exact fun _ => SafeRel.ValidLab.stoup (J.rel μ).ret _
  | fst _ _ _ h => exact fun _ => SafeRel.ValidLab.fst (h trivial)
  | snd _ _ _ h => exact fun _ => SafeRel.ValidLab.snd (h trivial)
  | pair _ _ _ _ h k => exact fun _ => SafeRel.ValidLab.pair (h trivial) (k trivial)
  | top => exact fun _ => SafeRel.ValidLab.top
  | lam _ _ _ h => exact fun _ => SafeRel.ValidLab.lam _ (h trivial)
  | fix _ _ _ h k =>
    exact fun _ => SafeRel.ValidLab.fix ((J.rel .part).loop rfl) (J.rel .part).seq (h trivial) (k trivial)
  | fixTotal _ r he hw _ _ h k =>
    exact fun _ => SafeRel.ValidLab.fixT ((J.rel .tot).loopT rfl) (J.rel .tot).seq
      (J.rel .tot).knMono r he hw (h trivial) (k trivial)
  | forgetLab _ _ h => exact fun _ => J.forgetLab (h trivial)
  | sletLab _ μ _ _ h k => exact fun _ => SafeRel.ValidLab.slet (J.rel μ).seq (h trivial) (k trivial)
  | subLab _ _ _ hm h => exact fun _ => SafeRel.ValidLab.sub (h trivial) hm.sound.1
  | narrowLab _ μ _ hl h => exact fun _ => SafeRel.ValidLab.narrow (J.rel μ).cons (h trivial) hl.sound.1
  | meet _ _ _ _ h k => exact fun _ => SafeRel.ValidLab.meet (h trivial) (k trivial)
  | frameLab _ μ _ F h => exact fun _ => SafeRel.ValidLab.frame (J.rel μ).frame (h trivial) F
  | exLab _ μ _ h => exact fun _ => SafeRel.ValidLab.ex (J.rel μ).forget (J.rel μ).knMono (h trivial)
  | app _ _ _ v _ h => exact fun _ => SafeRel.ValidReg.app (h trivial) v
  | let_ _ _ _ h => exact fun _ => SafeRel.ValidReg.let_ (h trivial)
  | letpair _ _ _ h => exact fun _ => SafeRel.ValidReg.letpair (h trivial)
  | case _ _ _ _ h k => exact fun _ => SafeRel.ValidReg.case (h trivial) (k trivial)
  | abort _ _ v => exact fun _ => SafeRel.ValidReg.abort v
  | sletReg _ μ _ _ h k => exact fun _ => SafeRel.ValidReg.slet (J.rel μ).seq (h trivial) (k trivial)
  | conseq _ _ _ he h => exact fun _ => SafeRel.ValidReg.conseq (h trivial) he
  | narrowReg _ μ _ hl h => exact fun _ => SafeRel.ValidReg.narrow (J.rel μ).cons (h trivial) hl.sound.1
  | or _ _ _ _ h k => exact fun _ => SafeRel.ValidReg.or (h trivial) (k trivial)
  | bot => exact fun _ => SafeRel.ValidReg.bot
  | frameReg _ μ _ F h => exact fun _ => SafeRel.ValidReg.frame (J.rel μ).frame (h trivial) F
  | exReg _ μ _ h => exact fun _ => SafeRel.ValidReg.ex (J.rel μ).forget (J.rel μ).knMono (h trivial)
  | forgetReg _ _ h => exact fun _ => J.forgetReg (h trivial)
  | op _ μ v e _ h => exact fun _ => SafeRel.ValidReg.op ((J.rel μ).op _) v e (h trivial)
  | opFresh _ μ v e hf _ h => exact fun _ => SafeRel.ValidReg.opFresh ((J.rel μ).op _) hf v e (h trivial)
  | observe _ μ e hf hv _ h => exact fun _ => SafeRel.ValidReg.observe (J.rel μ).observe e hf hv (h trivial)
  | fork _ hΦ he hp _ _ h k =>
    exact fun _ => SafeRel.ValidReg.fork ((J.rel .part).fork rfl) hp
      (SafeRel.ValidReg.conseq (h trivial) (hΦ.and_ceil_entails he)) (k trivial)
  | forkTotal _ hΦ he hp hn _ _ h k =>
    exact fun _ => SafeRel.ValidReg.forkT ((J.rel .tot).forkT rfl) hp hn
      (SafeRel.ValidReg.conseq (h trivial) (hΦ.and_ceil_entails he)) (k trivial)
  | join _ _ h => exact fun _ => SafeRel.ValidReg.join ((J.rel .part).join rfl) (h trivial)
  | joinTotal _ hb _ h => exact fun _ => SafeRel.ValidReg.joinT ((J.rel .tot).joinT rfl) hb (h trivial)
  | detach _ μ he _ h => exact fun _ => SafeRel.ValidReg.detach (J.rel μ).detach he (h trivial)
  | newlock _ μ hp hh _ h => exact fun _ => SafeRel.ValidReg.newlock (J.rel μ).newlock hp hh (h trivial)
  | acquire _ μ hb _ h | acquire1 _ μ hb _ h =>
    exact fun _ => SafeRel.ValidReg.acquire (J.rel μ).acquire hb (h trivial)
  | release _ μ hh _ h => exact fun _ => SafeRel.ValidReg.release (J.rel μ).release hh (h trivial)
  | destroy _ μ _ h => exact fun _ => SafeRel.ValidReg.destroy (J.rel μ).destroy (h trivial)
  | subEffectReg _ _ _ _ h => exact h
  | thenReg _ μ _ _ h => exact fun _ => SafeRel.ValidReg.then_ (J.rel μ).cons (h trivial) _
  | thenLab _ μ _ δ h => exact fun _ => SafeRel.ValidLab.then_ (J.rel μ).cons (h trivial) (E.fx δ)
  | _ => exact False.elim

/-- For any compatible signature, universal typed tree safety
is equivalent to the minimal-input test when `roInv` is enabled. -/
theorem typing_iff :
    (∀ {j : CJudg T E}, CDerOn H E Ax R j → j.IsTy → j.SafeIn (moded hc)) ↔
      (R false .roInv → ReadCheck T f app H E Ax R) := by
  refine ⟨?_, fun hr _ h => typing hc hr h⟩
  intro sound ok μ Γ ξ l L r P ε hd hro _ γ V p o hcur hp
  let q := (Silmaril.SSA.MixedDerivations.project p, o)
  let F' := orbit T γ q
  have hy := sound (CDerOn.roInv ok μ hd hro F' Assn.emp E.one) trivial
  simp only [CJudg.SafeIn, moded_rel] at hy
  have hi : q ∈ F'.sat γ := ⟨1, one_smul _ _, one_smul _ _⟩
  have hs := hy γ (V, p, o) ⟨_, _, ⟨hp, hi⟩, rfl, SepAlg.join_emp _⟩ (inputNames T γ V p)
    (Finset.subset_union_left.trans Finset.subset_union_left)
    ⟨hcur, Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right⟩
  refine Silmaril.SSA.MixedDerivations.held_conseq ?_ hs
  intro x a ha
  rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and] at ha
  obtain ⟨b, _, hb, rfl, hj⟩ := ha
  exact (SepAlg.join_func (SepAlg.join_emp b) hj) ▸ hb

end Silmaril.Proofs.SSA.MixedDesignations
