module

public import Silmaril.SSA.MixedDerivations.Typing.Defs

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom
open SSA.Ref (CRuleD16)
open SSA.Guarded.Ref
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Interpretation 𝔸 S W} {T : ThrModel I}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}

/-- Safety alone for all typings, without an SC model, a semantics
of equality or sound effect predicates. Effect conversion retains
the original typing. Only read-only invariant strengthening can
consume an effect predicate to change the safety post. -/
theorem typing (J : Safety.Moded T Sg) (hr : R false .roInv → ReadOrbit J 𝓔 Ax R)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : j.IsTy → j.SafeIn J := by
  induction h with
  | roInv ok μ hd hp F' F δ ih =>
    intro _
    apply SafeRel.ValidReg.then_ (J.rel μ).cons
    apply SafeRel.ValidReg.frame (J.rel μ).frame
    intro γ ρ hρ D hD hk
    have hs := ih trivial γ ρ hρ.1 D hD hk
    refine (J.rel μ).cons ?_ (hr ok hd hp γ ρ D hρ.1 hD hk hs)
    rintro x q ⟨hq, π, he, rfl⟩
    rw [LTyR.at_and]
    have hf := F'.smul_mem π γ _ hρ.2
    rw [he] at hf
    exact ⟨hq, hf⟩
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
  | thenLab _ μ _ δ h => exact fun _ => SafeRel.ValidLab.then_ (J.rel μ).cons (h trivial) (𝓔.fx δ)
  | _ => exact False.elim

/-- Returning the very same logical holding suffices. -/
theorem ReadBack.orbit {J : Safety.Moded T Sg} (h : ReadBack J 𝓔 Ax R) :
    ReadOrbit J 𝓔 Ax R := by
  intro μ Γ ξ l L r P ε hd hp γ ρ D hρ hD hk hs
  refine (J.rel μ).cons ?_ (h hd hp γ ρ D hρ hD hk hs)
  rintro x q ⟨hq, rfl⟩
  exact ⟨hq, 1, one_smul _ _, one_smul _ _⟩

/-- The orbit test is exact for typed tree safety. Necessity uses
the invariant rule with the orbit as assertion and an empty frame. -/
theorem typing_iff (J : Safety.Moded T Sg) :
    (∀ {j : CJudg T 𝓔}, CDerOn Sg 𝓔 Ax R j → j.IsTy → j.SafeIn J) ↔
      (R false .roInv → ReadOrbit J 𝓔 Ax R) := by
  refine ⟨?_, fun hr _ h => typing J hr h⟩
  intro sound ok μ Γ ξ l L r P ε hd hp γ ρ D hρ hD hk _
  let F' := orbit (T := T) γ ((J.rel μ).er ρ)
  have hx := CDerOn.roInv ok μ hd hp F' Assn.emp 𝓔.one
  have hi : (J.rel μ).er ρ ∈ F'.sat γ := ⟨1, one_smul _ _, one_smul _ _⟩
  have hs := sound hx trivial γ ρ ⟨_, _, ⟨hρ, hi⟩, rfl, SepAlg.join_emp _⟩ D hD hk
  refine (J.rel μ).cons ?_ hs
  intro x q hq
  rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and] at hq
  obtain ⟨a, b, ha, rfl, hj⟩ := hq
  exact (SepAlg.join_func (SepAlg.join_emp a) hj) ▸ ha

end Silmaril.Proofs.SSA.MixedDerivations
