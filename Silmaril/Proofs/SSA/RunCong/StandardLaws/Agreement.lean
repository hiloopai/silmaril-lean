module

public import Silmaril.SSA.RunCong.StandardLaws.Start.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.AxAgree.Thms

/-!
Standard equations on runs, 17 December 2026. The decompositions below
follow Neel Krishnaswami's SC/Std/AxAgree and SC/Conc/LawAgree in *ssa-v2*.
Silmaril changes the domain of the agreement test and derives the two
head conditions from fitting starts.
-/

public section

namespace SSA.Designated.SC

open SSA.Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem StandardLaws.observeDiscard (hW : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} (F : Assn I.toInterpretation (A :: Γ)) (r : CTm T Γ ξ l .reg) :
    AgreeAtRuns (.observe A F r.wkG) r (fitting P) := by
  intro γ q hq D hγ _
  let skip : I.T PUnit := Tree.ret PUnit.unit
  have sk : Supports (↑D : Set 𝔸) skip :=
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl)
  have fo := (supports_observe F γ).mono (Finset.coe_subset.2 hγ)
  have fk : FunSupports (↑D : Set 𝔸) (fun _ : I.ty A => skip) := fun π hπ _ => sk π hπ
  refine ⟨PUnit, inferInstance, Tree.bind (I.observe A (F.fam γ)) (fun _ => skip),
    skip, fun _ => r.den γ, ?_, ?_, ?_, sk, fun π hπ _ => supports_denD r γ hγ π hπ, ?_⟩
  · rw [den_observe, Tree.thrF_bind, Tree.bind_assoc]
    simp only [CTm.den_wkG, skip, Tree.thrF_ret, Tree.ret_bind]
  · simp only [skip, Tree.thrF_ret, Tree.ret_bind]
  · simpa only [Set.union_self] using Tree.supports_bind fo fk
  · intro hv _
    obtain ⟨hf, _, he⟩ := validRuns_observe_inv hq.2.any hv
    exact Machine.agreeNom_observe_discard hW hf he D

end SSA.Designated.SC

namespace SSA.Designated.SC.Std

open SSA.Std SSA.Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

-- Collapse a discarded result before the common continuation.
private theorem den_ignore (f : SEOpD16) (v : Tm sigD16 .pure ξ.ctx (sigD16.esrc f))
    (r : CTm (thr 𝔸) Γ ξ k .reg) (γ : (model 𝔸).env Γ) :
    (CTm.op f v r.wk).den γ =
      Tree.bind (Tree.thrF ((model 𝔸).act f ((model 𝔸).val v.lg γ))) fun _ => r.den γ := by
  rw [den_op]
  congr 1
  funext x
  rw [den_lam_apply, CTm.den_wk]

private theorem defined_of_spec (f : SEOpD16) {a : (model 𝔸).ty (sigD16.esrc f)}
    {b : (model 𝔸).ty ((specs 𝔸).sp f).G} {h : Heap 𝔸}
    (hp : h ∈ ((specs 𝔸).sp f).pre a b) : (machD16 𝔸).step ⟨f, a⟩ h ≠ none := by
  obtain ⟨O, hs, _⟩ := specs_valid f a b h hp emp h (join_emp h)
  exact hs ▸ Option.some_ne_none O

set_option maxHeartbeats 1200000 in
theorem StandardLaws.heap (h : ax 𝔸 L s s' P) : AgreeAtRuns s s' (fitting P) := by
  intro γ q hq D hγ hp
  have hh : supp q.1.1 ⊆ D := supp_state_sub hp
  have hu : Supports (↑D : Set 𝔸) (Tree.ret PUnit.unit : (model 𝔸).T PUnit) :=
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl)
  have sv {A : sigD16.Ty} (v : Tm sigD16 .pure Γ A) : supp ((model 𝔸).val v γ) ⊆ D :=
    (supp_val (I := (model 𝔸).toInterpretation) v γ).trans hγ
  cases h with
  | read l w r hP =>
    refine ⟨Val 𝔸, inferInstance, _, Tree.ret ((model 𝔸).val w.lg γ), (CTm.lam r).den γ,
      den_op (T := thr 𝔸) (f := SEOpD16.read) l r γ, ?_, supports_actD SEOpD16.read l.lg γ hγ,
      Machine.supports_ret_of_supp (sv w.lg), funSupports_lam r γ hγ,
      fun _ _ => agreeNom_read (val_of_pt (hP γ hq.1)) D⟩
    rw [CTm.den_subst₁, Tree.thrF_ret, Tree.ret_bind, den_lam_apply]
  | writeSame l w _ hP =>
    refine ⟨PUnit, inferInstance, _, _, fun _ => s'.den γ, ?_, ?_,
      supports_writeD l.lg w.lg γ hγ, hu, fun π hπ _ => supports_denD s' γ hγ π hπ,
      fun _ _ => agreeNom_write_same (val_of_pt (hP γ hq.1)) D⟩
    · rw [den_ignore, Tm.lg_pair, val_pair]
    · rw [Tree.thrF_ret, Tree.ret_bind]
  | writeWrite l w w' r =>
    have sw := supports_writeD l.lg w.lg γ hγ
    have sw' := supports_writeD l.lg w'.lg γ hγ
    refine ⟨PUnit, inferInstance, _, _, fun _ => r.den γ, ?_, ?_,
      supports_bind' sw (fun π hπ _ => sw' π hπ), sw',
      fun π hπ _ => supports_denD r γ hγ π hπ, ?_⟩
    · rw [den_op, Tm.lg_pair, val_pair, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_lam_apply, den_ignore, Tm.lg_pair, val_pair, Interpretation.val_lg_wk,
        Interpretation.val_lg_wk, CTm.den_wk]
    · rw [den_ignore, Tm.lg_pair, val_pair]
    · intro hv _
      exact agreeNom_write_write (write_ne_noneD16 (validRuns_act_inv hq.2.any hv)) hh (sv w'.lg)
  | writeFree l w r =>
    have sf := supports_actD SEOpD16.free l.lg γ hγ
    refine ⟨PUnit, inferInstance, _, _, fun _ => r.den γ, ?_, den_ignore .free l r γ,
      supports_bind' (supports_writeD l.lg w.lg γ hγ) (fun π hπ _ => sf π hπ), sf,
      fun π hπ _ => supports_denD r γ hγ π hπ,
      fun _ _ => agreeNom_write_free (mem_of_val l.lg γ hγ) (sv w.lg) hh⟩
    rw [den_op, Tm.lg_pair, val_pair, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [den_lam_apply, den_ignore, Interpretation.val_lg_wk, CTm.den_wk]
  | allocFree w _ =>
    refine ⟨PUnit, inferInstance, _, _, fun _ => s'.den γ, ?_, ?_,
      supports_bind' (supports_actD SEOpD16.alloc w.lg γ hγ)
        (fun π _ x => (model 𝔸).smul_act π SEOpD16.free x),
      hu, fun π hπ _ => supports_denD s' γ hγ π hπ, fun _ _ => agreeNom_alloc_free hh⟩
    · rw [den_op, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      lg_simp
      rw [den_lam_apply, den_ignore, Interpretation.val_lg_z, CTm.den_wk]
    · rw [Tree.thrF_ret, Tree.ret_bind]
  | allocWrite w w' r =>
    refine ⟨𝔸, inferInstance, _, _, (CTm.lam r).den γ, ?_,
      den_op (T := thr 𝔸) (f := SEOpD16.alloc) w' r γ,
      supports_bind' (supports_actD SEOpD16.alloc w.lg γ hγ) ?_,
      supports_actD SEOpD16.alloc w'.lg γ hγ, funSupports_lam r γ hγ,
      fun _ _ => agreeNom_alloc_write (sv w.lg) (sv w'.lg) hh⟩
    · rw [den_op, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      lg_simp
      rw [den_lam_apply, den_ignore, Tm.lg_pair, val_pair, Interpretation.val_lg_wk,
        Interpretation.val_lg_z, Tree.thrF_bind, Tree.bind_assoc]
      simp only [Tree.thrF_ret, Tree.ret_bind, den_lam_apply]
    · intro π hπ x
      rw [Tree.smul_bind, (model 𝔸).smul_act]
      congr 1
      · show (model 𝔸).act SEOpD16.write (π • x, π • (model 𝔸).val w'.lg γ) = _
        rw [smul_eq_of_fixes_supp fun a ha => hπ a (sv w'.lg ha)]
      · funext y
        exact Tree.smul_ret π x
  | commute f g v u e e' r hP =>
    have sa := supports_actD f v.lg γ hγ
    have sb := supports_actD g u.lg γ hγ
    obtain ⟨_, _, ⟨_, _, ha, hb, jab⟩, _, jr⟩ := state_mem_star (hP γ hq.1)
    refine ⟨(model 𝔸).ty (sigD16.etrg f) × (model 𝔸).ty (sigD16.etrg g), inferInstance,
      _, _, fun p => r.den ((γ, p.1), p.2), ?_, ?_, supports_two sa sb, supports_two' sa sb,
      funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hγ, ?_⟩
    · rw [den_op, ← bind_two]
      congr 1
      funext x
      rw [den_lam_apply, den_op, Interpretation.val_lg_wk]
      rfl
    · rw [den_op, ← bind_two']
      congr 1
      funext y
      rw [den_lam_apply, den_op, Interpretation.val_lg_wk]
      congr 1
      funext x
      rw [den_lam_apply, den_swap]
    · intro _ _
      refine agreeNom_commute ⟨f, (model 𝔸).val v.lg γ⟩ ⟨g, (model 𝔸).val u.lg γ⟩
        (f := Prod.mk) (fun _ _ _ => rfl) ?_ ?_ hh (defined_of_spec f ha) (defined_of_spec g hb) jab jr
      · rw [ActSig.supp_act]
        exact sv v.lg
      · rw [ActSig.supp_act]
        exact sv u.lg
  | flipDiscard _ => exact agreeAt_flipDiscard_runs (I := model 𝔸) _ P γ q hq.1 D hγ hp
  | flipSwap r r' => exact agreeAt_flipSwap_runs r r' P γ q hq.1 D hγ hp
  | flipAssoc r u v => exact agreeAt_flipAssoc_runs r u v P γ q hq.1 D hγ hp
  | flipCommute g u r => exact agreeAt_flipCommute_runs (I := model 𝔸) g u r P γ q hq.1 D hγ hp

end SSA.Designated.SC.Std
