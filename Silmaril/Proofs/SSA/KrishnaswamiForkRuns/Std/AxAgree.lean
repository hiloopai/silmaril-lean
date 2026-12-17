module

public import Silmaril.SSA.KrishnaswamiForkRuns.Std.AxAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/AxAgree.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std _root_.SSA.V4b3f8f5b.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}

theorem proof_agreeAtRuns_ax {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P) : SSA.SC.AgreeAtRuns s s' P := by
  refine fun γ q hq D hD hqD => ?_
  have hh : supp q.1.1 ⊆ D := supp_state_sub hqD
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ D := by
    rw [SSA.Std.supp_punit]
    exact Finset.empty_subset _
  cases h with
  | read l w r hP =>
    refine ⟨Val 𝔸, inferInstance, (model 𝔸).act SSA.Std.SEOpD16.read ((model 𝔸).val l.lg γ),
      Tree.ret ((model 𝔸).val w.lg γ), (CTm.lam r).den γ, den_op (T := thr 𝔸) (f := SSA.Std.SEOpD16.read) l r
          γ, ?_,
      supports_actD SSA.Std.SEOpD16.read l.lg γ hD,
      Machine.supports_ret_of_supp ((supp_val (I := (model 𝔸).toInterpretation) w.lg γ).trans hD),
      funSupports_lam r γ hD, fun _ _ => agreeNom_read (val_of_pt (hP γ hq)) D⟩
    rw [CTm.den_subst₁, Tree.thrF_ret, Tree.ret_bind]
    rfl
  | writeSame l w _ hP =>
    refine ⟨PUnit, inferInstance,
      (model 𝔸).act SSA.Std.SEOpD16.write ((model 𝔸).val l.lg γ, (model 𝔸).val w.lg γ), Tree.ret PUnit.unit,
      fun _ => s'.den γ, ?_, ?_, supports_writeD l.lg w.lg γ hD, Machine.supports_ret_of_supp hu,
      funSupports_const (supports_denD s' γ hD),
      fun _ _ => agreeNom_write_same (val_of_pt (hP γ hq)) D⟩
    · rw [den_op, Tm.lg_pair, val_pair]
      congr 1
      funext x
      rw [den_lam_apply, CTm.den_wk]
    · rw [Tree.thrF_ret, Tree.ret_bind]
  | writeWrite l w w' r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SSA.Std.SEOpD16.write ((model 𝔸).val l.lg γ, (model 𝔸).val w.lg γ)) fun _ =>
        (model 𝔸).act SSA.Std.SEOpD16.write ((model 𝔸).val l.lg γ, (model 𝔸).val w'.lg γ),
      (model 𝔸).act SSA.Std.SEOpD16.write ((model 𝔸).val l.lg γ, (model 𝔸).val w'.lg γ),
      fun _ => r.den γ, ?_, ?_,
      supports_bind' (supports_writeD l.lg w.lg γ hD) fun π hπ _ => supports_writeD l.lg w'.lg γ hD
          π hπ,
      supports_writeD l.lg w'.lg γ hD, funSupports_const (supports_denD r γ hD), fun t1 _ => ?_⟩
    · rw [den_op, Tm.lg_pair, val_pair, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_lam_apply, den_op, Tm.lg_pair, val_pair, Interpretation.val_lg_wk,
        Interpretation.val_lg_wk]
      congr 1
      funext y
      rw [den_lam_apply, CTm.den_wk, CTm.den_wk]
    · rw [den_op, Tm.lg_pair, val_pair]
      congr 1
      funext x
      rw [den_lam_apply, CTm.den_wk]
    · exact agreeNom_write_write (SSA.Std.write_ne_noneD16 (not_faultsNow_act_inv t1)) hh
        ((supp_val (I := (model 𝔸).toInterpretation) w'.lg γ).trans hD)
  | allocWrite w w' r =>
    have hw' : supp ((model 𝔸).val w'.lg γ) ⊆ D :=
      (supp_val (I := (model 𝔸).toInterpretation) w'.lg γ).trans hD
    refine ⟨𝔸, inferInstance,
      Tree.bind ((model 𝔸).act SSA.Std.SEOpD16.alloc ((model 𝔸).val w.lg γ)) fun x =>
        Tree.bind ((model 𝔸).act SSA.Std.SEOpD16.write (x, (model 𝔸).val w'.lg γ)) fun _ => Tree.ret x,
      (model 𝔸).act SSA.Std.SEOpD16.alloc ((model 𝔸).val w'.lg γ), (CTm.lam r).den γ, ?_,
      den_op (T := thr 𝔸) (f := SSA.Std.SEOpD16.alloc) w' r γ,
      supports_bind' (supports_actD SSA.Std.SEOpD16.alloc w.lg γ hD) fun π hπ x => ?_, supports_actD SSA.Std.SEOpD16.alloc
          w'.lg γ hD,
      funSupports_lam r γ hD,
      fun _ _ => agreeNom_alloc_write
        ((supp_val (I := (model 𝔸).toInterpretation) w.lg γ).trans hD) hw' hh⟩
    · rw [den_op, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      lg_simp; rw [den_lam_apply, den_op, Tm.lg_pair, val_pair, Interpretation.val_lg_wk,
        Interpretation.val_lg_z,
          Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext y
      rw [den_lam_apply, CTm.den_wk, Tree.thrF_ret, Tree.ret_bind, den_lam_apply]
    · rw [Tree.smul_bind, (model 𝔸).smul_act]
      congr 1
      · show (model 𝔸).act SSA.Std.SEOpD16.write (π • x, π • (model 𝔸).val w'.lg γ) = _
        rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hw' ha))]
      · funext y
        exact Tree.smul_ret π x
  | allocFree w _ =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SSA.Std.SEOpD16.alloc ((model 𝔸).val w.lg γ)) fun x =>
        (model 𝔸).act SSA.Std.SEOpD16.free x,
      Tree.ret PUnit.unit, fun _ => s'.den γ, ?_, ?_,
      supports_bind' (supports_actD SSA.Std.SEOpD16.alloc w.lg γ hD) fun π _ x => (model 𝔸).smul_act π
          SSA.Std.SEOpD16.free x,
      Machine.supports_ret_of_supp hu, funSupports_const (supports_denD s' γ hD),
      fun _ _ => agreeNom_alloc_free hh⟩
    · rw [den_op, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      lg_simp; rw [den_lam_apply, den_op, Interpretation.val_lg_z]
      congr 1
      funext y
      rw [den_lam_apply, CTm.den_wk, CTm.den_wk]
    · rw [Tree.thrF_ret, Tree.ret_bind]
  | writeFree l w r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SSA.Std.SEOpD16.write ((model 𝔸).val l.lg γ, (model 𝔸).val w.lg γ)) fun _ =>
        (model 𝔸).act SSA.Std.SEOpD16.free ((model 𝔸).val l.lg γ),
      (model 𝔸).act SSA.Std.SEOpD16.free ((model 𝔸).val l.lg γ), fun _ => r.den γ, ?_, ?_,
      supports_bind' (supports_writeD l.lg w.lg γ hD) fun π hπ _ => supports_actD SSA.Std.SEOpD16.free l.lg γ
          hD π hπ,
      supports_actD SSA.Std.SEOpD16.free l.lg γ hD, funSupports_const (supports_denD r γ hD),
      fun _ _ => agreeNom_write_free (mem_of_val l.lg γ hD)
        ((supp_val (I := (model 𝔸).toInterpretation) w.lg γ).trans hD) hh⟩
    · rw [den_op, Tm.lg_pair, val_pair, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_lam_apply, den_op, Interpretation.val_lg_wk]
      congr 1
      funext y
      rw [den_lam_apply, CTm.den_wk, CTm.den_wk]
    · rw [den_op]
      congr 1
      funext x
      rw [den_lam_apply, CTm.den_wk]
  | commute f g v u e e' r hP =>
    have sA := supports_actD f v.lg γ hD
    have sB := supports_actD g u.lg γ hD
    obtain ⟨hab, rest, ⟨h_a, h_b, ha, hb, jab⟩, -, jr⟩ := state_mem_star (hP γ hq)
    have h0 : ∀ (f : SSA.Std.SEOpD16) (a : (model 𝔸).ty (SSA.Std.sigD16.esrc f)) (b : (model 𝔸).ty ((specs 𝔸).sp f).G)
        (h : Heap 𝔸), h ∈ ((specs 𝔸).sp f).pre a b → (SSA.Std.machD16 𝔸).step ⟨f, a⟩ h ≠ none := by
      intro f a b h hpre h1
      obtain ⟨O, hO, -⟩ := specs_valid f a b h hpre emp h (join_emp h)
      exact Option.some_ne_none O (hO.symm.trans h1)
    refine ⟨(model 𝔸).ty (SSA.Std.sigD16.etrg f) × (model 𝔸).ty (SSA.Std.sigD16.etrg g), inferInstance, _, _,
      fun p => r.den (((γ, p.1), p.2) : (model 𝔸).env (SSA.Std.sigD16.etrg g :: SSA.Std.sigD16.etrg f :: Γ)), ?_, ?_,
      supports_two sA sB, supports_two' sA sB,
      funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD, fun _ _ => ?_⟩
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
    · refine agreeNom_commute ⟨f, (model 𝔸).val v.lg γ⟩ ⟨g, (model 𝔸).val u.lg γ⟩ (f := Prod.mk)
        (fun _ _ _ => rfl) ?_ ?_ hh (h0 f _ _ h_a ha) (h0 g _ _ h_b hb) jab jr
      · rw [ActSig.supp_act]
        exact (supp_val (I := (model 𝔸).toInterpretation) v.lg γ).trans hD
      · rw [ActSig.supp_act]
        exact (supp_val (I := (model 𝔸).toInterpretation) u.lg γ).trans hD
  | flipDiscard r => exact agreeAtRuns_flipDiscard (I := model 𝔸) _ P γ q hq D hD hqD
  | flipSwap r r' => exact agreeAtRuns_flipSwap r r' P γ q hq D hD hqD
  | flipAssoc r₁ r₂ r₃ => exact agreeAtRuns_flipAssoc r₁ r₂ r₃ P γ q hq D hD hqD
  | flipCommute g u r => exact agreeAtRuns_flipCommute (I := model 𝔸) g u r P γ q hq D hD hqD

end SSA.V4b3f8f5b.SC.Std
