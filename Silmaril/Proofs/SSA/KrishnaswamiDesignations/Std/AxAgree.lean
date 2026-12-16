module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.AxAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/AxAgree.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

set_option maxHeartbeats 1200000 in
theorem proof_agreeAt_ax {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P) : AgreeAt s s' P := by
  refine fun γ q hq D hD hqD => ?_
  have hh : supp q.1.1 ⊆ D := supp_state_sub hqD
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ D := by
    rw [supp_punit]
    exact Finset.empty_subset _
  cases h with
  | read l w r hP =>
    refine ⟨Val 𝔸, inferInstance, (model 𝔸).act SEOpD16.read ((model 𝔸).val l.lg γ),
      Tree.ret ((model 𝔸).val w.lg γ), (Ref.CTm.lam r).den γ, Ref.den_op (T := thr 𝔸) (f := SEOpD16.read) l r
          γ, ?_,
      supports_actD SEOpD16.read l.lg γ hD,
      Machine.supports_ret_of_supp ((Ref.supp_val (I := (model 𝔸).toInterpretation) w.lg γ).trans hD),
      Ref.funSupports_lam r γ hD, fun _ _ => agreeNom_read (val_of_pt (hP γ hq)) D⟩
    rw [Ref.CTm.den_subst₁, Tree.thrF_ret, Tree.ret_bind]
    rfl
  | writeSame l w _ hP =>
    refine ⟨PUnit, inferInstance,
      (model 𝔸).act SEOpD16.write ((model 𝔸).val l.lg γ, (model 𝔸).val w.lg γ), Tree.ret PUnit.unit,
      fun _ => s'.den γ, ?_, ?_, supports_writeD l.lg w.lg γ hD, Machine.supports_ret_of_supp hu,
      Ref.funSupports_const (I := model 𝔸) (T := thr 𝔸) (Ref.supports_denD s' γ hD),
      fun _ _ => agreeNom_write_same (val_of_pt (hP γ hq)) D⟩
    · rw [Ref.den_op, Tm.lg_pair, val_pair]
      congr 1
      funext x
      rw [Ref.den_lam_apply, Ref.CTm.den_wk]
    · rw [Tree.thrF_ret, Tree.ret_bind]
  | writeWrite l w w' r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SEOpD16.write ((model 𝔸).val l.lg γ, (model 𝔸).val w.lg γ)) fun _ =>
        (model 𝔸).act SEOpD16.write ((model 𝔸).val l.lg γ, (model 𝔸).val w'.lg γ),
      (model 𝔸).act SEOpD16.write ((model 𝔸).val l.lg γ, (model 𝔸).val w'.lg γ),
      fun _ => r.den γ, ?_, ?_,
      supports_bind' (supports_writeD l.lg w.lg γ hD) fun π hπ _ => supports_writeD l.lg w'.lg γ hD
          π hπ,
      supports_writeD l.lg w'.lg γ hD, Ref.funSupports_const (I := model 𝔸) (T := thr 𝔸) (Ref.supports_denD r γ hD), fun t1 _ => ?_⟩
    · rw [Ref.den_op, Tm.lg_pair, val_pair, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [Ref.den_lam_apply, Ref.den_op, Tm.lg_pair, val_pair, Interpretation.val_lg_wk,
        Interpretation.val_lg_wk]
      congr 1
      funext y
      rw [Ref.den_lam_apply, Ref.CTm.den_wk, Ref.CTm.den_wk]
    · rw [Ref.den_op, Tm.lg_pair, val_pair]
      congr 1
      funext x
      rw [Ref.den_lam_apply, Ref.CTm.den_wk]
    · exact agreeNom_write_write (write_ne_noneD16 (safeRet_act_inv t1)) hh
        ((Ref.supp_val (I := (model 𝔸).toInterpretation) w'.lg γ).trans hD)
  | allocWrite w w' r =>
    have hw' : supp ((model 𝔸).val w'.lg γ) ⊆ D :=
      (Ref.supp_val (I := (model 𝔸).toInterpretation) w'.lg γ).trans hD
    refine ⟨𝔸, inferInstance,
      Tree.bind ((model 𝔸).act SEOpD16.alloc ((model 𝔸).val w.lg γ)) fun x =>
        Tree.bind ((model 𝔸).act SEOpD16.write (x, (model 𝔸).val w'.lg γ)) fun _ => Tree.ret x,
      (model 𝔸).act SEOpD16.alloc ((model 𝔸).val w'.lg γ), (Ref.CTm.lam r).den γ, ?_,
      Ref.den_op (T := thr 𝔸) (f := SEOpD16.alloc) w' r γ,
      supports_bind' (supports_actD SEOpD16.alloc w.lg γ hD) fun π hπ x => ?_, supports_actD SEOpD16.alloc
          w'.lg γ hD,
      Ref.funSupports_lam r γ hD,
      fun _ _ => agreeNom_alloc_write
        ((Ref.supp_val (I := (model 𝔸).toInterpretation) w.lg γ).trans hD) hw' hh⟩
    · rw [Ref.den_op, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      lg_simp; rw [Ref.den_lam_apply, Ref.den_op, Tm.lg_pair, val_pair, Interpretation.val_lg_wk,
        Interpretation.val_lg_z,
          Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext y
      rw [Ref.den_lam_apply, Ref.CTm.den_wk, Tree.thrF_ret, Tree.ret_bind, Ref.den_lam_apply]
    · rw [Tree.smul_bind, (model 𝔸).smul_act]
      congr 1
      · show (model 𝔸).act SEOpD16.write (π • x, π • (model 𝔸).val w'.lg γ) = _
        rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hw' ha))]
      · funext y
        exact Tree.smul_ret π x
  | allocFree w _ =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SEOpD16.alloc ((model 𝔸).val w.lg γ)) fun x =>
        (model 𝔸).act SEOpD16.free x,
      Tree.ret PUnit.unit, fun _ => s'.den γ, ?_, ?_,
      supports_bind' (supports_actD SEOpD16.alloc w.lg γ hD) fun π _ x => (model 𝔸).smul_act π
          SEOpD16.free x,
      Machine.supports_ret_of_supp hu, Ref.funSupports_const (I := model 𝔸) (T := thr 𝔸) (Ref.supports_denD s' γ hD),
      fun _ _ => agreeNom_alloc_free hh⟩
    · rw [Ref.den_op, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      lg_simp; rw [Ref.den_lam_apply, Ref.den_op, Interpretation.val_lg_z]
      congr 1
      funext y
      rw [Ref.den_lam_apply, Ref.CTm.den_wk, Ref.CTm.den_wk]
    · rw [Tree.thrF_ret, Tree.ret_bind]
  | writeFree l w r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SEOpD16.write ((model 𝔸).val l.lg γ, (model 𝔸).val w.lg γ)) fun _ =>
        (model 𝔸).act SEOpD16.free ((model 𝔸).val l.lg γ),
      (model 𝔸).act SEOpD16.free ((model 𝔸).val l.lg γ), fun _ => r.den γ, ?_, ?_,
      supports_bind' (supports_writeD l.lg w.lg γ hD) fun π hπ _ => supports_actD SEOpD16.free l.lg γ
          hD π hπ,
      supports_actD SEOpD16.free l.lg γ hD, Ref.funSupports_const (I := model 𝔸) (T := thr 𝔸) (Ref.supports_denD r γ hD),
      fun _ _ => agreeNom_write_free (mem_of_val l.lg γ hD)
        ((Ref.supp_val (I := (model 𝔸).toInterpretation) w.lg γ).trans hD) hh⟩
    · rw [Ref.den_op, Tm.lg_pair, val_pair, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [Ref.den_lam_apply, Ref.den_op, Interpretation.val_lg_wk]
      congr 1
      funext y
      rw [Ref.den_lam_apply, Ref.CTm.den_wk, Ref.CTm.den_wk]
    · rw [Ref.den_op]
      congr 1
      funext x
      rw [Ref.den_lam_apply, Ref.CTm.den_wk]
  | commute f g v u e e' r hP =>
    have sA := supports_actD f v.lg γ hD
    have sB := supports_actD g u.lg γ hD
    obtain ⟨hab, rest, ⟨h_a, h_b, ha, hb, jab⟩, -, jr⟩ := state_mem_star (hP γ hq)
    have h0 : ∀ (f : SEOpD16) (a : (model 𝔸).ty (sigD16.esrc f)) (b : (model 𝔸).ty ((specs 𝔸).sp f).G)
        (h : Heap 𝔸), h ∈ ((specs 𝔸).sp f).pre a b → (machD16 𝔸).step ⟨f, a⟩ h ≠ none := by
      intro f a b h hpre h1
      obtain ⟨O, hO, -⟩ := specs_valid f a b h hpre emp h (join_emp h)
      exact Option.some_ne_none O (hO.symm.trans h1)
    refine ⟨(model 𝔸).ty (sigD16.etrg f) × (model 𝔸).ty (sigD16.etrg g), inferInstance, _, _,
      fun p => r.den (((γ, p.1), p.2) : (model 𝔸).env (sigD16.etrg g :: sigD16.etrg f :: Γ)), ?_, ?_,
      Ref.supports_two sA sB, Ref.supports_two' sA sB,
      Ref.funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD, fun _ _ => ?_⟩
    · rw [Ref.den_op, ← Ref.bind_two]
      congr 1
      funext x
      rw [Ref.den_lam_apply, Ref.den_op, Interpretation.val_lg_wk]
      rfl
    · rw [Ref.den_op, ← Ref.bind_two']
      congr 1
      funext y
      rw [Ref.den_lam_apply, Ref.den_op, Interpretation.val_lg_wk]
      congr 1
      funext x
      rw [Ref.den_lam_apply, Ref.den_swap]
    · refine agreeNom_commute ⟨f, (model 𝔸).val v.lg γ⟩ ⟨g, (model 𝔸).val u.lg γ⟩ (f := Prod.mk)
        (fun _ _ _ => rfl) ?_ ?_ hh (h0 f _ _ h_a ha) (h0 g _ _ h_b hb) jab jr
      · rw [ActSig.supp_act]
        exact (Ref.supp_val (I := (model 𝔸).toInterpretation) v.lg γ).trans hD
      · rw [ActSig.supp_act]
        exact (Ref.supp_val (I := (model 𝔸).toInterpretation) u.lg γ).trans hD
  | flipDiscard r => exact agreeAt_flipDiscard (I := model 𝔸) _ P γ q hq D hD hqD
  | flipSwap r r' => exact agreeAt_flipSwap r r' P γ q hq D hD hqD
  | flipAssoc r₁ r₂ r₃ => exact agreeAt_flipAssoc r₁ r₂ r₃ P γ q hq D hD hqD
  | flipCommute g u r => exact agreeAt_flipCommute (I := model 𝔸) g u r P γ q hq D hD hqD

end SC.Std

end SSA.Designated
