module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.LawAgree.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Equal.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/AxAgree.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ : Ctx sig} {k : sig.LTy}

theorem proof_agreeAt_axRev {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P) : AgreeAtRev s s' P := by
  refine fun γ q hq D hD hqD => ?_
  have hh : supp q.1.1 ⊆ D := supp_state_sub hqD
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ D := by
    rw [supp_punit]
    exact Finset.empty_subset _
  cases h with
  | read l w r hP =>
    refine ⟨Val 𝔸, inferInstance, (model 𝔸).act SEOp.read ((model 𝔸).val l γ),
      Tree.ret ((model 𝔸).val w γ), (CTm.lam r).den γ, den_op (T := thr 𝔸) (f := SEOp.read) l r γ, ?_,
      supports_actD SEOp.read l γ hD,
      Machine.supports_ret_of_supp ((supp_val (I := model 𝔸) w γ).trans hD),
      funSupports_lam r γ hD, fun _ _ => agreeNom_read (val_of_pt (hP γ hq)) D⟩
    rw [CTm.den_subst₁, Tree.thrF_ret, Tree.ret_bind]
    rfl
  | writeSame l w _ hP =>
    refine ⟨PUnit, inferInstance,
      (model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val w γ), Tree.ret PUnit.unit,
      fun _ => s'.den γ, ?_, ?_, supports_writeD l w γ hD, Machine.supports_ret_of_supp hu,
      funSupports_const (supports_denD s' γ hD),
      fun _ _ => agreeNom_write_same (val_of_pt (hP γ hq)) D⟩
    · rw [den_op, val_pair]
      congr 1
      funext x
      rw [den_lam_apply, CTm.den_wk]
    · rw [Tree.thrF_ret, Tree.ret_bind]
  | writeWrite l w w' r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val w γ)) fun _ =>
        (model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val w' γ),
      (model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val w' γ),
      fun _ => r.den γ, ?_, ?_,
      supports_bind' (supports_writeD l w γ hD) fun π hπ _ => supports_writeD l w' γ hD π hπ,
      supports_writeD l w' γ hD, funSupports_const (supports_denD r γ hD), fun t1 _ => ?_⟩
    · rw [den_op, val_pair, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_lam_apply, den_op, val_pair, val_wk', val_wk']
      congr 1
      funext y
      rw [den_lam_apply, CTm.den_wk, CTm.den_wk]
    · rw [den_op, val_pair]
      congr 1
      funext x
      rw [den_lam_apply, CTm.den_wk]
    · exact agreeNom_write_write (write_ne_none (safeRet_act_invRev t1)) hh
        ((supp_val (I := model 𝔸) w' γ).trans hD)
  | allocWrite w w' r =>
    have hw' : supp ((model 𝔸).val w' γ) ⊆ D := (supp_val (I := model 𝔸) w' γ).trans hD
    refine ⟨𝔸, inferInstance,
      Tree.bind ((model 𝔸).act SEOp.alloc ((model 𝔸).val w γ)) fun x =>
        Tree.bind ((model 𝔸).act SEOp.write (x, (model 𝔸).val w' γ)) fun _ => Tree.ret x,
      (model 𝔸).act SEOp.alloc ((model 𝔸).val w' γ), (CTm.lam r).den γ, ?_,
      den_op (T := thr 𝔸) (f := SEOp.alloc) w' r γ,
      supports_bind' (supports_actD SEOp.alloc w γ hD) fun π hπ x => ?_, supports_actD SEOp.alloc w' γ hD,
      funSupports_lam r γ hD,
      fun _ _ => agreeNom_alloc_write ((supp_val (I := model 𝔸) w γ).trans hD) hw' hh⟩
    · rw [den_op, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_lam_apply, den_op, val_pair, val_wk', val_var_z, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext y
      rw [den_lam_apply, CTm.den_wk, Tree.thrF_ret, Tree.ret_bind, den_lam_apply]
    · rw [Tree.smul_bind, (model 𝔸).smul_act]
      congr 1
      · show (model 𝔸).act SEOp.write (π • x, π • (model 𝔸).val w' γ) = _
        rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hw' ha))]
      · funext y
        exact Tree.smul_ret π x
  | allocFree w _ =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SEOp.alloc ((model 𝔸).val w γ)) fun x =>
        (model 𝔸).act SEOp.free x,
      Tree.ret PUnit.unit, fun _ => s'.den γ, ?_, ?_,
      supports_bind' (supports_actD SEOp.alloc w γ hD) fun π _ x => (model 𝔸).smul_act π SEOp.free x,
      Machine.supports_ret_of_supp hu, funSupports_const (supports_denD s' γ hD),
      fun _ _ => agreeNom_alloc_free hh⟩
    · rw [den_op, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_lam_apply, den_op, val_var_z]
      congr 1
      funext y
      rw [den_lam_apply, CTm.den_wk, CTm.den_wk]
    · rw [Tree.thrF_ret, Tree.ret_bind]
  | writeFree l w r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val w γ)) fun _ =>
        (model 𝔸).act SEOp.free ((model 𝔸).val l γ),
      (model 𝔸).act SEOp.free ((model 𝔸).val l γ), fun _ => r.den γ, ?_, ?_,
      supports_bind' (supports_writeD l w γ hD) fun π hπ _ => supports_actD SEOp.free l γ hD π hπ,
      supports_actD SEOp.free l γ hD, funSupports_const (supports_denD r γ hD),
      fun _ _ => agreeNom_write_free (mem_of_val l γ hD)
        ((supp_val (I := model 𝔸) w γ).trans hD) hh⟩
    · rw [den_op, val_pair, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_lam_apply, den_op, val_wk']
      congr 1
      funext y
      rw [den_lam_apply, CTm.den_wk, CTm.den_wk]
    · rw [den_op]
      congr 1
      funext x
      rw [den_lam_apply, CTm.den_wk]
  | commute f g v u e e' r hP =>
    have sA := supports_actD f v γ hD
    have sB := supports_actD g u γ hD
    obtain ⟨hab, rest, ⟨h_a, h_b, ha, hb, jab⟩, -, jr⟩ := state_mem_star (hP γ hq)
    have h0 : ∀ (f : SEOp) (a : (model 𝔸).ty (sig.esrc f)) (b : (model 𝔸).ty ((specs 𝔸).sp f).G)
        (h : Heap 𝔸), h ∈ ((specs 𝔸).sp f).pre a b → (mach 𝔸).step ⟨f, a⟩ h ≠ none := by
      intro f a b h hpre h1
      obtain ⟨O, hO, -⟩ := specs_valid f a b h hpre emp h (join_emp h)
      exact Option.some_ne_none O (hO.symm.trans h1)
    refine ⟨(model 𝔸).ty (sig.etrg f) × (model 𝔸).ty (sig.etrg g), inferInstance, _, _,
      fun p => r.den (((γ, p.1), p.2) : (model 𝔸).env (sig.etrg g :: sig.etrg f :: Γ)), ?_, ?_,
      supports_two sA sB, supports_two' sA sB,
      funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD, fun _ _ => ?_⟩
    · rw [den_op, ← bind_two]
      congr 1
      funext x
      rw [den_lam_apply, den_op, val_wk']
      rfl
    · rw [den_op, ← bind_two']
      congr 1
      funext y
      rw [den_lam_apply, den_op, val_wk']
      congr 1
      funext x
      rw [den_lam_apply, den_swap]
    · refine agreeNom_commute ⟨f, (model 𝔸).val v γ⟩ ⟨g, (model 𝔸).val u γ⟩ (f := Prod.mk)
        (fun _ _ _ => rfl) ?_ ?_ hh (h0 f _ _ h_a ha) (h0 g _ _ h_b hb) jab jr
      · rw [ActSig.supp_act]
        exact (supp_val (I := model 𝔸) v γ).trans hD
      · rw [ActSig.supp_act]
        exact (supp_val (I := model 𝔸) u γ).trans hD
  | allocNew w r =>
    have hw : supp ((model 𝔸).val w γ) ⊆ D := (supp_val (I := model 𝔸) w γ).trans hD
    refine ⟨𝔸, inferInstance, (model 𝔸).act SEOp.alloc ((model 𝔸).val w γ),
      Tree.bind (model 𝔸).new fun x =>
        Tree.bind ((model 𝔸).inhale .unit (ptF x ((model 𝔸).val w γ))) fun _ => Tree.ret x,
      (CTm.lam r).den γ, den_op (T := thr 𝔸) (f := SEOp.alloc) w r γ, ?_, supports_actD SEOp.alloc w γ hD,
      supports_bind' (supports_new D) fun π hπ x => ?_, funSupports_lam r γ hD,
      fun _ _ => agreeNom_alloc_new hw hh⟩
    · rw [den_new, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_inhale, fam_pt_new, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext y
      rw [den_lam_apply, CTm.den_wk, Tree.thrF_ret, Tree.ret_bind, den_lam_apply]
    · rw [Tree.smul_bind, (model 𝔸).smul_inhale, smul_ptF,
        smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hw ha))]
      congr 1
      funext y
      exact Tree.smul_ret π x
  | freeExhale l r =>
    exact ⟨PUnit, inferInstance, (model 𝔸).act SEOp.free ((model 𝔸).val l γ),
      (model 𝔸).exhale .unit (ptAnyF ((model 𝔸).val l γ)), (CTm.lam r).den γ,
      den_op (T := thr 𝔸) (f := SEOp.free) l r γ,
      den_exhale _ r γ, supports_actD SEOp.free l γ hD,
      (supports_exhale (ptAny l).wk γ).mono (Finset.coe_subset.2 hD), funSupports_lam r γ hD,
      fun _ _ => agreeNom_free_exhale _ D _⟩
  | readObserve l r =>
    refine ⟨Val 𝔸, inferInstance, (model 𝔸).act SEOp.read ((model 𝔸).val l γ),
      (model 𝔸).observe (.base .val) (ptValF ((model 𝔸).val l γ)), (CTm.lam r).den γ,
      den_op (T := thr 𝔸) (f := SEOp.read) l r γ, ?_, supports_actD SEOp.read l γ hD, ?_, funSupports_lam r γ hD,
      fun _ _ => agreeNom_read_observe _ D _⟩
    · rw [den_observe, fam_pt_val]
    · have h := (supports_observe (pt (𝔸 := 𝔸) (l.wk (B := (.base SBase.val : sig.Ty))) (.var .z)) γ).mono
        (Finset.coe_subset.2 hD)
      rwa [fam_pt_val] at h
  | writeHavoc l w r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val w γ)) fun _ =>
        (model 𝔸).havocT (ptAnyF ((model 𝔸).val l γ)),
      (model 𝔸).havocT (ptAnyF ((model 𝔸).val l γ)), fun _ => r.den γ, ?_, den_havoc _ r γ,
      supports_bind' (supports_writeD l w γ hD) fun π hπ _ => supports_havocD l γ hD π hπ,
      supports_havocD l γ hD, funSupports_const (supports_denD r γ hD),
      fun _ _ => agreeNom_write_havoc (mem_of_val l γ hD)
        ((supp_val (I := model 𝔸) w γ).trans hD) hh⟩
    rw [den_op, val_pair, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [den_lam_apply, den_havoc, fam_ptAny_wk']
    congr 1
    funext y
    rw [CTm.den_wk]
  | havocFree l r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).havocT (ptAnyF ((model 𝔸).val l γ))) fun _ =>
        (model 𝔸).act SEOp.free ((model 𝔸).val l γ),
      (model 𝔸).act SEOp.free ((model 𝔸).val l γ), fun _ => r.den γ, ?_, ?_,
      supports_bind' (supports_havocD l γ hD) fun π hπ _ => supports_actD SEOp.free l γ hD π hπ,
      supports_actD SEOp.free l γ hD, funSupports_const (supports_denD r γ hD),
      fun _ _ => agreeNom_havoc_free (mem_of_val l γ hD) hh⟩
    · rw [den_havoc, den_op, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      congr 1
      funext y
      rw [den_lam_apply, CTm.den_wk]
    · rw [den_op]
      congr 1
      funext x
      rw [den_lam_apply, CTm.den_wk]

end Std

end SSA
