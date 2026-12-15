module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/AxAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ : Ctx sig} {k : sig.LTy}

theorem proof_fam_ptAny_wk' {A : sig.Ty} (l : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ)
    (a : (model 𝔸).ty A) :
    ((ptAny (𝔸 := 𝔸) (l.wk (B := A))).wk (A := .unit)).fam ((γ, a) : (model 𝔸).env (A :: Γ)) =
      ptAnyF ((model 𝔸).val l γ) := by
  ext u h
  show (∃ v, h = Heap.single ((model 𝔸).val l.wk ((γ, a) : (model 𝔸).env (A :: Γ))) v) ↔
    ∃ v, h = Heap.single ((model 𝔸).val l γ) v
  rw [val_wk']

theorem proof_fam_pt_val (l : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ) :
    (pt (𝔸 := 𝔸) (l.wk (B := (.base SBase.val : sig.Ty))) (.var .z)).fam γ = ptValF ((model 𝔸).val l γ) := by
  ext x h
  show h = Heap.single ((model 𝔸).val l.wk ((γ, x) : (model 𝔸).env (.base .val :: Γ)))
    ((model 𝔸).val (.var .z) ((γ, x) : (model 𝔸).env (.base .val :: Γ))) ↔
      h = Heap.single ((model 𝔸).val l γ) x
  rw [val_wk', val_var_z]

theorem proof_fam_pt_new (w : Tm sig .pure Γ (.base .val)) (γ : (model 𝔸).env Γ) (x : 𝔸) :
    ((pt (𝔸 := 𝔸) (.var .z) (w.wk (B := (.base SBase.loc : sig.Ty)))).wk (A := .unit)).fam
      ((γ, x) : (model 𝔸).env (.base .loc :: Γ)) = ptF x ((model 𝔸).val w γ) := by
  ext u h
  show h = Heap.single ((model 𝔸).val (.var .z) ((γ, x) : (model 𝔸).env (.base .loc :: Γ)))
    ((model 𝔸).val w.wk ((γ, x) : (model 𝔸).env (.base .loc :: Γ))) ↔
      h = Heap.single x ((model 𝔸).val w γ)
  rw [val_wk', val_var_z]

theorem proof_supports_bind' {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
    {t : (model 𝔸).T X} {κ : X → (model 𝔸).T Y} (ht : Supports (↑D : Set 𝔸) t)
    (hκ : FunSupports (↑D : Set 𝔸) κ) : Supports (↑D : Set 𝔸) (Tree.bind t κ) := by
  have h := Tree.supports_bind ht hκ
  rwa [Set.union_self] at h

theorem proof_supports_actD (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (γ : (model 𝔸).env Γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) ((model 𝔸).act f ((model 𝔸).val v γ)) :=
  (supports_act (I := model 𝔸) v γ).mono (Finset.coe_subset.2 hD)

theorem proof_supports_writeD (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
    (γ : (model 𝔸).env Γ) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸)
      ((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val w γ)) := by
  have h := proof_supports_actD SEOp.write (.pair l w) γ hD
  rwa [val_pair] at h

theorem proof_supports_havocD (l : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) ((model 𝔸).havocT (ptAnyF ((model 𝔸).val l γ))) :=
  (supports_havocT (ptAny l) γ).mono (Finset.coe_subset.2 hD)

theorem proof_mem_of_val (l : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : (model 𝔸).val l γ ∈ D := by
  have h := (supp_val (I := model 𝔸) l γ).trans hD
  rw [supp_name] at h
  exact Finset.singleton_subset_iff.1 h

theorem proof_funSupports_const {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
    {t : (thr 𝔸).Tr Y} (ht : Supports (↑D : Set 𝔸) t) :
    FunSupports (↑D : Set 𝔸) fun _ : X => t :=
  fun π hπ _ => ht π hπ

theorem proof_supports_denD (r : CTm (thr 𝔸) Γ k .reg) (γ : (model 𝔸).env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : Supports (↑D : Set 𝔸) (r.den γ) :=
  (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)

theorem proof_agreeAt_ax {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P) : AgreeAt s s' P := by
  refine fun γ q hq D hD hqD => ?_
  have hh : supp q.1.1 ⊆ D := supp_state_sub hqD
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ D := by
    rw [supp_punit]
    exact Finset.empty_subset _
  cases h with
  | read l w r hP =>
    refine ⟨Val 𝔸, inferInstance, (model 𝔸).act SEOp.read ((model 𝔸).val l γ),
      Tree.ret ((model 𝔸).val w γ), (CTm.lam r).den γ, den_op (T := thr 𝔸) (f := SEOp.read) l r γ, ?_,
      proof_supports_actD SEOp.read l γ hD,
      Machine.supports_ret_of_supp ((supp_val (I := model 𝔸) w γ).trans hD),
      funSupports_lam r γ hD, fun _ _ => agreeNom_read (val_of_pt (hP γ hq)) D⟩
    rw [CTm.den_subst₁, Tree.thrF_ret, Tree.ret_bind]
    rfl
  | writeSame l w _ hP =>
    refine ⟨PUnit, inferInstance,
      (model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val w γ), Tree.ret PUnit.unit,
      fun _ => s'.den γ, ?_, ?_, proof_supports_writeD l w γ hD, Machine.supports_ret_of_supp hu,
      proof_funSupports_const (proof_supports_denD s' γ hD),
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
      proof_supports_bind' (proof_supports_writeD l w γ hD) fun π hπ _ => proof_supports_writeD l w' γ hD π hπ,
      proof_supports_writeD l w' γ hD, proof_funSupports_const (proof_supports_denD r γ hD), fun t1 _ => ?_⟩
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
    · exact agreeNom_write_write (write_ne_none (safeRet_act_inv t1)) hh
        ((supp_val (I := model 𝔸) w' γ).trans hD)
  | allocWrite w w' r =>
    have hw' : supp ((model 𝔸).val w' γ) ⊆ D := (supp_val (I := model 𝔸) w' γ).trans hD
    refine ⟨𝔸, inferInstance,
      Tree.bind ((model 𝔸).act SEOp.alloc ((model 𝔸).val w γ)) fun x =>
        Tree.bind ((model 𝔸).act SEOp.write (x, (model 𝔸).val w' γ)) fun _ => Tree.ret x,
      (model 𝔸).act SEOp.alloc ((model 𝔸).val w' γ), (CTm.lam r).den γ, ?_,
      den_op (T := thr 𝔸) (f := SEOp.alloc) w' r γ,
      proof_supports_bind' (proof_supports_actD SEOp.alloc w γ hD) fun π hπ x => ?_, proof_supports_actD SEOp.alloc w' γ hD,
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
      proof_supports_bind' (proof_supports_actD SEOp.alloc w γ hD) fun π _ x => (model 𝔸).smul_act π SEOp.free x,
      Machine.supports_ret_of_supp hu, proof_funSupports_const (proof_supports_denD s' γ hD),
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
      proof_supports_bind' (proof_supports_writeD l w γ hD) fun π hπ _ => proof_supports_actD SEOp.free l γ hD π hπ,
      proof_supports_actD SEOp.free l γ hD, proof_funSupports_const (proof_supports_denD r γ hD),
      fun _ _ => agreeNom_write_free (proof_mem_of_val l γ hD)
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
    have sA := proof_supports_actD f v γ hD
    have sB := proof_supports_actD g u γ hD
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
      (CTm.lam r).den γ, den_op (T := thr 𝔸) (f := SEOp.alloc) w r γ, ?_, proof_supports_actD SEOp.alloc w γ hD,
      proof_supports_bind' (supports_new D) fun π hπ x => ?_, funSupports_lam r γ hD,
      fun _ _ => agreeNom_alloc_new hw hh⟩
    · rw [den_new, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_inhale, proof_fam_pt_new, Tree.thrF_bind, Tree.bind_assoc]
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
      den_exhale _ r γ, proof_supports_actD SEOp.free l γ hD,
      (supports_exhale (ptAny l).wk γ).mono (Finset.coe_subset.2 hD), funSupports_lam r γ hD,
      fun _ _ => agreeNom_free_exhale _ D _⟩
  | readObserve l r =>
    refine ⟨Val 𝔸, inferInstance, (model 𝔸).act SEOp.read ((model 𝔸).val l γ),
      (model 𝔸).observe (.base .val) (ptValF ((model 𝔸).val l γ)), (CTm.lam r).den γ,
      den_op (T := thr 𝔸) (f := SEOp.read) l r γ, ?_, proof_supports_actD SEOp.read l γ hD, ?_, funSupports_lam r γ hD,
      fun _ _ => agreeNom_read_observe _ D _⟩
    · rw [den_observe, proof_fam_pt_val]
    · have h := (supports_observe (pt (𝔸 := 𝔸) (l.wk (B := (.base SBase.val : sig.Ty))) (.var .z)) γ).mono
        (Finset.coe_subset.2 hD)
      rwa [proof_fam_pt_val] at h
  | writeHavoc l w r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val w γ)) fun _ =>
        (model 𝔸).havocT (ptAnyF ((model 𝔸).val l γ)),
      (model 𝔸).havocT (ptAnyF ((model 𝔸).val l γ)), fun _ => r.den γ, ?_, den_havoc _ r γ,
      proof_supports_bind' (proof_supports_writeD l w γ hD) fun π hπ _ => proof_supports_havocD l γ hD π hπ,
      proof_supports_havocD l γ hD, proof_funSupports_const (proof_supports_denD r γ hD),
      fun _ _ => agreeNom_write_havoc (proof_mem_of_val l γ hD)
        ((supp_val (I := model 𝔸) w γ).trans hD) hh⟩
    rw [den_op, val_pair, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [den_lam_apply, den_havoc, proof_fam_ptAny_wk']
    congr 1
    funext y
    rw [CTm.den_wk]
  | havocFree l r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((model 𝔸).havocT (ptAnyF ((model 𝔸).val l γ))) fun _ =>
        (model 𝔸).act SEOp.free ((model 𝔸).val l γ),
      (model 𝔸).act SEOp.free ((model 𝔸).val l γ), fun _ => r.den γ, ?_, ?_,
      proof_supports_bind' (proof_supports_havocD l γ hD) fun π hπ _ => proof_supports_actD SEOp.free l γ hD π hπ,
      proof_supports_actD SEOp.free l γ hD, proof_funSupports_const (proof_supports_denD r γ hD),
      fun _ _ => agreeNom_havoc_free (proof_mem_of_val l γ hD) hh⟩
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
