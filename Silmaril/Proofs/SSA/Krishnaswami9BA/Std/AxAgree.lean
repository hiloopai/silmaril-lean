module

public import Silmaril.SSA.Krishnaswami9BA.Std.AxAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/AxAgree.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

theorem proof_agreeAt_ax9BA {L : LTyRD16 (thrD16 𝔸).parts Γ k} {s s' : CTm9BA (thrD16 𝔸) Γ ξ k .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} (h : ax9BA 𝔸 L s s' P) : AgreeAt9BA s s' P := by
  refine fun γ q hq D hD hqD => ?_
  have hh : supp q.1.1 ⊆ D := supp_state_subD16 hqD
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ D := by
    rw [supp_punit]
    exact Finset.empty_subset _
  cases h with
  | read l w r hP =>
    refine ⟨Val 𝔸, inferInstance, (modelD16 𝔸).act SEOpD16.read ((modelD16 𝔸).val l.lg γ),
      Tree.ret ((modelD16 𝔸).val w.lg γ), (CTm9BA.lam r).den γ, den_op9BA (T := thrD16 𝔸) (f := SEOpD16.read) l r
          γ, ?_,
      supports_actDD16 SEOpD16.read l.lg γ hD,
      Machine.supports_ret_of_supp ((supp_valD16 (I := modelD16 𝔸) w.lg γ).trans hD),
      funSupports_lam9BA r γ hD, fun _ _ => agreeNom_readD16 (val_of_ptD16 (hP γ hq)) D⟩
    rw [CTm9BA.den_subst₁, Tree.thrF_ret, Tree.ret_bind]
    rfl
  | writeSame l w _ hP =>
    refine ⟨PUnit, inferInstance,
      (modelD16 𝔸).act SEOpD16.write ((modelD16 𝔸).val l.lg γ, (modelD16 𝔸).val w.lg γ), Tree.ret PUnit.unit,
      fun _ => s'.den γ, ?_, ?_, supports_writeDD16 l.lg w.lg γ hD, Machine.supports_ret_of_supp hu,
      Ref.funSupports_const (Ref.supports_denD9BA s' γ hD),
      fun _ _ => agreeNom_write_sameD16 (val_of_ptD16 (hP γ hq)) D⟩
    · rw [den_op9BA, Tm.lg_pair, val_pairD16]
      congr 1
      funext x
      rw [den_lam_apply9BA, CTm9BA.den_wk]
    · rw [Tree.thrF_ret, Tree.ret_bind]
  | writeWrite l w w' r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((modelD16 𝔸).act SEOpD16.write ((modelD16 𝔸).val l.lg γ, (modelD16 𝔸).val w.lg γ)) fun _ =>
        (modelD16 𝔸).act SEOpD16.write ((modelD16 𝔸).val l.lg γ, (modelD16 𝔸).val w'.lg γ),
      (modelD16 𝔸).act SEOpD16.write ((modelD16 𝔸).val l.lg γ, (modelD16 𝔸).val w'.lg γ),
      fun _ => r.den γ, ?_, ?_,
      supports_bind'D16 (supports_writeDD16 l.lg w.lg γ hD) fun π hπ _ => supports_writeDD16 l.lg w'.lg γ hD
          π hπ,
      supports_writeDD16 l.lg w'.lg γ hD, Ref.funSupports_const (Ref.supports_denD9BA r γ hD), fun t1 _ => ?_⟩
    · rw [den_op9BA, Tm.lg_pair, val_pairD16, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_lam_apply9BA, den_op9BA, Tm.lg_pair, val_pairD16, ModelD16.val_lg_wk, ModelD16.val_lg_wk]
      congr 1
      funext y
      rw [den_lam_apply9BA, CTm9BA.den_wk, CTm9BA.den_wk]
    · rw [den_op9BA, Tm.lg_pair, val_pairD16]
      congr 1
      funext x
      rw [den_lam_apply9BA, CTm9BA.den_wk]
    · exact agreeNom_write_writeD16 (write_ne_noneD16 (safeRet_act_invD16 t1)) hh
        ((supp_valD16 (I := modelD16 𝔸) w'.lg γ).trans hD)
  | allocWrite w w' r =>
    have hw' : supp ((modelD16 𝔸).val w'.lg γ) ⊆ D := (supp_valD16 (I := modelD16 𝔸) w'.lg γ).trans hD
    refine ⟨𝔸, inferInstance,
      Tree.bind ((modelD16 𝔸).act SEOpD16.alloc ((modelD16 𝔸).val w.lg γ)) fun x =>
        Tree.bind ((modelD16 𝔸).act SEOpD16.write (x, (modelD16 𝔸).val w'.lg γ)) fun _ => Tree.ret x,
      (modelD16 𝔸).act SEOpD16.alloc ((modelD16 𝔸).val w'.lg γ), (CTm9BA.lam r).den γ, ?_,
      den_op9BA (T := thrD16 𝔸) (f := SEOpD16.alloc) w' r γ,
      supports_bind'D16 (supports_actDD16 SEOpD16.alloc w.lg γ hD) fun π hπ x => ?_, supports_actDD16 SEOpD16.alloc
          w'.lg γ hD,
      funSupports_lam9BA r γ hD,
      fun _ _ => agreeNom_alloc_writeD16 ((supp_valD16 (I := modelD16 𝔸) w.lg γ).trans hD) hw' hh⟩
    · rw [den_op9BA, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      lg_simp; rw [den_lam_apply9BA, den_op9BA, Tm.lg_pair, val_pairD16, ModelD16.val_lg_wk, ModelD16.val_lg_z,
          Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext y
      rw [den_lam_apply9BA, CTm9BA.den_wk, Tree.thrF_ret, Tree.ret_bind, den_lam_apply9BA]
    · rw [Tree.smul_bind, (modelD16 𝔸).smul_act]
      congr 1
      · show (modelD16 𝔸).act SEOpD16.write (π • x, π • (modelD16 𝔸).val w'.lg γ) = _
        rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hw' ha))]
      · funext y
        exact Tree.smul_ret π x
  | allocFree w _ =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((modelD16 𝔸).act SEOpD16.alloc ((modelD16 𝔸).val w.lg γ)) fun x =>
        (modelD16 𝔸).act SEOpD16.free x,
      Tree.ret PUnit.unit, fun _ => s'.den γ, ?_, ?_,
      supports_bind'D16 (supports_actDD16 SEOpD16.alloc w.lg γ hD) fun π _ x => (modelD16 𝔸).smul_act π
          SEOpD16.free x,
      Machine.supports_ret_of_supp hu, Ref.funSupports_const (Ref.supports_denD9BA s' γ hD),
      fun _ _ => agreeNom_alloc_freeD16 hh⟩
    · rw [den_op9BA, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      lg_simp; rw [den_lam_apply9BA, den_op9BA, ModelD16.val_lg_z]
      congr 1
      funext y
      rw [den_lam_apply9BA, CTm9BA.den_wk, CTm9BA.den_wk]
    · rw [Tree.thrF_ret, Tree.ret_bind]
  | writeFree l w r =>
    refine ⟨PUnit, inferInstance,
      Tree.bind ((modelD16 𝔸).act SEOpD16.write ((modelD16 𝔸).val l.lg γ, (modelD16 𝔸).val w.lg γ)) fun _ =>
        (modelD16 𝔸).act SEOpD16.free ((modelD16 𝔸).val l.lg γ),
      (modelD16 𝔸).act SEOpD16.free ((modelD16 𝔸).val l.lg γ), fun _ => r.den γ, ?_, ?_,
      supports_bind'D16 (supports_writeDD16 l.lg w.lg γ hD) fun π hπ _ => supports_actDD16 SEOpD16.free l.lg γ
          hD π hπ,
      supports_actDD16 SEOpD16.free l.lg γ hD, Ref.funSupports_const (Ref.supports_denD9BA r γ hD),
      fun _ _ => agreeNom_write_freeD16 (mem_of_valD16 l.lg γ hD)
        ((supp_valD16 (I := modelD16 𝔸) w.lg γ).trans hD) hh⟩
    · rw [den_op9BA, Tm.lg_pair, val_pairD16, Tree.thrF_bind, Tree.bind_assoc]
      congr 1
      funext x
      rw [den_lam_apply9BA, den_op9BA, ModelD16.val_lg_wk]
      congr 1
      funext y
      rw [den_lam_apply9BA, CTm9BA.den_wk, CTm9BA.den_wk]
    · rw [den_op9BA]
      congr 1
      funext x
      rw [den_lam_apply9BA, CTm9BA.den_wk]
  | commute f g v u e e' r hP =>
    have sA := supports_actDD16 f v.lg γ hD
    have sB := supports_actDD16 g u.lg γ hD
    obtain ⟨hab, rest, ⟨h_a, h_b, ha, hb, jab⟩, -, jr⟩ := state_mem_starD16 (hP γ hq)
    have h0 : ∀ (f : SEOpD16) (a : (modelD16 𝔸).ty (sigD16.esrc f)) (b : (modelD16 𝔸).ty ((specsD16 𝔸).sp f).G)
        (h : Heap 𝔸), h ∈ ((specsD16 𝔸).sp f).pre a b → (machD16 𝔸).step ⟨f, a⟩ h ≠ none := by
      intro f a b h hpre h1
      obtain ⟨O, hO, -⟩ := specs_validD16 f a b h hpre emp h (join_emp h)
      exact Option.some_ne_none O (hO.symm.trans h1)
    refine ⟨(modelD16 𝔸).ty (sigD16.etrg f) × (modelD16 𝔸).ty (sigD16.etrg g), inferInstance, _, _,
      fun p => r.den (((γ, p.1), p.2) : (modelD16 𝔸).env (sigD16.etrg g :: sigD16.etrg f :: Γ)), ?_, ?_,
      supports_twoD16 sA sB, supports_two'D16 sA sB,
      funSupports_ccont₂9BA r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD, fun _ _ => ?_⟩
    · rw [den_op9BA, ← bind_twoD16]
      congr 1
      funext x
      rw [den_lam_apply9BA, den_op9BA, ModelD16.val_lg_wk]
      rfl
    · rw [den_op9BA, ← bind_two'D16]
      congr 1
      funext y
      rw [den_lam_apply9BA, den_op9BA, ModelD16.val_lg_wk]
      congr 1
      funext x
      rw [den_lam_apply9BA, den_swap9BA]
    · refine agreeNom_commuteD16 ⟨f, (modelD16 𝔸).val v.lg γ⟩ ⟨g, (modelD16 𝔸).val u.lg γ⟩ (f := Prod.mk)
        (fun _ _ _ => rfl) ?_ ?_ hh (h0 f _ _ h_a ha) (h0 g _ _ h_b hb) jab jr
      · rw [ActSig.supp_act]
        exact (supp_valD16 (I := modelD16 𝔸) v.lg γ).trans hD
      · rw [ActSig.supp_act]
        exact (supp_valD16 (I := modelD16 𝔸) u.lg γ).trans hD
  | flipDiscard r => exact agreeAt_flipDiscard9BA (I := modelD16 𝔸) _ P γ q hq D hD hqD
  | flipSwap r r' => exact agreeAt_flipSwap9BA r r' P γ q hq D hD hqD
  | flipAssoc r₁ r₂ r₃ => exact agreeAt_flipAssoc9BA r₁ r₂ r₃ P γ q hq D hD hqD
  | flipCommute g u r => exact agreeAt_flipCommute9BA (I := modelD16 𝔸) g u r P γ q hq D hD hqD

end Std

end SSA
