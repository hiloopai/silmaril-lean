module

public import Silmaril.SSA.MixedDerivations.Relation.Defs
public import Silmaril.SSA.MixedDerivations.Resources.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeNodes.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

/-- Join takes the child's post at its own publishing view. -/
theorem joinThread : (relation T f app).Join := by
  rintro Γ l A Q R v γ c h ⟨V, p, o⟩ hp D hd hs hk
  obtain ⟨a, b, hj, _, hb, ha, hr⟩ := take_left hk hp fun _ hx => hx.2
  have he : a = hdl (Atomic.CMem 𝔸 F) _ _ := of_tokens ha.1
  rw [he] at hj
  apply rSafeX_join hs hk.2.1 (join_comm hj)
  intro U q hq z hz
  exact h (V ⊔ U, z, o) (give_left hz ⟨hq.1, rfl⟩ hr) _
    ((hd.trans Finset.subset_union_left).trans Finset.subset_union_left) (arrive hb hq.2 hz)

theorem detach : (relation T f app).Detach := by
  rintro Γ l A Q R v γ c hQ h ⟨V, p, o⟩ hp D hd hs hk
  obtain ⟨a, b, hj, _, hb, ha, hr⟩ := take_left hk hp fun _ hx => hx.2
  have he : a = hdl (Atomic.CMem 𝔸 F) _ _ := of_tokens ha.1
  rw [he] at hj
  exact rSafeX_detach hs hk.2.1 (join_comm hj)
    (fun _ _ hq => of_tokens (hQ _ hq.1)) (h (V, b, o) hr D hd hb)

theorem destroy : (relation T f app).Destroy := by
  rintro Γ l A P R v γ c h ⟨V, p, o⟩ hp D hd hs hk
  obtain ⟨a, b, hj, _, hb, ha, hr⟩ := take_left hk hp fun _ hx => hx.2.1
  have he : a = SSA.cell (Atomic.CMem 𝔸 F) _ (LCell.full false (P.at γ)) := of_tokens ha.1
  rw [he] at hj
  apply rSafeX_destroy hs hk.2.1 (join_comm hj)
  intro U q hq z hz
  exact h (V ⊔ U, z, o) (give_left hz ⟨hq.1, rfl⟩ hr) _
    ((hd.trans Finset.subset_union_left).trans Finset.subset_union_left) (arrive hb hq.2 hz)

theorem newlock {tot : Prop} : (relation T f app).Newlock tot := by
  rintro Γ l A P R γ d hP _ h ⟨V, p, o⟩ hp D hd hs hk
  have hprec := hP ⟨_, hp⟩
  obtain ⟨a, b, hj, ha, hb, hq, hr⟩ := take_left hk hp fun _ hx => hx.2
  refine rSafeX_newlock hs hk.2.1 (precise hprec) ⟨hq.1, ha.1⟩ hj ?_
  intro i _ z hz
  have hi := Finset.subset_insert i D
  have hname := (T.lckN.supp_of i).trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i D))
  apply h i (V, z, o) _ (insert i D) _ (known_token (hb.grow hi) _ hz)
  · refine give_left hz ⟨?_, rfl, hprec⟩ hr
    change SSA.cell (State 𝔸 F) i (LCell.full false (P.at γ)) =
       SSA.cell _ (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of i) : I.env (.base T.lck :: Γ))))
         (LCell.full false (P.at γ))
    rw [val_var_z, T.lckN.nm_of]
  · rw [supp_cons (A := .base T.lck) γ (T.lckN.of i)]
    exact Finset.union_subset (hd.trans hi) hname
  · change supp (𝔸 := 𝔸) (SSA.cell (Atomic.CMem 𝔸 F) i (LCell.full false (P.at γ))) ⊆ _
    rw [supp_cell]
    exact Finset.insert_subset_insert _ ((P.supp_at γ).trans hd)

/-- Fork preserves the parent's frame and obligation. The child's
ordinary return is redirected to the stop post for its handle. -/
theorem fork : (relation T f app).Fork := by
  rintro Γ l A P Q R φ γ c d hP hc h ⟨V, p, o⟩ hp D hd hs hk
  have hne : ((P.assn.star R).sat γ).Nonempty := ⟨_, hp⟩
  obtain ⟨a, b, hj, ha, hb, hq, hr⟩ := take_left hk hp fun _ hx => hx.2
  refine rSafeX_fork hs hk.2.1 (precise (hP hne)) ⟨hq.1, ha.1⟩ hj ?_
  intro i _
  have hi := Finset.subset_insert i D
  constructor
  · let t := Obs.obs Q.lv ∅
    have child := hc (V, a, t)
      ⟨⟨(emp, t), _, ⟨rfl, rfl⟩, hq, ⟨join_comm (join_emp _), Obs.join_none_right _⟩⟩, hne⟩
      _ (hd.trans hi) (ha.grow hi)
    refine RSafeX.bind (sd := ∅) (fun π _ _ => Tree.smul_stopT π) (Finset.empty_subset _)
      (RSafeX.conseq child (fun _ => subset_rfl) (fun _ => Set.empty_subset _)) ?_
    rintro D' x U q _ _ hU ⟨⟨O, u, w, hu, hw, hj'⟩, hcur⟩
    have eq : project q = w.1 :=
      join_func (hu.1 ▸ hj'.1) (join_comm (join_emp _))
    rw [Tree.stopT_eq]
    refine rSafeX_stop ?_ hU ⟨eq.symm ▸ hw.1, hcur⟩
    rw [← Tree.stopT_eq]
    exact Tree.supports_stopT _
  · intro z hz
    have hname := (T.tidN.supp_of i).trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i D))
    apply h i (V, z, o) _ (insert i D) _ (known_token (hb.grow hi) _ hz)
    · refine give_left hz ⟨?_, rfl⟩ hr
      change hdl (State 𝔸 F) i (Q.at γ) =
        hdl _ (T.tidN.nm (I.val (.var .z) ((γ, T.tidN.of i) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [val_var_z, T.tidN.nm_of]
    · rw [supp_cons (A := .base T.tid) γ (T.tidN.of i)]
      exact Finset.union_subset (hd.trans hi) hname
    · change supp (𝔸 := 𝔸) (hdl (Atomic.CMem 𝔸 F) i (Q.at γ)) ⊆ _
      rw [supp_hdl]
      exact Finset.insert_subset_insert _ ((Q.supp_at γ).trans hd)

end Silmaril.Proofs.SSA.MixedDerivations
