module

public import Silmaril.SSA.Krishnaswami.Conc.Subst.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Thread.Thms

/-! Adapted from Neel Krishnaswami's proof of `CValidReg.fork` in *SSA v2*,
`lean/SSA/Conc/Thread.lean` at `711cf0cab4de013945e8ec850db0aa752b2a2165`.
Specialized to immediate join, using the revised release check and either
exit token. The pure fact holds on the transferred part because it holds
on the incoming part at the same environment.
-/

public section

namespace SSA.Ref.ThreadLaws

open _root_.SSA Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem joined_valid (hW1 : NomSepAlg.W1 𝔸 W)
    {P Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx} {O : CAssn T (.unit :: Γ)}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T Γ l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hΦ : ∀ γ w w', w ∈ Φ.sat γ → w' ∈ Φ.sat γ) (hent : (P.assn.star F).Entails Φ)
    (hO : ∀ γ e, e ∈ O.sat γ → e.1 = emp)
    (hc : CValidRegRev (.arr .unit (O.star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (hpar : CValidRegRev L.wk (.join (.var .z) r.wk) ((handle (.var .z) Q.wk).star F.wk)) :
    CValidRegRev L (.fork P Q c (.join (.var .z) r.wk)) (P.assn.star F) := fun γ q hq D hD hqD => by
  have precise := hP γ ⟨q, hq⟩
  have pureFact := hΦ γ q
  have entailed := hent γ hq
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hs := supports_mono hD ((CTm.fork P Q c (.join (.var .z) r.wk)).supports_den γ)
  unfold SafeAtRev
  rw [CTm.den_fork] at hs ⊢
  refine Machine.safeD_forkRev hs precise hq₁ hj.1 fun a ha => ⟨?_, fun pp' hpp => ?_⟩
  · -- the child
    have h0 := hc γ (q₁.1, Obs.obs Q.lv ∅) ⟨⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none),
      ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obs q₁.1 _⟩, pureFact _ entailed⟩ (insert a D) (hD.trans (Finset.subset_insert a D))
      (hq₁D.trans (Finset.subset_insert a D))
    have h1 : I.Mt.SafeDRev T.sem
        (fun _ => postD (LTyR.arr .unit (O.star Q.wk.assn) φ) γ
          (Obs.obs Q.lv ∅))
        (fun _ => T.sem (Q.at γ)) (insert a D) (c.den γ) q₁.1 :=
      Machine.SafeDRev.conseq h0 (fun _ => subset_rfl) fun _ _ hy => hy.elim
    refine Machine.SafeDRev.bind (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _) h1 fun D' x p' _ _ hm => ?_
    obtain ⟨O', e, pq, he, ⟨hpq, -⟩, hj'⟩ := hm
    have hp' : p' = pq.1 := by
      have h2 : Join e.1 pq.1 p' := hj'.1
      rw [hO _ _ he] at h2
      exact join_func h2 (join_comm (join_emp pq.1))
    rw [Tree.stopT_eq]
    refine Machine.safeD_stopRev ?_ ?_
    · rw [← Tree.stopT_eq]
      exact Tree.supports_stopT _
    · rw [hp']
      exact hpq
  · -- the parent
    have hsub : supp (𝔸 := 𝔸) ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) ⊆ insert a D := by
      refine (Finset.subset_of_eq (supp_cons (A := .base T.tid) γ (T.tidN.of a))).trans ?_
      refine Finset.union_subset (hD.trans (Finset.subset_insert a D)) ((T.tidN.supp_of a).trans ?_)
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)
    have hppD : supp (𝔸 := 𝔸) pp' ⊆ insert a D := by
      rw [psupp hW1 hpp, supp_hdl]
      exact Finset.union_subset (hfD.trans (Finset.subset_insert a D))
        (Finset.insert_subset_insert a ((Q.supp_at γ).trans hD))
    have hh : ((hdl W a (Q.at γ), Obs.none) : LPart 𝔸 W T.Fml) ∈
        (handle (.var .z) Q.wk).sat ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) := by
      refine ⟨?_, rfl⟩
      show hdl W a (Q.at γ) = hdl W (T.tidN.nm (I.val (.var .z)
        ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [val_var_z, T.tidN.nm_of]
    have := hpar (γ, T.tidN.of a) (pp', f.2)
      ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, join_none (join_comm hpp) f.2⟩ (insert a D) hsub
      hppD
    unfold SafeAtRev at this
    rw [postD_wk] at this
    rw [hq2]
    exact this

end SSA.Ref.ThreadLaws
