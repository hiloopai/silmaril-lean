module

public import Silmaril.SSA.KrishnaswamiHereditaryDiv.Thread.PoolTotClDiv.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolValidFirst.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotNames.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Thread/PoolLocalEnds.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

public section

universe u

namespace SSA.Vf103e7f4.Proofs

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (TotCl)
open Nom SepAlg
open scoped Pointwise ProdAlg

theorem Sys.acc_of_not_div {St : Type*} {S : Sys St} {s : St} (h : ¬ S.Div s) :
    Acc (fun b a => S.step a b) s := by
  by_contra hacc
  refine h ⟨fun x => ¬ Acc (fun b a => S.step a b) x, hacc, fun x hx => Or.inr ?_⟩
  by_contra hno
  exact hx (Acc.intro x fun y hy => by
    by_contra hy'
    exact hno ⟨y, hy, hy'⟩)

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem safeDTot_of_local_runs (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (lvl : Fml → ℕ) (m : WithTop ℕ) (O : Finset ℕ)
    (hloc : Machine.Acts (M.LocalNode Fml) c) (hK : Known E D (Cfg.one T t c p o) q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q))
    (hnf : ∀ u', (sys M sem E).Reach (D, Cfg.one T t c p o, q) u' → ¬ LFault M sem u'.1 u'.2.1)
    (hnd : ∀ u', (sys M sem E).Reach (D, Cfg.one T t c p o, q) u' → ¬ (sys M sem E).Div u') :
    M.SafeDTotRev True sem lvl (fun _ _ => Set.univ) (fun _ _ => Set.univ) D c p m O := by
  have hS : Sound M sem E (D, Cfg.one T t c p o, q) := Sound.of_known hW hK hF hnf
  suffices key : ∀ u, Acc (fun b a => (sys M sem E).step a b) u →
      (sys M sem E).Reach (D, Cfg.one T t c p o, q) u →
      ∀ (D' : Finset 𝔸) (c' : Tree (thrSigF 𝔸 Fml S).R X) (p' : Part 𝔸 W Fml),
        u = (D', Cfg.one T t c' p' o, q) → Machine.Acts (M.LocalNode Fml) c' →
        ∀ D'' : Finset 𝔸, D' ⊆ D'' →
          M.SafeDTotRev True sem lvl (fun _ _ => Set.univ) (fun _ _ => Set.univ) D'' c' p' m O from
    key _ (Sys.acc_of_not_div (hnd _ Relation.ReflTransGen.refl)) Relation.ReflTransGen.refl
      D c p rfl hloc D subset_rfl
  intro u hacc
  induction hacc with
  | intro u _ ih =>
    rintro hr D' c' p' rfl hloc' D'' hDD
    have hK' : Known E D' (Cfg.one T t c' p' o) q := Known.reach hW hr hK
    have hS' := hS.reach hr
    have ht : (Cfg.one T t c' p' o : Cfg 𝔸 S W Fml X).pool.val t = some (c', p') :=
      FMap.val_single_self _ _
    obtain ⟨hnft, hsup⟩ := hS'.thread ht
    have hsup' : Supports (↑D'' : Set 𝔸) c' := hsup.mono (Finset.coe_subset.2 hDD)
    rcases Tree.cases c' with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · exact (hnd _ hr (Sys.Div.of_bot ⟨t, p', ht⟩)).elim
    · exact Machine.safeDTot_retRev hsup' trivial
    · obtain ⟨⟨k₀, v₀, rfl, hL⟩, hκ⟩ := hloc'.node
      have h0 : M.step ⟨k₀, v₀⟩ p'.1 ≠ none := not_thrFault_step hnft
      obtain ⟨z, hFz⟩ : Fits sem (Cfg.one T t (Tree.node ⟨.inl k₀, v₀⟩ κ) p' o) (E.part q) :=
        hS'.here.fits
      obtain ⟨e, he, hpe⟩ := hFz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
      rw [Cfg.part_thr_of ht] at hpe
      have hzD : supp z.1 ⊆ D' := hK'.whole_sub hsem hFz
      have hz1 : supp z.1 = supp p'.1 ∪ supp e.1 := hW _ _ _ hpe.1
      have hv : supp v₀ ⊆ D'' := supp_subset
        (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := Sum.inl k₀) hsup')
      refine Machine.safeDTot_baseRev hsup' fun g' w hj =>
        ⟨hL.safe h0 hj, fun _ => hnb _ _, fun B b w' hact hdB => ?_⟩
      obtain ⟨Ow, hstep, hmem, hsub, hdw⟩ := hact
      have hda : Disjoint B (supp (⟨k₀, v₀⟩ : S.Act)) := by
        rw [ActSig.supp_act]
        exact Finset.disjoint_of_subset_right hv hdB
      obtain ⟨h', hj'⟩ := hL.frame h0 hj hstep hmem hsub hda hdw
      have hBz : Disjoint B (supp z.1) := Finset.disjoint_of_subset_right (hzD.trans hDD) hdB
      have hde : Disjoint B (supp e.1) :=
        Finset.disjoint_of_subset_right (by rw [hz1]; exact Finset.subset_union_right) hBz
      obtain ⟨w₂', O₂, hj₂', hstep₂, hmem₂⟩ :=
        hL.move h0 hj hstep hmem hsub hda hdw hj' hpe.1 hde
      have hw : supp w = supp p'.1 ∪ supp g' := hW _ _ _ hj
      have hw' : supp w' = supp h' ∪ supp g' := hW _ _ _ hj'
      have hw₂' : supp w₂' = supp h' ∪ supp e.1 := hW _ _ _ hj₂'
      have hsub₂ : B ⊆ supp (b, w₂') := by
        intro n hn
        have h1 := hsub hn
        rw [supp_prod, hw'] at h1
        rw [supp_prod, hw₂']
        simp only [Finset.mem_union] at h1 ⊢
        rcases h1 with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact (Finset.disjoint_left.1 hdw hn
            (by rw [hw]; exact Finset.mem_union_right _ h1)).elim
      have hact₂ : M.ActStep ⟨k₀, v₀⟩ z.1 B b w₂' := ⟨O₂, hstep₂, hmem₂, hsub₂, hBz⟩
      have hst := SStep.mk (E := E) (D := D') (s := t) hFz ht he hpe hact₂ hj₂'
        (Finset.disjoint_of_subset_right (Finset.union_subset hDD (hzD.trans hDD)) hdB)
      have eone : (Cfg.one T t (Tree.node ⟨.inl k₀, v₀⟩ κ) p' o : Cfg 𝔸 S W Fml X).setThr t (κ b)
          (h', p'.2) = Cfg.one T t (κ b) (h', p'.2) o := by
        simp [Cfg.one, Cfg.setThr, fmap_single_insert]
      refine ⟨h', hj', ih _ hst.step (hr.tail (Or.inl hst.step)) _ (κ b) (h', p'.2)
        (by rw [eone]) (hκ b) _ ?_⟩
      -- the names known after the step of the pool are known after the step with the frame `g'`
      have hh' : supp (𝔸 := 𝔸) h' ⊆ supp w' := by rw [hw']; exact Finset.subset_union_left
      intro n hn
      have hb : supp (𝔸 := 𝔸) (b, w₂') = supp b ∪ supp w₂' := supp_prod b w₂'
      have hb' : supp (𝔸 := 𝔸) (b, w') = supp b ∪ supp w' := supp_prod b w'
      rw [hb, hw₂'] at hn
      rw [hb']
      have hzn : n ∈ supp (𝔸 := 𝔸) z.1 → n ∈ D'' := fun h => hDD (hzD h)
      have hen : n ∈ supp (𝔸 := 𝔸) e.1 → n ∈ D'' := fun h =>
        hzn (by rw [hz1]; exact Finset.mem_union_right _ h)
      simp only [Finset.mem_union] at hn ⊢
      rcases hn with (hn | hn | hn | hn | hn) | hn
      · exact Or.inl (Or.inl (hDD hn))
      · exact Or.inl (Or.inl (hzn hn))
      · exact Or.inr (Or.inl hn)
      · exact Or.inr (Or.inr (hh' hn))
      · exact Or.inl (Or.inl (hen hn))
      · exact Or.inl (Or.inl (hzn hn))

theorem TotCl.safeDTot_of_local (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {lvl lvl' : Fml → ℕ} (hlvl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl' (π • φ) = lvl' φ)
    {Q : PostT 𝔸 W Fml X} {m : WithTop ℕ} {O : Finset ℕ} (m' : WithTop ℕ) (O' : Finset ℕ)
    (hst : HasStart S X sem D p) (hloc : Machine.Acts (M.LocalNode Fml) c) (hp : supp p ⊆ D)
    (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) :
    M.SafeDTotRev True sem lvl' (Machine.namesPostT fun _ => Set.univ)
      (Machine.namesStopT fun _ => Set.univ) D c p m' O' := by
  obtain ⟨D₁, g, t, T, o, hD, hK, hF⟩ := hst.quiet
  have hv := hs.validRuns
  have hSp : StopOk sem (fun D' => {r | ∃ O', r ∈ (fun _ _ => ∅ : PostP 𝔸 W Fml) O' D'}) o :=
    StopOk.anti (fun _ r hr => by obtain ⟨_, hr⟩ := hr; exact hr) (stopOk_empty o)
  have h1 : M.SafeDTotRev True sem lvl' (fun _ _ => Set.univ) (fun _ _ => Set.univ) D₁ c p m' O' :=
    safeDTot_of_local_runs hW hsem hnb (E := Env.quiet 𝔸 W Fml X) lvl' m' O' hloc
      (hK.known (hv.sup.mono (Finset.coe_subset.2 hD))) (hF c)
      (fun u' hr => (hv.runs (Env.quiet 𝔸 W Fml X) D₁ g t T o hD hK hSp (hF c) u'.1 u'.2.1
        u'.2.2 hr).nofault)
      (fun u' hr hd => hs.not_divAt hW hM hE hI hsem hD hK hSp (hF c) u'.2.2
        ⟨u'.1, u'.2.1, hr, hd⟩)
  have e : D ∪ D₁ = D₁ := Finset.union_eq_right.2 hD
  exact Machine.SafeDTotRev.forget_names hE hW hsem hlvl (s := D₁)
    (Q₀ := fun _ => Set.univ) (S₀ := fun _ => Set.univ)
    (fun _ π _ => Set.smul_set_univ) (fun _ π _ => Set.smul_set_univ) hv.sup hp (e.symm ▸ h1)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem not_hasStart_cell {ℓ : 𝔸} {R : Fml} (hR : sem R = ∅) :
    ¬ HasStart S X sem D (cell W ℓ (LCell.full false R)) := by
  rintro ⟨E, _, D₁, q, t, T, o, -, -, z, hz⟩
  have ht : (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) (cell W ℓ (LCell.full false R))
      o).pool.val t = some (⊥, cell W ℓ (LCell.full false R)) := FMap.val_single_self _ _
  obtain ⟨e, -, hpe⟩ := hz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hpe
  have hc := (hz.agree.cells ℓ).symm.trans (cell_full_sub (Sub.of_join_left hpe))
  cases hT : (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) (cell W ℓ (LCell.full false R))
      o).toTbl.lk.val ℓ with
  | none =>
    rw [hT] at hc
    cases hc
  | some en =>
    obtain ⟨R', st⟩ := en
    rw [hT] at hc
    have h1 : LCell.full st.isHeld R' = LCell.full false R := Option.some.inj hc
    have hR' : R' = R := congrArg LCell.fml h1
    have hh : st.isHeld = false := congrArg LCell.held h1
    subst hR'
    cases st with
    | free r =>
      have := hz.good.free ℓ R' r hT
      rw [hR] at this
      exact this
    | held => cases hh

end SC.Pool
end SSA.Vf103e7f4.Proofs
