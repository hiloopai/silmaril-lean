module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawDetachFork.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawDetachR.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t a : 𝔸}

section Node

variable {k : ThrKind.{u}} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem DARel.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : DARel sem E t a κ κ' p n u w)
    (hG : Sound M sem E u) (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅)
    (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' := by
  cases h with
  | @start D D' T tk out rest q hD haD =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | join hc _ => cases Tree.node_act_inj hc
    | acquire hc _ => cases Tree.node_act_inj hc
  | @mid D D' T tk out rest q Q p₀ hD haD hQ hB hj hFv =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    have hmv : ∀ acc u', ¬ (sys M sem E).move
        (D, ⟨T, FMap.single t (Tree.node ⟨.inr k, v⟩ κ', p), tk, out, rest⟩, q) acc u' :=
      fun acc u' hm => by
        obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, -, -, -, -, hmv⟩ :=
          EMove.behind_up (c' := Tree.node ⟨.inr k, v⟩ κ) hj (join_emp p₀)
            (Finset.Subset.refl D) hB hm
        exact hd.2 _ (Or.inr ⟨acc, hmv⟩)
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | @join c κ₀ Qc hc hrun =>
      cases Tree.node_act_inj hc
      have hrun : (T.thDel a).th.val c = some (Qc, .running) := hrun
      have hca : c ≠ a := by
        rintro rfl
        rw [show (T.thDel c).th.val c = none from FMap.val_erase_self _ _] at hrun
        cases hrun
      have hrunT : T.th.val c = some (Qc, .running) :=
        (FMap.val_erase_of_ne _ hca).symm.trans hrun
      exact ⟨_, Relation.ReflTransGen.refl, Finset.singleton_ne_empty t,
        dead_names hW hE hsem hK' (D' := D) (dead_one_join (not_stopped_of_running hrunT) hmv)⟩
    | @acquire ℓ κ₀ R hc hheld =>
      cases Tree.node_act_inj hc
      have hheld : T.lk.val ℓ = some (R, .held) := hheld
      exact ⟨_, Relation.ReflTransGen.refl, Finset.singleton_ne_empty t,
        dead_names hW hE hsem hK' (D' := D) (dead_one_acquire (not_free_of_held hheld) hmv)⟩
  | done h1 h2 =>
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨D', σ', q'⟩ := w
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (σ, q) from h2)
    exact ⟨_, Relation.ReflTransGen.refl, hne, dead_names hW hE hsem hK' hd⟩

theorem DBRel.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : Fml} {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : DBRel sem E t a κ p Q n u w)
    (hG : Sound M sem E u) (hG' : Sound M sem E w) (hK : Known E u.1 u.2.1 u.2.2)
    (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' := by
  cases h with
  | @start D D' T tk out rest q hD =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    -- the right detaches `a`
    obtain ⟨zv, hFv⟩ := hG'.here.fits
    have htv : (⟨T, FMap.single t (detachN a (Tree.node ⟨.inr k, v⟩ κ), p), tk, out, rest⟩ :
        Cfg 𝔸 S W Fml X).pool.val t = some (detachN a (Tree.node ⟨.inr k, v⟩ κ), p) :=
      FMap.val_single_self _ _
    obtain ⟨B, N, σ', hst, hB⟩ : ∃ B N σ',
        Step M sem (⟨T, FMap.single t (detachN a (Tree.node ⟨.inr k, v⟩ κ), p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X) (E.part q) t B N σ' ∧ Disjoint B (D' ∪ supp zv.1) := by
      rcases trichotomy (M := M) hFv htv D' with hbot | hf | hw' | h
      · exact (Tree.bot_ne_node _ _ hbot.symm).elim
      · exact (hG'.here.nofault ⟨t, _, p, htv, hf⟩).elim
      · cases hw' with
        | act hc _ _ => cases Tree.node_act_inj hc
        | join hc _ => cases Tree.node_act_inj hc
        | acquire hc _ => cases Tree.node_act_inj hc
      · exact h
    have e1 := EStep.mk (D := D') hFv hst hB
    obtain ⟨p', T', rfl, rfl, hact, rfl⟩ := hst.detach_inv htv
    obtain ⟨Qa, e, hja, hQa, hth, he, rfl⟩ := hact.detach_inv
    rw [one_setThr] at e1
    have haD : a ∈ D :=
      (Cfg.supports_thr hK.pool (FMap.val_single_self _ _)).2.2 (mem_supp_of_hdl hja)
    have hBe : Behind sem a Qa emp T := Behind.of_fit hFv htv hja hQa
    have hmv : ∀ acc u', ¬ (sys M sem E).move
        (D, ⟨T.thDel a, FMap.single t (Tree.node ⟨.inr k, v⟩ κ, p'), tk, out, rest⟩, q)
        acc u' :=
      fun acc u' hm => by
        obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, -, -, -, -, -, -, hmv⟩ :=
          EMove.ahead_down hK.env.fresh hja (join_emp p') (Finset.Subset.refl D) haD hBe
            hG.here.fits hm
        exact hd.2 _ (Or.inr ⟨acc, hmv⟩)
    have hsr : (sys M sem E).SReach _ _ := Relation.ReflTransGen.single e1
    have hK₁ := Known.reach hW hsr.reach hK'
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | @join c κ₀ Qc hc hrun =>
      cases Tree.node_act_inj hc
      have hrun : T.th.val c = some (Qc, .running) := hrun
      refine ⟨_, hsr, Finset.singleton_ne_empty t,
        dead_names hW hE hsem hK₁ (D' := D) (dead_one_join ?_ hmv)⟩
      intro Q' pq h'
      by_cases hca : c = a
      · subst hca
        rw [show (T.thDel c).th.val c = none from FMap.val_erase_self _ _] at h'
        cases h'
      · exact not_stopped_of_running hrun Q' pq ((FMap.val_erase_of_ne _ hca).symm.trans h')
    | @acquire ℓ κ₀ R hc hheld =>
      cases Tree.node_act_inj hc
      have hheld : T.lk.val ℓ = some (R, .held) := hheld
      exact ⟨_, hsr, Finset.singleton_ne_empty t,
        dead_names hW hE hsem hK₁ (D' := D)
          (dead_one_acquire (T := T.thDel a) (not_free_of_held hheld) hmv)⟩
  | @mid D D' T tk out rest q c p₁ p₁' hD hB hj₁ =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | join hc _ => cases Tree.node_act_inj hc
    | acquire hc _ => cases Tree.node_act_inj hc
  | done h1 h2 =>
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨D', σ', q'⟩ := w
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (σ, q) from h2)
    exact ⟨_, Relation.ReflTransGen.refl, hne, dead_names hW hE hsem hK' hd⟩

theorem EquivR.proof_detach_past (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸} (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p := by
  obtain ⟨Q, p₀, hj, hQ, hs₀⟩ := hs.unfold.detach a _ rfl
  refine ⟨LeR.of_leS_pools hW hSp (LeSRev.detach_past hk hk' hs hs')
      fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_,
    LeR.of_leS_pools hW hSp (LeSRev.past_detach hk hk' hs hs')
      fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_⟩
  · exact stuck_of_isim hW (da_isim hSt.env.fresh (da_mid hk hk')) (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.proof_dead hW hE hsem hGu hKv hne hd)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ)
        (κ' := fun x => detachN a (κ x)) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj))) hK hK' hG hG'
  · exact stuck_of_isim hW (db_isimRev hk hk' hj hQ hs₀) (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu hGv hKu hKv hne hd => h.proof_dead hW hE hsem hGu hGv hKu hKv hne hd)
      (DBRel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))
      hK hK' hG hG'

end Node

section Fork

variable {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem DFRelD16.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : Fml} {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : DFRelD16 sem E t a κ p Q n u w)
    (hG : Sound M sem E u) (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅)
    (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' := by
  cases h with
  | @start D D' T tk out rest q hD haD =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | join hc _ => cases Tree.node_act_inj hc
    | acquire hc _ => cases Tree.node_act_inj hc
  | @ahead n u w c p₁ p₁' hj₁ hA =>
    cases hA with
    | mid hD haD hA =>
      obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd hA.1
      cases hw with
      | act hc _ _ => cases Tree.node_act_inj hc
      | join hc _ => cases Tree.node_act_inj hc
      | acquire hc _ => cases Tree.node_act_inj hc
    | done h1 h2 =>
      obtain ⟨D, σ, q⟩ := u
      obtain ⟨D', σ', q'⟩ := w
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (σ, q) from h2)
      exact ⟨_, Relation.ReflTransGen.refl, hne, dead_names hW hE hsem hK' hd⟩

theorem EquivR.proof_detach_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p := by
  obtain ⟨Q, p₀, hj, hQ, hs₀⟩ := hs.unfold.detach a _ rfl
  refine ⟨LeR.of_leS_pools hW hSp (LeSRev.detach_fork hs hs')
      fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_,
    LeR.of_leS_pools hW hSp (LeSRev.fork_detach hs hs')
      fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_⟩
  · exact stuck_of_isim hW (da_isim hSt.env.fresh daf_mid) (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.proof_dead hW hE hsem hGu hKv hne hd)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (κ' := detachK a κ)
        (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q)
        (Finset.Subset.refl D₁) (hSt.part (mem_supp_of_hdl hj))) hK hK' hG hG'
  · exact stuck_of_isim hW (dfb_isimD16 hj hQ hs₀) (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.proof_dead hW hE hsem hGu hKv hne hd)
      (DFRelD16.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj))) hK hK' hG hG'

end Fork

end Pool

end SSA
