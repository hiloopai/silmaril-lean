module

public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRBind.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRBind.lean
   Revisions d3fc7e26a9140566dfc09284fab29b798806d60e
   and 34af351999ebc09302b5b98103b3078a7c7ba77e.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

section ThrOp

variable {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
  {E : Env 𝔸 W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem AllOp.proof_eg_tr (hk : k ≠ .fork) (hk' : k ≠ .stop)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩) × E.Q}
    (h : AllOp ⟨.inr k, v⟩ u.2.1) (ht : (sys M sem E).tr u u') : AllOp ⟨.inr k, v⟩ u'.2.1 := by
  rcases ht with hs | ⟨acc, hm⟩
  · cases hs with
    | @mk D σ σ' q s B N z hF hst hd =>
      obtain ⟨⟨c, p⟩, hsc⟩ := FMap.mem_dom_iff.1 hst.mem_pool
      rcases h s c p hsc with rfl | ⟨x, rfl⟩
      · rw [Tree.op] at hsc
        obtain ⟨l, x, T', p₁, -, -, rfl⟩ := hst.node_inv hsc hk hk'
        intro s' c' p' hs'
        by_cases hne : s' = s
        · subst hne
          have e' : ((σ.withTbl T').setThr s' (Tree.ret x) p₁).pool.val s' =
              some (Tree.ret x, p₁) := FMap.val_insert_self _ _ _
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hs'.symm.trans e'))
          exact Or.inr ⟨x, rfl⟩
        · exact h s' c' p' (by
            have e' : ((σ.withTbl T').setThr s (Tree.ret x) p₁).pool.val s' = σ.pool.val s' :=
              FMap.val_insert_of_ne _ hne _
            rw [← e']
            exact hs')
      · obtain ⟨-, -, rfl⟩ := hst.ret_inv hsc
        intro s' c' p' hs'
        have hne : s' ≠ s := by
          rintro rfl
          simp [Cfg.dropThr, Cfg.putOut] at hs'
        exact h s' c' p' (by simpa [Cfg.dropThr, Cfg.putOut, hne] using hs')
  · cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      intro s c p hs
      have e : σ'.pool = σ.pool := hmv.ids.1
      exact h s c p (by rw [← e]; exact hs)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem AllOp.proof_eg_reach (hk : k ≠ .fork) (hk' : k ≠ .stop)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩) × E.Q}
    (h : AllOp ⟨.inr k, v⟩ u.2.1) (hr : (sys M sem E).Reach u u') : AllOp ⟨.inr k, v⟩ u'.2.1 := by
  induction hr with
  | refl => exact h
  | tail _ ht ih => exact ih.proof_eg_tr hk hk' ht

theorem NbR.proof_eg_thrOp (hW : NomSepAlg.W1 𝔸 W) (hk : k ≠ .fork) (hk' : k ≠ .stop) (hj : k ≠ .join)
    (ha : k ≠ .acquire)
    {Post : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post Sp D (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act)) p) :
    NbR M sem Sp D (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act)) p := by
  refine nbR_iff.2 fun E _ D₁ q t T o hD hK hSp hF q' => ?_
  rintro ⟨D', σ', hr, hne, hdead⟩
  have hall : AllOp ⟨.inr k, v⟩
      (Cfg.one T t (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act)) p o) := by
    intro s c p' hs
    have hst : s = t := by
      by_contra hne'
      have : (Cfg.one T t (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act)) p o).pool.val s = none :=
        FMap.val_single_of_ne hne' _
      rw [this] at hs
      cases hs
    subst hst
    have e : (Cfg.one T s (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act)) p o).pool.val s =
        some (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act), p) := FMap.val_single_self _ _
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans e))
    exact Or.inl rfl
  have hall' : AllOp ⟨.inr k, v⟩ σ' :=
    AllOp.proof_eg_reach hk hk' (u := (D₁, _, q)) (u' := (D', σ', q')) hall hr
  have hok := ((hv.valid hW hD hK hSp hF).reach hr).here.1
  obtain ⟨z, hz⟩ := hok.fits
  obtain ⟨a, ha'⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨⟨c, p'⟩, hac⟩ := FMap.mem_dom_iff.1 ha'
  rcases hall' a c p' hac with rfl | ⟨x, rfl⟩
  · rw [Tree.op] at hac
    exact not_dead_thr hz hok.nofault hac hj ha hdead
  · exact hdead.2 _ (Or.inl (EStep.mk hz (Step.ret hac) (Finset.disjoint_empty_left _)))

end ThrOp

section AcquireFull

variable {ℓ : 𝔸} {E : Env 𝔸 W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem AllOpAt.proof_eg_tr {p : Part 𝔸 W Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩) × E.Q}
    (h : AllOpAt ⟨.inr .acquire, ℓ⟩ p u.2.1) (ht : (sys M sem E).tr u u') :
    AllOpAt ⟨.inr .acquire, ℓ⟩ p u'.2.1 := by
  rcases ht with hs | ⟨acc, hm⟩
  · cases hs with
    | @mk D σ σ' q s B N z hF hst hd =>
      obtain ⟨⟨c, p₀⟩, hsc⟩ := FMap.mem_dom_iff.1 hst.mem_pool
      rcases h s c p₀ hsc with ⟨rfl, rfl⟩ | ⟨x, rfl⟩
      · rw [Tree.op] at hsc
        obtain ⟨l, x, T', p₁, -, -, rfl⟩ := hst.node_inv hsc (by simp) (by simp)
        intro s' c' p' hs'
        by_cases hne : s' = s
        · subst hne
          have e' : ((σ.withTbl T').setThr s' (Tree.ret x) p₁).pool.val s' =
              some (Tree.ret x, p₁) := FMap.val_insert_self _ _ _
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hs'.symm.trans e'))
          exact Or.inr ⟨x, rfl⟩
        · exact h s' c' p' (by
            have e' : ((σ.withTbl T').setThr s (Tree.ret x) p₁).pool.val s' = σ.pool.val s' :=
              FMap.val_insert_of_ne _ hne _
            rw [← e']
            exact hs')
      · obtain ⟨-, -, rfl⟩ := hst.ret_inv hsc
        intro s' c' p' hs'
        have hne : s' ≠ s := by
          rintro rfl
          simp [Cfg.dropThr, Cfg.putOut] at hs'
        exact h s' c' p' (by simpa [Cfg.dropThr, Cfg.putOut, hne] using hs')
  · cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      intro s c p' hs
      have e : σ'.pool = σ.pool := hmv.ids.1
      exact h s c p' (by rw [← e]; exact hs)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem proof_eg_not_held_of_full {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml} {R : Fml}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p₀ (cell W ℓ (LCell.full false R)) p) (R' : Fml) :
    σ.lk.val ℓ ≠ some (R', .held) := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E₀, hE₀, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  have hz := cell_full_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))
  have hc := hF.agree.cells ℓ
  intro hl
  rw [hl, hz] at hc
  have hc' : LCell.full false R = LCell.full (LockE.held : LockE (Part 𝔸 W Fml)).isHeld R' :=
    Option.some.inj hc
  exact Bool.noConfusion (congrArg LCell.held hc')

theorem NbR.proof_eg_acquireFull (hW : NomSepAlg.W1 𝔸 W) {R : Fml}
    {Post : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p p₀ : Part 𝔸 W Fml}
    (hj : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hv : ValidRuns M sem Post Sp D (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act)) p) :
    NbR M sem Sp D (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act)) p := by
  refine nbR_iff.2 fun E _ D₁ q t T o hD hK hSp hF q' => ?_
  rintro ⟨D', σ', hr, hne, hdead⟩
  have hall : AllOpAt ⟨.inr .acquire, ℓ⟩ p
      (Cfg.one T t (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act)) p o) := by
    intro s c p' hs
    have hst : s = t := by
      by_contra hne'
      have : (Cfg.one T t (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act)) p o).pool.val s =
          none := FMap.val_single_of_ne hne' _
      rw [this] at hs
      cases hs
    subst hst
    have e : (Cfg.one T s (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act)) p o).pool.val s =
        some (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act), p) := FMap.val_single_self _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans e))
    exact Or.inl ⟨rfl, rfl⟩
  have hall' : AllOpAt ⟨.inr .acquire, ℓ⟩ p σ' := by
    have key : ∀ u', (sys M sem E).Reach
        (D₁, Cfg.one T t (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act)) p o, q) u' →
        AllOpAt ⟨.inr .acquire, ℓ⟩ p u'.2.1 := by
      intro u' hr'
      induction hr' with
      | refl => exact hall
      | tail _ ht ih => exact ih.proof_eg_tr ht
    exact key (D', σ', q') hr
  have hok := ((hv.valid hW hD hK hSp hF).reach hr).here.1
  obtain ⟨z, hz⟩ := hok.fits
  obtain ⟨a, ha'⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨⟨c, p'⟩, hac⟩ := FMap.mem_dom_iff.1 ha'
  rcases hall' a c p' hac with ⟨rfl, rfl⟩ | ⟨x, rfl⟩
  · have hw := waits_of_dead hdead hz hok.nofault hac
    rw [Tree.op] at hw
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | join hc _ => cases Tree.node_act_inj hc
    | acquire hc hl =>
      cases Tree.node_act_inj hc
      exact proof_eg_not_held_of_full hz hac hj _ hl
  · exact hdead.2 _ (Or.inl (EStep.mk hz (Step.ret hac) (Finset.disjoint_empty_left _)))

end AcquireFull

section Stop

variable {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W Fml X}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_eg_stop_pool {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ')
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    σ'.pool = σ.pool.erase s := by
  cases h with
  | stop ht _ _ _ => rfl
  | stopRest ht _ _ _ _ => rfl
  | ret ht =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1).elim
  | base ht _ _ _ _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | fork ht _ _ _ _ _ _ _ _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | join ht _ => cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | detach ht _ => cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | newlock ht _ => cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | acquire ht _ => cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | release ht _ => cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | destroy ht _ => cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1

theorem NbR.proof_eg_stopNode (hW : NomSepAlg.W1 𝔸 W)
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post Sp D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p) :
    NbR M sem Sp D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p := by
  refine nbR_iff.2 fun E _ D₁ q t T o hD hK hSp hF q' => ?_
  rintro ⟨D', σ', hr, hne, hdead⟩
  have hall : ∀ u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q,
      (sys M sem E).Reach (D₁, Cfg.one T t (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p o, q) u' →
      ∀ s c p', u'.2.1.pool.val s = some (c, p') →
        c = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ := by
    intro u' hr'
    induction hr' with
    | refl =>
      intro s c p' hs
      have hst : s = t := by
        by_contra hne'
        have : (Cfg.one T t (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p o).pool.val s = none :=
          FMap.val_single_of_ne hne' _
        rw [this] at hs
        cases hs
      subst hst
      have e : (Cfg.one T s (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p o).pool.val s =
          some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) := FMap.val_single_self _ _
      exact (Prod.mk.inj (Option.some.inj (hs.symm.trans e))).1
    | tail _ ht ih =>
      rcases ht with hs | ⟨acc, hm⟩
      · cases hs with
        | @mk D σ σ₁ q s B N z hF hst hd =>
          obtain ⟨⟨c, p₀⟩, hsc⟩ := FMap.mem_dom_iff.1 hst.mem_pool
          obtain rfl := ih s c p₀ hsc
          intro s' c' p' hs'
          have e : σ₁.pool = σ.pool.erase s := hst.proof_eg_stop_pool hsc
          rw [e] at hs'
          have hne : s' ≠ s := by
            rintro rfl
            simp at hs'
          exact ih s' c' p' (by simpa [hne] using hs')
      · cases hm with
        | @mk D σ σ₁ q q₁ B N l z hF hmE hmv hfit hd =>
          intro s c p' hs
          have e : σ₁.pool = σ.pool := hmv.ids.1
          exact ih s c p' (by rw [← e]; exact hs)
  have hok := ((hv.valid hW hD hK hSp hF).reach hr).here.1
  obtain ⟨z, hz⟩ := hok.fits
  obtain ⟨a, ha'⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨⟨c, p'⟩, hac⟩ := FMap.mem_dom_iff.1 ha'
  obtain rfl := hall _ hr a c p' hac
  exact not_dead_thr hz hok.nofault hac (by simp) (by simp) hdead

end Stop

section Dagger

variable {A Y : Type u} [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {sd : Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
  (hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D
      (c a) p)
  (hn : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    NbR M sem (fun _ => ∅) D (c a) p)

include hW hM hE hI hsem hJ hcs hc hn

theorem NbR.proof_eg_rounds (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NbR M sem (fun _ => ∅) D (Tree.rounds c n a) p := by
  induction n generalizing D a p with
  | zero => exact NbR.ret _ _ _ _
  | succ n ih =>
    refine NbR.bind hW hM hE hI hsem (funSupports_round (funSupports_rounds hcs n)) hsd
      (hc D a p hsd ha hm) (hn D a p hsd ha hm) (fun D' z r hD hz hzm => ?_)
      (ValidRuns.conseq (ValidRuns.rounds hW hM hE hI hsem hJ hcs hc (n + 1) hsd ha hm)
        (fun _ => Set.subset_univ _) fun _ => subset_rfl)
    cases z with
    | inl y => exact NbR.ret _ _ _ _
    | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm

theorem NbR.proof_eg_cutOff (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NbR M sem (fun _ => ∅) D
      (Tree.cutOff c (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) n a) p := by
  have hbot : FunSupports (↑sd : Set 𝔸) (fun _ : A => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) :=
    fun π _ _ => Tree.smul_bot π
  refine NbR.bind hW hM hE hI hsem (funSupports_elim_ret hbot) hsd
    (ValidRuns.rounds hW hM hE hI hsem hJ hcs hc n hsd ha hm)
    (NbR.proof_eg_rounds hW hM hE hI hsem hJ hcs hc hn n hsd ha hm) (fun D' z r _ _ _ => ?_)
    (ValidRuns.cutOff hW hM hE hI hsem (Post := fun _ => Set.univ)
      (fun _ _ _ => Set.Subset.rfl) hcs hc n hsd ha hm)
  cases z with
  | inl y => exact NbR.ret _ _ _ _
  | inr a' => exact NbR.bot _ _ _

theorem NbR.proof_eg_dagger {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NbR M sem (fun _ => ∅) D (Tree.dagger c a) p := by
  intro E _ D₁ q t T o hD hK hSp hF q' hs
  obtain ⟨n, hs'⟩ := stuck_cut (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) hs
  exact NbR.proof_eg_cutOff hW hM hE hI hsem hJ hcs hc hn n hsd ha hm E D₁ q t T o hD hK hSp
    (fits_one_iff.1 hF) q' hs'

end Dagger

end Pool

end SSA
