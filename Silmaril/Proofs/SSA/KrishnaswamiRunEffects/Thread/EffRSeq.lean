module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRFork.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRSeq.lean
   Revision 4b7f6b5085ac930ff26a10957c82338f8e0799eb. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem RoR.proof_bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D sd : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : RoR M sem D c p)
    (hk : HasStart S Z sem D p → ∀ e, LeRet M sem D c (Tree.ret e) p → RoR M sem D (d e) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p) :
    RoR M sem D (Tree.bind c d) p := by
  by_cases hs : HasStart S Y sem D p
  · have hsZ : HasStart S Z sem D p := hs.cast
    rcases hc with ⟨e, he⟩ | h0
    · have hde := hk hsZ e he
      have hvd : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (d e) p := by
        rcases hde with ⟨e', h'⟩ | h'
        · exact h'.valid
        · exact h'.valid
      have h1 : LeRet M sem D (Tree.bind c d) (Tree.bind (Tree.ret e) d) p :=
        LeRet.bind_left hW hM hE hI hsem hd hsd he hv (by rw [Tree.ret_bind]; exact hvd)
      rw [Tree.ret_bind] at h1
      exact RoR.of_le h1 hde
    · have h1 : LeRet M sem D (Tree.bind c d) (Tree.bind ⊥ d) p :=
        LeRet.bind_left hW hM hE hI hsem hd hsd h0 hv (by rw [Tree.bot_bind]; exact ValidRuns.bot _ _ D p)
      rw [Tree.bot_bind] at h1
      exact Or.inr h1
  · exact RoR.of_not_hasStart hs hv.sup

section Enabled

variable {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml}
  {t : 𝔸} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_not_dead_thr (hF : FitsAt sem σ (E.part q) z) (hn : ¬ LFault M sem D σ) {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.pool.val t = some (Tree.node ⟨.inr k, v⟩ κ, p)) (hj : k ≠ .join)
    (ha : k ≠ .acquire) : ¬ (sys M sem E).Dead (D, σ, q) := by
  intro hd
  have hw := waits_of_dead hd hF hn ht
  cases hw with
  | act hc _ _ => cases Tree.node_act_inj hc
  | join hc _ =>
    cases Tree.node_act_inj hc
    exact hj rfl
  | acquire hc _ =>
    cases Tree.node_act_inj hc
    exact ha rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_not_dead_act (hF : FitsAt sem σ (E.part q) z) (hn : ¬ LFault M sem D σ) {k : S.Kind}
    {v : S.Arg k} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hO : ∀ O, M.step ⟨k, v⟩ z.1 = some O → O.Nonempty) : ¬ (sys M sem E).Dead (D, σ, q) := by
  intro hd
  have hw := waits_of_dead hd hF hn ht
  cases hw with
  | @act k' v' κ' hc hne hno =>
    cases Tree.node_act_inj hc
    obtain ⟨O, hOe⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨o, ho⟩ := hO O hOe
    obtain ⟨B, ⟨b, w'⟩, rfl, hdB⟩ := Res.exists_rep_disjoint o (D ∪ supp z.1)
    rw [← Res.mk_inter_supp] at ho
    exact hno (B ∩ supp (b, w')) b w' ⟨O, hOe, ho, Finset.inter_subset_right,
        (hdB.mono_right Finset.subset_union_right).mono_left Finset.inter_subset_left⟩
      ((hdB.mono_right Finset.subset_union_left).mono_left Finset.inter_subset_left)
  | join hc _ => cases Tree.node_act_inj hc
  | acquire hc _ => cases Tree.node_act_inj hc

end Enabled

section Two

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem NbR.proof_pool_two (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (hv₁ : ValidRuns M sem (fun _ => Set.univ) Sp₁ s₁ c₁ p₁)
    (hv₂ : ValidRuns M sem (fun _ => Set.univ) Sp₂ s₂ c₂ p₂)
    (hn₁ : NbR M sem Sp₁ s₁ c₁ p₁) (hn₂ : NbR M sem Sp₂ s₂ c₂ p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸}
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hdom : σ.pool.dom ⊆ {t₁, t₂}) (hout : σ.out.dom = ∅) {q : E.Q}
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) (q' : E.Q) :
    ¬ StuckAt M sem E D σ q q' := by
  rintro ⟨D', σ', hr, hne, hdead⟩
  -- what holds along the runs of a reading
  let PA : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop :=
    fun v => Ok M sem (E.beside M sem fun _ => False) v ∧
      (v.2.1.pool.dom ≠ ∅ → ¬ (sys M sem (E.beside M sem fun _ => False)).Dead v)
  have hPA : ∀ v, PA v → Ok M sem (E.beside M sem fun _ => False) v := fun _ h => h.1
  have hboth : Both M sem E PA PA (D, σ, q) := by
    refine both_two hW hM hE hI hsem hK hfit ht₁ ht₂ hdom hout (fun g₁ hSt hF => ?_)
      (fun g₂ hSt hF => ?_)
    · rintro ⟨D₂, τ, x⟩ hr₂
      exact ⟨(hv₁.valid hW hs₁ hSt hSp₁ hF).sound _ hr₂, fun hne₂ hd₂ =>
        nbR_iff.1 hn₁ _ D _ t₁ σ.toTbl (σ.tok.val t₁) hs₁ hSt hSp₁ hF x ⟨D₂, τ, hr₂, hne₂, hd₂⟩⟩
    · rintro ⟨D₂, τ, x⟩ hr₂
      exact ⟨(hv₂.valid hW hs₂ hSt hSp₂ hF).sound _ hr₂, fun hne₂ hd₂ =>
        nbR_iff.1 hn₂ _ D _ t₂ σ.toTbl (σ.tok.val t₂) hs₂ hSt hSp₂ hF x ⟨D₂, τ, hr₂, hne₂, hd₂⟩⟩
  have hb' := hboth.reach hW hPA hPA hr
  cases hb' with
  | @mk _ _ σ₁ σ₂ τ₁ τ₂ g₁ g₂ _ hJA hJB hA hB hdj =>
    have hdA : (sys M sem (E.beside M sem fun _ => False)).Dead (D', σ₁, (σ₂, g₁, q')) :=
      dead_beside_iff.2 ((Sys3.dead_apart_iff (F := fun _ => False)).1
        ((merge_sim hW hM).dead (R := fun v u => JRel sem E u v) hJA hdead)).1
    have hdB : (sys M sem (E.beside M sem fun _ => False)).Dead (D', τ₁, (τ₂, g₂, q')) :=
      dead_beside_iff.2 ((Sys3.dead_apart_iff (F := fun _ => False)).1
        ((merge_sim hW hM).dead (R := fun v u => JRel sem E u v) hJB hdead)).1
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨e, hae⟩ := FMap.mem_dom_iff.1 ha
    cases hJA with
    | mk hspA _ _ _ _ =>
      cases hJB with
      | mk hspB _ _ _ _ =>
        rcases hspA.left_or_left hspB hdj hae with h | h
        · exact hA.here.2 (fun he => Finset.notMem_empty a
            (he ▸ FMap.mem_dom_of_eq_some h)) hdA
        · exact hB.here.2 (fun he => Finset.notMem_empty a
            (he ▸ FMap.mem_dom_of_eq_some h)) hdB

end Two

section Fork

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem NbR.proof_fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      ValidRuns M sem (fun _ => Set.univ) (fun _ => sem Qf) (insert a D₀)
        (κ (Sum.inr PUnit.unit)) pc ∧
      NbR M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      ValidRuns M sem (fun _ => Set.univ) Sp (insert a D₀) (κ (Sum.inl a)) pp' ∧
      NbR M sem Sp (insert a D₀) (κ (Sum.inl a)) pp') :
    NbR M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p := by
  refine nbR_iff.2 fun E _ D q t T o hD hSt hSp hF q' => ?_
  rintro ⟨D', σ', hr, hne, hdead⟩
  have hV := hv.valid hW hD hSt hSp hF
  -- a run of the pool is before the fork, or goes on from the state after it
  have key : ∀ u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q, (sys M sem E).Reach u u' →
      (∃ T tk out rest, u.2.1 = (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p), tk,
          out, rest⟩ : Cfg 𝔸 S W Fml X) ∧ out.dom = ∅ ∧ StopOk sem Sp (tk.val t)) →
      D₀ ⊆ u.1 → Known E u.1 u.2.1 u.2.2 → Sound M sem E u →
      (∃ T tk out rest, u'.2.1 = (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p), tk,
          out, rest⟩ : Cfg 𝔸 S W Fml X)) ∨ ∀ q'', ¬ (u'.2.1.pool.dom ≠ ∅ ∧
            (sys M sem E).Dead u' ∧ u'.2.2 = q'') := by
    intro u u' h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro ⟨T, tk, out, rest, e, -, -⟩ - - -
      exact Or.inl ⟨T, tk, out, rest, e⟩
    | @head u u₁ htr hrest ih =>
      rintro ⟨T, tk, out, rest, e, hout, hSpt⟩ hDu hKu hGu
      obtain ⟨D₁, σ₁, q₁⟩ := u
      obtain rfl : σ₁ = _ := e
      rcases htr with hs | ⟨acc, hm⟩
      · -- the step of `fork`
        have hK' := hKu.step hW hs
        have hG' := hGu.step hs
        cases hs with
        | @mk _ _ σ₂ _ s B N z hF hs hd =>
          obtain rfl : s = t := Finset.mem_singleton.1 hs.mem_pool
          obtain ⟨pc, pp, pp', z₀, a, T', rfl, rfl, hP, hpc, hj, hap, hao, hact, hz₀, haz, rfl⟩ :=
            hs.fork_inv (FMap.val_single_self _ _)
          have hat : a ≠ s := fun e => hap (e ▸ Finset.mem_singleton_self _)
          have haD : a ∉ D₀ := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self a)
            (Finset.mem_union_left _ (hDu h))
          obtain ⟨-, hjh, rfl⟩ := hact.fork_inv
          have hsub : insert a D₀ ⊆ D₁ ∪ {a} ∪ supp z.1 := by
            intro b hb
            rcases Finset.mem_insert.1 hb with rfl | hb
            · exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_singleton_self _))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hDu hb))
          obtain ⟨hvc, hnc⟩ := hchild a haD pc pp hpc hj
          obtain ⟨hvp, hnp⟩ := hparent a haD pc pp pp' hpc hj hjh
          refine Or.inr fun q'' ⟨hne', hd', hq''⟩ => ?_
          refine NbR.proof_pool_two hW hM hE hI hsem hvc hvp hnc hnp hsub hsub
            (show (Cfg.pool _).val a = some (κ (Sum.inr PUnit.unit), pc) from
              (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _))
            (FMap.val_insert_self _ _ _)
            (by
              intro x hx
              simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.dom_insert, FMap.dom_single,
                Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              tauto)
            hout hK' hG'.here.fits
            (by
              rw [show (Cfg.tok _).val a = some Qf from FMap.val_insert_self _ _ _]
              exact fun _ => subset_rfl)
            (by
              rw [show (Cfg.tok _).val s = tk.val s from FMap.val_insert_of_ne _ hat.symm _]
              exact hSpt)
            q'' ⟨u'.1, u'.2.1, by rw [← hq'']; exact hrest, hne', by rw [← hq'']; exact hd'⟩
      · -- a move of the environment: the pool has its one thread, at `fork`
        have hK' := hKu.move hm
        have hG' := hGu.move hm
        cases hm with
        | @mk _ _ σ₂ _ q₂ B N l z hF hmE hmv hfit hd =>
          have hsub₁ : σ₂.out.dom ⊆ out.dom := hmv.ids.2
          obtain ⟨T₁, tk₁, out₁, rfl, htk, -⟩ :=
            hmv.one (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
          have hto : t ∉ out.dom := by
            rw [hout]
            exact Finset.notMem_empty t
          exact ih ⟨T₁, tk₁, out₁, rest, rfl, Finset.subset_empty.1 (hout ▸ hsub₁),
              by rw [htk hto]; exact hSpt⟩
            (hDu.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hK' hG'
  rcases key _ _ hr ⟨T, tokOne t o, FMap.empty, emp, rfl, rfl,
      by rw [tokOne_val_self]; exact hSp⟩ hD
      (hSt.known (hv.sup.mono (Finset.coe_subset.2 hD))) hV.sound with
    ⟨T', tk', out', rest', e⟩ | h
  · -- before the fork: the step is enabled
    have e' : σ' = _ := e
    subst e'
    have hok := (hV.reach hr).here.1
    obtain ⟨z, hz⟩ := hok.fits
    exact proof_not_dead_thr hz hok.nofault (t := t) (FMap.val_single_self _ _)
      (fun h => ThrKind.noConfusion h) (fun h => ThrKind.noConfusion h) hdead
  · exact h q' ⟨hne, hdead, rfl⟩

end Fork

end Pool

end SSA
