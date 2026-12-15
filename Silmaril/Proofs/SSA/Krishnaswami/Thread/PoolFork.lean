module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFork.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem MRel.proof_refl {β : Type*} {r : β → β → Prop} (hr : ∀ x, r x x) (m : FMap 𝔸 β) :
    MRel r m m := fun a => by
  cases h : m.val a with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some x => exact Or.inr ⟨x, x, rfl, rfl, hr x⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_fork_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {P Q : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) :
    ∃ (pc pp pp' z : Part 𝔸 W Fml) (a : 𝔸) (T' : Tbl 𝔸 W Fml), B = {a} ∧ N = {a} ∧
      Precise sem P ∧ pc ∈ sem P ∧ Join pc pp p ∧ a ∉ σ.pool.dom ∧ a ∉ σ.out.dom ∧
      TAct sem σ.toTbl pp (.fork a Q) T' pp' ∧ BigJoin (σ.part g) σ.slots z ∧
      a ∉ z.2.2.2.dom ∧
      σ₁ = (((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr s (κ (Sum.inl a))
        pp').setTok a Q := by
  cases h with
  | @fork P₁ Q₁ κ₁ p₁ pc pp pp' z a T' ht hP hpc hsplit hap hao hact hz haz =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨pc, pp, pp', z, a, T', rfl, rfl, hP, hpc, hsplit, hap, hao, hact, hz, haz, rfl⟩
  | ret ht =>
    exact (Tree.ret_ne_node _ _ _
      (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1).elim
  | base ht _ _ _ _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | stop ht _ _ _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | stopRest ht _ _ _ _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | join ht _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | detach ht _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | newlock ht _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | acquire ht _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | release ht _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | destroy ht _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_one {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} {σ₁ : Cfg 𝔸 S W Fml X}
    (h : Move sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g l σ₁ g')
    (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml) (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)),
      σ₁ = ⟨T₁, FMap.single t (c, p), tk₁, out₁, rest⟩ ∧ (t ∉ out.dom → tk₁.val t = tk.val t) ∧
      Move sem (⟨T, FMap.single t (c', p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g l
        ⟨T₁, FMap.single t (c', p), tk₁, out₁, rest⟩ g' := by
  cases h with
  | quiet h => exact ⟨T, tk, out, rfl, fun _ => rfl, .quiet h⟩
  | node hact hn => exact ⟨_, tk, out, rfl, fun _ => rfl, .node hact hn⟩
  | cont ho hr hj =>
    exact ⟨T, _, _, rfl, fun ht => FMap.val_erase_of_ne _ fun e =>
      ht (e ▸ FMap.mem_dom_of_eq_some ho), .cont ho hr hj⟩

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem LeS.proof_poolLe₂ (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : LeS M sem Sp₁ s₁ c₁ c₁' p₁) (h₂ : LeS M sem Sp₂ s₂ c₂ c₂' p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂)) {q : E.Q}
    (hK : Known E D σ q) (hG : Good M sem D σ (E.part q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    PoolLe M sem E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q :=
  (h₁.poolLe hW hM hE hI hsem hs₁ ht₁ hK hG hSp₁).trans
    (h₂.poolLe hW hM hE hI hsem hs₂
      (show (σ.setThr t₁ c₁' p₁).pool.val t₂ = some (c₂, p₂) from
        (FMap.val_insert_of_ne _ hne _).trans ht₂)
      (hK.setThr ht₁ (h₁.safe'.supports.mono (Finset.coe_subset.2 hs₁)))
      (hG.setThr ht₁ h₁.safe' hs₁ hSp₁) hSp₂)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_prel_one (T : Tbl 𝔸 W Fml) (t : 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (tk : FMap 𝔸 Fml) (out : FMap 𝔸 (X × Part 𝔸 W Fml))
    (rest : Part 𝔸 W Fml) :
    PRel (fun _ _ => True) Eq (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X)
      ⟨T, FMap.single t (c', p), tk, out, rest⟩ :=
  ⟨rfl, rfl, MRel.single t ⟨trivial, rfl⟩, MRel.proof_refl (fun _ => ⟨rfl, rfl⟩) out, rfl⟩

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸} {P Qf : Fml}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {t : 𝔸} {p : Part 𝔸 W Fml}

theorem proof_fork_until (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      LeS M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      LeS M sem Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    (sys M sem E).Until (sys M sem E)
      (ForkSt M sem E Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
        (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') t p)
      (fun u v => v.1 = u.1 ∧ v.2.2 = u.2.2 ∧ PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2) where
  step := by
    rintro u v u' hR hstep
    obtain @⟨D, T, tk, out, rest, q, hD, hK, hG, hSp⟩ := hR
    have hK' := hK.step hW hstep
    have hG' := hstep.good hG
    have hR₀ := proof_prel_one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p tk out rest
    cases hstep with
    | @mk _ _ σ₁ _ s B N z hF hs hd =>
      obtain rfl : s = t := Finset.mem_singleton.1 hs.mem_pool
      obtain ⟨pc, pp, pp', z₀, a, T', rfl, rfl, hP, hpc, hj, hap, hao, hact, hz₀, haz, rfl⟩ :=
        hs.proof_fork_inv (FMap.val_single_self _ _)
      have hat : a ≠ s := fun e => hap (e ▸ Finset.mem_singleton_self _)
      have haD : a ∉ D₀ := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self a)
        (Finset.mem_union_left _ (hD h))
      obtain ⟨-, hjh, rfl⟩ := hact.fork_inv
      have hsub : insert a D₀ ⊆ D ∪ {a} ∪ supp z.1 := by
        intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD hb))
      refine ⟨(D ∪ {a} ∪ supp z.1, _, q),
        EStep.mk (hR₀.fitsAt hF) (Step.fork (FMap.val_single_self _ _) hP hpc hj hap hao
          (show TAct sem T pp (.fork a Qf) (T.thIns a (Qf, .running)) pp' from hact)
          (by rw [hR₀.part_eq, hR₀.slots_eq]; exact hz₀) haz) hd,
        Or.inr ⟨rfl, rfl, ?_⟩⟩
      have key := LeS.proof_poolLe₂ hW hM hE hI hsem (hchild a haD pc pp hpc hj)
        (hparent a haD pc pp pp' hpc hj hjh) hsub hsub hat.symm
        (show (Cfg.pool _).val a = some (κ (Sum.inr PUnit.unit), pc) from
          (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _))
        (FMap.val_insert_self _ _ _) hK' hG'
        (by
          rw [show (Cfg.tok _).val a = some Qf from FMap.val_insert_self _ _ _]
          exact fun _ => subset_rfl)
        (by
          rw [show (Cfg.tok _).val s = tk.val s from FMap.val_insert_of_ne _ hat.symm _]
          exact hSp)
      convert key using 1
      refine congrArg (fun pl => (⟨T.thIns a (Qf, .running), pl, tk.insert a Qf, out, rest⟩ :
        Cfg 𝔸 S W Fml X)) (FMap.ext_val (funext fun b => ?_))
      simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.val_insert, FMap.val_single]
      split_ifs <;> rfl
  move := by
    rintro u v acc u' hR hmove
    obtain @⟨D, T, tk, out, rest, q, hD, hK, hG, hSp⟩ := hR
    have hK' := hK.move hmove
    have hG' := hmove.good hG
    have hR₀ := proof_prel_one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p tk out rest
    cases hmove with
    | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit hd =>
      obtain ⟨T₁, tk₁, out₁, rfl, htk, hm'⟩ := hmv.proof_one (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ')
      have hto : t ∉ out.dom := fun hm => Finset.disjoint_left.1 hF.out
        (Finset.mem_singleton_self t) hm
      refine ⟨acc, (D ∪ N ∪ supp z.1, _, q'),
        EMove.mk (hR₀.fitsAt hF) hmE hm' ((proof_prel_one _ _ _ _ _ _ _ _).fits_iff.2 hfit) hd,
        fun e => e, Or.inl ?_⟩
      exact ForkSt.mk (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        hK' hG' (by rw [htk hto]; exact hSp)
  bot := by
    rintro _ _ ⟨-, -, -, -⟩ ⟨s, p₁, hs⟩
    by_cases hst : s = t
    · subst hst
      rw [show (FMap.single s _).val s = _ from FMap.val_single_self _ _] at hs
      exact (Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj hs)).1.symm).elim
    · rw [show (FMap.single t _).val s = none from FMap.val_single_of_ne hst _] at hs
      cases hs

theorem LeS.proof_fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      LeS M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      LeS M sem Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    LeS M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p := by
  refine ⟨hs, hs', showsLeS_iff.2 fun E _ D q t T o hD hSt hSp hF => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := PoolLe.of_until
    (proof_fork_until (E := E) (t := t) hW hM hE hI hsem hchild hparent)
    (by
      rintro _ _ ⟨-, -, -, -⟩
      exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩)
    (fun u v h => h)
    (ForkSt.mk hD (hSt.known (hs.supports.mono (Finset.coe_subset.2 hD)))
      (good_one_of_safeD hs hD hSp hF) (by rw [tokOne_val_self]; exact hSp))
  exact ⟨h1, h2, h3, h4⟩

end Pool

end SSA
