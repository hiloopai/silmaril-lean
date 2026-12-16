module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Pullback.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms

/-!
# Fork congruence on the no-fault domain

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§§4.2, 4.11–4.12 (O2), revision `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
See `NOTICES/KrishnaswamiSSA`. Adapted from Krishnaswami's P4 proof
in `SC/Thread/PoolFork.lean`. The proof of the extra observations and
the use of finite coverage to obtain the intermediate invariant are new.
-/

public section

universe u

namespace SSA.Refinement.NoFault.BridgeProofs

open Nom SepAlg Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {tests : Set (Test A S W F X)} {E : Pool.Env A W F X}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem until_order
    {R Sw : Finset A × Cfg A S W F X × E.Q → Finset A × Cfg A S W F X × E.Q → Prop}
    (h : (sys M sem E).Until (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (extra : ∀ u v, R u v → ∀ H ∈ tests, u.2.1.pool.dom ≠ ∅ → ¬ u.2.1.AtBot →
      H u.2.1 (Disabled (sys M sem E) u) → At M sem H E v.1 v.2.1 v.2.2 u.2.2)
    (switch : ∀ u v, Sw u v → v.1 = u.1 ∧ v.2.2 = u.2.2 ∧
      PoolOrder M sem tests E u.1 u.2.1 v.2.1 u.2.2)
    {D : Finset A} {σ σ' : Cfg A S W F X} {q : E.Q} (hr : R (D, σ, q) (D, σ', q)) :
    PoolOrder M sem tests E D σ σ' q := by
  obtain ⟨e, c, d, i⟩ := PoolLe.of_until h hq (fun u v sw =>
    ⟨(switch u v sw).1, (switch u v sw).2.1, (switch u v sw).2.2.base⟩) hr
  refine ⟨⟨e, c, d, i⟩, ?_⟩
  rintro H hH q' ⟨K, τ, run, live, nb, obs⟩
  rcases h.reach hr run with ⟨v, pre, rel⟩ | ⟨u, v, pre, sw, tail⟩
  · obtain ⟨L, ρ, hit, facts⟩ := extra _ _ rel H hH live nb obs
    exact ⟨L, ρ, pre.trans hit, facts⟩
  · obtain ⟨eqD, eqq, cmp⟩ := switch _ _ sw
    have hit := cmp.extra H hH q' ⟨K, τ, tail, live, nb, obs⟩
    rw [← eqD, ← eqq] at hit
    obtain ⟨L, ρ, post, facts⟩ := hit
    exact ⟨L, ρ, pre.trans post, facts⟩

private inductive Pending (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    [MulAction (FinPerm A) E.Q] (Sp : Finset A → Set (Part A W F)) (D₀ : Finset A)
    (c c' : Tree (thrSigF A F S).R X) (t : A) (p : Part A W F) :
    Finset A × Cfg A S W F X × E.Q → Finset A × Cfg A S W F X × E.Q → Prop
  | mk {D : Finset A} {T : Tbl A W F} {tk : FMap A F} {out : FMap A (X × Part A W F)}
      {rest : Part A W F} {q : E.Q} :
      D₀ ⊆ D → Known E D (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg A S W F X) q →
      Fits sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg A S W F X) (E.part q) →
      Free M sem E (D, ⟨T, FMap.single t (c, p), tk, out, rest⟩, q) →
      Free M sem E (D, ⟨T, FMap.single t (c', p), tk, out, rest⟩, q) →
      StopOk sem Sp (tk.val t) →
      Pending M sem E Sp D₀ c c' t p (D, ⟨T, FMap.single t (c, p), tk, out, rest⟩, q)
        (D, ⟨T, FMap.single t (c', p), tk, out, rest⟩, q)

variable {Sp : Finset A → Set (Part A W F)} {D₀ : Finset A} {P Qf : F}
  {κ κ' : (thrSigF A F S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF A F S).R X}
  {t : A} {p : Part A W F}

variable [MulAction (FinPerm A) E.Q]

private theorem fork_until (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hf : Factors tests)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      NoFault.Order M sem tests (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      NoFault.Order M sem tests Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    (sys M sem E).Until (sys M sem E)
      (Pending M sem E Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
        (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') t p)
      (fun u v => v.1 = u.1 ∧ v.2.2 = u.2.2 ∧ PoolOrder M sem tests E u.1 u.2.1 v.2.1 u.2.2) where
  step := by
    rintro u v u' hR hstep
    obtain @⟨D, T, tk, out, rest, q, hD, hK, fit, low, high, hSp⟩ := hR
    have hK' := hK.step hW hstep
    have hR₀ := prel_one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p tk out rest
    cases hstep with
    | @mk _ _ σ₁ _ s B N z hF hs hd =>
      obtain rfl : s = t := Finset.mem_singleton.1 hs.mem_pool
      obtain ⟨pc, pp, pp', z₀, a, T', rfl, rfl, hP, hpc, hj, hap, hao, hact, hz₀, haz, rfl⟩ :=
        hs.fork_inv (FMap.val_single_self _ _)
      have hat : a ≠ s := fun e => hap (e ▸ Finset.mem_singleton_self _)
      have haD : a ∉ D₀ := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self a)
        (Finset.mem_union_left _ (hD h))
      obtain ⟨-, hjh, rfl⟩ := hact.fork_inv
      have hsub : insert a D₀ ⊆ D ∪ {a} ∪ supp z.1 := by
        intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD hb))
      let next := fun k : (thrSigF A F S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF A F S).R X =>
        let before : Cfg A S W F X := ⟨T, FMap.single s (Tree.node ⟨.inr .fork, (P, Qf)⟩ k, p),
          tk, out, rest⟩
        ((((before.setThr a (k (.inr PUnit.unit)) pc).withTbl (T.thIns a (Qf, .running))).setThr s
          (k (.inl a)) pp').setTok a Qf)
      have step' : (sys M sem E).step
          (D, ⟨T, FMap.single s (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ', p), tk, out, rest⟩, q)
          (D ∪ {a} ∪ supp z.1, next κ', q) :=
        EStep.mk (hR₀.fitsAt hF) (Step.fork (FMap.val_single_self _ _) hP hpc hj hap hao
          (show TAct sem T pp (.fork a Qf) (T.thIns a (Qf, .running)) pp' from hact)
          (by rw [hR₀.part_eq, hR₀.slots_eq]; exact hz₀) haz) hd
      have patch : ((next κ).setThr a (κ' (.inr PUnit.unit)) pc).setThr s (κ' (.inl a)) pp' =
          next κ' := by
        refine congrArg (fun pl => (⟨T.thIns a (Qf, .running), pl, tk.insert a Qf, out, rest⟩ :
          Cfg A S W F X)) (FMap.ext_val (funext fun b => ?_))
        simp only [next, Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.val_insert, FMap.val_single]
        split_ifs <;> rfl
      refine ⟨_, step', .inr ⟨rfl, rfl, ?_⟩⟩
      have key := NoFault.Order.poolLe₂ hW hM hE hI hsem hf (σ := next κ)
        (hchild a haD pc pp hpc hj) (hparent a haD pc pp pp' hpc hj hjh) hsub hsub hat.symm
        ((FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _))
        (FMap.val_insert_self _ _ _) hK' (hs.fits fit) (by rw [patch]; exact high.reach (.step step'))
        (by
          rw [show (next κ).tok.val a = some Qf from FMap.val_insert_self _ _ _]
          exact fun _ => subset_rfl)
        (by
          rw [show (next κ).tok.val s = tk.val s from FMap.val_insert_of_ne _ hat.symm _]
          exact hSp)
      rw [patch] at key
      exact key.2.2
  move := by
    rintro u v acc u' hR hmove
    obtain @⟨D, T, tk, out, rest, q, hD, hK, fit, low, high, hSp⟩ := hR
    have hK' := hK.move hmove
    have low' := low.reach (.move hmove)
    have hR₀ := prel_one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p tk out rest
    cases hmove with
    | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit hd =>
      obtain ⟨T₁, tk₁, out₁, rfl, htk, hm'⟩ := hmv.one (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ')
      have hto : t ∉ out.dom := fun hm => Finset.disjoint_left.1 hF.out
        (Finset.mem_singleton_self t) hm
      have move' : (sys M sem E).move
          (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ', p), tk, out, rest⟩, q) acc
          (D ∪ N ∪ supp z.1, ⟨T₁, FMap.single t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ', p),
            tk₁, out₁, rest⟩, q') :=
        EMove.mk (hR₀.fitsAt hF) hmE hm' ((prel_one _ _ _ _ _ _ _ _).fits_iff.2 hfit) hd
      exact ⟨acc, _, move', id, .inl (.mk (hD.trans
        (Finset.subset_union_left.trans Finset.subset_union_left)) hK' hfit low'
        (high.reach (.move move')) (by rw [htk hto]; exact hSp))⟩
  bot := by
    rintro _ _ ⟨_, _, _, _, _, _⟩ ⟨s, p₁, hs⟩
    by_cases hst : s = t
    · subst hst
      rw [show (FMap.single s _).val s = _ from FMap.val_single_self _ _] at hs
      exact (Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj hs)).1.symm).elim
    · rw [show (FMap.single t _).val s = none from FMap.val_single_of_ne hst _] at hs
      cases hs

theorem fork (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hf : Factors tests) (hd : ∀ H ∈ tests, ∀ τ b, H τ b → b)
    (hs : Domain M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hs' : Domain M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      NoFault.Order M sem tests (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      NoFault.Order M sem tests Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    NoFault.Order M sem tests Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p := by
  refine ⟨hs, hs', ?_⟩
  intro E _ D q t T o sub start tok fit
  have sim := fork_until (E := E) (t := t) hW hM hE hI hsem hf hchild hparent
  apply until_order sim
  · rintro _ _ ⟨_, _, _, _, _, _⟩
    exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  · rintro _ _ ⟨_, _, ⟨z, fits⟩, free, _, _⟩ H hH _ nb test
    have dead := hd H hH _ _ test
    have wait := (LocalOutcomes.dead_iff fits (free_iff_no_lFault.mp free _ (.refl _))).mp
      ⟨nb, dead⟩
    exact (LocalOutcomes.waits_node.mp (wait.1 t _ p (FMap.val_single_self _ _))).elim
  · exact fun _ _ h => h
  · exact .mk sub (start.known (hs.supports.mono sub)) fit
      (hs.free E D q t T o sub start tok fit)
      (hs'.free E D q t T o sub start tok (fits_one_iff.mp fit))
      (by rw [tokOne_val_self]; exact tok)

theorem domain_fork (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (support : Supports (↑D₀ : Set A) (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ : Tree (thrSigF A F S).R X))
    (precise : Precise sem P) (split : ∃ pc pp, pc ∈ sem P ∧ Join pc pp p)
    (child : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      Domain M sem (fun _ => sem Qf) (insert a D₀) (κ (.inr PUnit.unit)) pc)
    (parent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      Domain M sem Sp (insert a D₀) (κ (.inl a)) pp') :
    Domain M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p := by
  refine ⟨support, ?_⟩
  intro E _ B q t T o sub start tok fit
  let c : Tree (thrSigF A F S).R X := Tree.node ⟨.inr .fork, (P, Qf)⟩ κ
  -- Stay at the fork through arbitrary environment moves. Switch to the
  -- unit cover invariant once the unique live thread steps.
  let I := fun u : Finset A × Cfg A S W F X × E.Q => Free M sem E u ∨
    D₀ ⊆ u.1 ∧ Known E u.1 u.2.1 u.2.2 ∧ u.2.1.pool = FMap.single t (c, p) ∧
      u.2.1.out.dom = ∅ ∧ StopOk sem Sp (u.2.1.tok.val t)
  apply Free.coind (I := I)
  · refine .inr ⟨sub, start.known (support.mono sub), rfl, rfl, ?_⟩
    change StopOk sem Sp ((tokOne t o).val t)
    rwa [tokOne_val_self]
  · rintro u (free | ⟨_, _, pool, _⟩)
    · exact free.now
    · rintro ⟨s, d, r, ht, bad⟩
      rw [pool] at ht
      have eq : s = t := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some ht)
      rw [eq, FMap.val_single_self] at ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
      exact LocalOutcomes.threadFault_node.mp bad ⟨precise, split⟩
  · rintro u w (free | ⟨hD, hk, pool, out, ho⟩) tr
    · exact .inl (free.reach (.single tr))
    have hk' := Known.reach hW (.single tr) hk
    rcases tr with st | ⟨acc, mv⟩
    · cases st with
      | @mk D σ τ q s B N z hF hs hd =>
        have hm := hs.mem_pool
        rw [pool] at hm
        have eq : s = t := Finset.mem_singleton.mp hm
        subst s
        have ht : σ.pool.val t = some (c, p) := by rw [pool, FMap.val_single_self]
        obtain ⟨pc, pp, pp', _, a, T', rfl, rfl, _, hpc, hj, hap, _, hact, _, _, rfl⟩ :=
          hs.fork_inv ht
        have ne : a ≠ t := fun e => hap (e ▸ FMap.mem_dom_of_eq_some ht)
        have fresh : a ∉ D₀ := fun h => Finset.disjoint_left.mp hd (Finset.mem_singleton_self a)
          (Finset.mem_union_left _ (hD h))
        have incl : insert a D₀ ⊆ D ∪ {a} ∪ supp z.1 :=
          Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_singleton_self a))) (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        obtain ⟨_, handle, _⟩ := hact.fork_inv
        refine .inl (Free.of_domains hW hM hE hI hsem hk' (hs.fits ⟨z, hF⟩)
          ⟨t, Finset.mem_insert_self _ _⟩ out ?_)
        intro i d r hi
        change ((σ.pool.insert a _).insert t _).val i = _ at hi
        change ∃ Sp', StopOk sem Sp' ((σ.tok.insert a Qf).val i) ∧ _
        by_cases e : i = t
        · subst i
          rw [FMap.val_insert_self] at hi
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
          rw [FMap.val_insert_of_ne _ ne.symm]
          exact ⟨Sp, ho, (parent a fresh pc pp pp' hpc hj handle).weaken incl (fun _ => subset_rfl)⟩
        · rw [FMap.val_insert_of_ne _ e] at hi
          by_cases k : i = a
          · subst i
            rw [FMap.val_insert_self] at hi
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
            rw [FMap.val_insert_self]
            exact ⟨fun _ => sem Qf, fun _ => subset_rfl,
              (child a fresh pc pp hpc hj).weaken incl (fun _ => subset_rfl)⟩
          · rw [FMap.val_insert_of_ne _ k, pool, FMap.val_single_of_ne e] at hi
            cases hi
    · cases mv with
      | @mk D σ τ q q' B N l z hF _ move _ _ =>
        have ht : t ∈ σ.pool.dom := by rw [pool]; exact Finset.mem_singleton_self _
        refine .inr ⟨hD.trans (Finset.subset_union_left.trans Finset.subset_union_left),
          hk', move.pool_eq.trans pool, ?_, ?_⟩
        · apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨⟨x, r⟩, h⟩ := FMap.mem_dom_iff.mp hi
          have old := FMap.mem_dom_of_eq_some (move.out_sub h)
          rw [out] at old
          exact Finset.notMem_empty _ old
        · rw [move.tok_of hF.out ht]
          exact ho

end SSA.Refinement.NoFault.BridgeProofs
