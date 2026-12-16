module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidFork.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem Both.proof_okAt {t a : 𝔸} {Qf : Fml} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Both M sem E (ParentAt M sem E Post Sp t) (ChildAt M sem E Qf a) u) :
    OkAt M sem Post Sp t u.1 u.2.1 := by
  have hok : Ok M sem E u := h.ok (fun _ h => h.1) (fun _ h => h.1)
  cases h with
  | @mk D σ σ₁ σ₂ τ₁ τ₂ g₁ g₂ q hJA hJB hA hB hd =>
    obtain ⟨-, hAt, hnt⟩ := hA _ Relation.ReflTransGen.refl
    obtain ⟨-, hBt⟩ := hB _ Relation.ReflTransGen.refl
    cases hJA with
    | mk hspA _ _ _ _ =>
      cases hJB with
      | mk hspB _ _ _ _ =>
        refine ⟨hok.nofault, fun s x r ho => ?_, fun κ r ht => ?_⟩
        · rcases hspA.left_or_left_out hspB hd ho with h | h
          · exact hAt.out s x r h
          · exact (hBt.out s x r h).2.elim
        · rcases hspA.pool.cases ht with ⟨h, -⟩ | ⟨h, -⟩
          · exact hAt.stop κ r h
          · exact (hnt (FMap.mem_dom_of_eq_some h)).elim

variable [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}

theorem ForkPre.proof_okAt (hP : Precise sem P)
    (hp : ∃ pc pp : Part 𝔸 W Fml, pc ∈ sem P ∧ Join pc pp p)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : ForkPre sem E D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) t p o u) :
    OkAt M sem Post Sp t u.1 u.2.1 := by
  obtain @⟨D, T, tk, out, rest, q, -, -, -, -, hout⟩ := h
  refine ⟨?_, fun s x r ho => ?_, fun κ' r ht => ?_⟩
  · rintro ⟨s, c, p', hs, hf⟩
    have hs' : (FMap.single t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p)).val s = some (c, p') := hs
    by_cases hst : s = t
    · subst hst
      rw [FMap.val_single_self] at hs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
      cases hf with
      | act hc _ _ => cases Tree.node_act_inj hc
      | frame hc _ _ _ _ => cases Tree.node_act_inj hc
      | fork hc hn =>
        cases Tree.node_act_inj hc
        exact hn ⟨hP, hp⟩
      | stop hc _ => cases Tree.node_act_inj hc
      | join hc _ => cases Tree.node_act_inj hc
      | detach hc _ => cases Tree.node_act_inj hc
      | newlock hc _ => cases Tree.node_act_inj hc
      | acquire hc _ => cases Tree.node_act_inj hc
      | release hc _ => cases Tree.node_act_inj hc
      | destroy hc _ => cases Tree.node_act_inj hc
    · rw [FMap.val_single_of_ne hst] at hs'
      cases hs'
  · have hm : s ∈ out.dom := FMap.mem_dom_of_eq_some ho
    rw [hout] at hm
    exact absurd hm (Finset.notMem_empty s)
  · have ht' := (FMap.val_single_self t (Tree.node _ κ, p)).symm.trans ht
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj ht')).1

theorem ForkPre.proof_tr (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      ValidRuns M sem (fun _ => ∅) (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      ValidRuns M sem Post Sp (insert a D₀) (κ (Sum.inl a)) pp')
    (hSp : StopOk sem Sp o) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : ForkPre sem E D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) t p o u)
    (htr : (sys M sem E).tr u u') :
    ForkPre sem E D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) t p o u' ∨
      ∃ a, Both M sem E (ParentAt M sem E Post Sp t) (ChildAt M sem E Qf a) u' := by
  obtain @⟨D, T, tk, out, rest, q, hD, hK, hF, hto, hout⟩ := h
  rcases htr with hstep | ⟨acc, hmove⟩
  · have hK' := hK.step hW hstep
    cases hstep with
    | @mk _ _ σ₁ _ s B N z hF' hs hd =>
      have hfit' : Fits sem σ₁ (E.part q) := hs.fits hF
      obtain rfl : s = t := Finset.mem_singleton.1 hs.mem_pool
      obtain ⟨pc, pp, pp', z₀, a, T', rfl, rfl, -, hpc, hj, hap, hao, hact, -, -, rfl⟩ :=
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
      refine Or.inr ⟨a, both_two (t₁ := s) (t₂ := a) hW hM hE hI hsem hK' hfit'
        (FMap.val_insert_self _ _ _)
        ((FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _))
        (fun x hx => ?_) hout (fun g₁ hS hF₁ => ?_) (fun g₂ hS hF₂ => ?_)⟩
      · have hx' : x ∈ insert s (insert a ({s} : Finset 𝔸)) := hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        tauto
      · have hval := ValidRuns.valid hW (hparent a haD pc pp pp' hpc hj hjh) hsub hS
          (by
            rw [show (Cfg.tok _).val s = tk.val s from FMap.val_insert_of_ne _ hat.symm _, hto]
            exact hSp) hF₁
        intro v' hr
        refine ⟨(hval v' hr).1, (hval v' hr).2, fun hm => ?_⟩
        have hids := (beside_ids_reach hr (fun x hx => by
          rcases Finset.mem_union.1 hx with h | h
          · have h' : x ∈ (insert s (insert a ({s} : Finset 𝔸))).erase s := h
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at h'
            rcases h'.2 with e | e | e
            · exact absurd e h'.1
            · subst e
              exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_singleton_self _))
            · exact absurd e h'.1
          · have h' : x ∈ out.dom := h
            rw [hout] at h'
            exact absurd h' (Finset.notMem_empty x))).2.2 s (Finset.mem_union_left _ hm) hS.id
        rcases Finset.mem_union.1 hids with h | h
        · have h' : s ∈ (insert s (insert a ({s} : Finset 𝔸))).erase s := h
          exact (Finset.notMem_erase s _) h'
        · have h' : s ∈ out.dom := h
          rw [hout] at h'
          exact absurd h' (Finset.notMem_empty s)
      · have hval := ValidRuns.valid hW (hchild a haD pc pp hpc hj) hsub hS
          (by
            rw [show (Cfg.tok _).val a = some Qf from FMap.val_insert_self _ _ _]
            exact fun _ => subset_rfl) hF₂
        exact fun v' hr => hval v' hr
  · have hK' := hK.move hmove
    cases hmove with
    | @mk _ _ σ₁ _ q' B N l z hF' hmE hmv hfit hd =>
      obtain ⟨T₁, tk₁, out₁, rfl, htk, -⟩ := hmv.one (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      have hto' : t ∉ out.dom := by
        rw [hout]
        exact Finset.notMem_empty t
      have hout₁ : out₁.dom = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hx
        have hm : x ∈ out.dom := FMap.mem_dom_of_eq_some (hmv.out_sub he)
        rw [hout] at hm
        exact absurd hm (Finset.notMem_empty x)
      exact Or.inl (ForkPre.mk (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        hK' hfit ((htk hto').trans hto) hout₁)

theorem ValidRuns.proof_fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsup : Supports (↑D₀ : Set 𝔸) (Tree.node _ κ))
    (hP : Precise sem P) (hp : ∃ pc pp : Part 𝔸 W Fml, pc ∈ sem P ∧ Join pc pp p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      ValidRuns M sem (fun _ => ∅) (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      ValidRuns M sem Post Sp (insert a D₀) (κ (Sum.inl a)) pp') :
    ValidRuns M sem Post Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p := by
  refine ⟨hsup, fun E _ D₁ q t T o hD hSt hSp hF D' σ' q' hr => ?_⟩
  have key : ∀ u', (sys M sem E).Reach (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p o, q)
      u' → ForkPre sem E D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) t p o u' ∨
        ∃ a, Both M sem E (ParentAt M sem E Post Sp t) (ChildAt M sem E Qf a) u' := by
    intro u' hr
    induction hr with
    | refl =>
      exact Or.inl (ForkPre.mk hD (hSt.known (hsup.mono (Finset.coe_subset.2 hD))) hF
        (tokOne_val_self t o) rfl)
    | tail _ ht ih =>
      rcases ih with h | ⟨a, h⟩
      · exact h.proof_tr hW hM hE hI hsem hchild hparent hSp ht
      · exact Or.inr ⟨a, h.tr hW (fun _ h => h.1) (fun _ h => h.1) ht⟩
  rcases key _ hr with h | ⟨a, h⟩
  · exact h.proof_okAt hP hp
  · exact h.proof_okAt

end Pool

end SSA
