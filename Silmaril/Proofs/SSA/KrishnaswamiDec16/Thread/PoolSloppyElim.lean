module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyElim.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyElim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

theorem proof_gbudUp_sim {G : Finset 𝔸} (hFm : E.Marks F G) :
    Sys.Sim (gsys M sem E F) (gsys M sem E F) (GBudUp (S := S) E F) where
  step _ _ _ _ hs := hs.elim
  bot _ _ _ hb := hb.elim
  move := by
    rintro ⟨D, σ, b, K, q⟩ ⟨D', σ', b₀, y⟩ acc u₂ ⟨hF, e1, e2, e3⟩ hm
    obtain rfl : D = D' := e1.symm
    obtain rfl : σ = σ' := e2.symm
    obtain rfl : y = (K, q) := e3
    rcases hm with hm | hm
    · cases hm with
      | mk hx hF₁ hs hd hb hacc =>
        exact ⟨acc, (_, _, (b₀, _, _)),
          Or.inl (GThr.mk hx hF₁ hs hd (BudStep.free fun h => h.2 hF) hacc), id, hF, rfl, rfl,
          rfl⟩
      | bot ht hacc =>
        exact ⟨acc, (_, _, (b₀, _, _)), Or.inl (GThr.bot ht hacc), id, hF, rfl, rfl, rfl⟩
    · obtain ⟨D₂, σ₂, b₂, K₂, q₂⟩ := u₂
      cases hm with
      | mk hF₁ hmE hmv hfit hd =>
        obtain ⟨hmq, hK, -⟩ := hmE
        refine ⟨acc, (_, σ₂, ((if acc = true then none else b₀), K₂, q₂)), Or.inr ?_, id,
          hFm.move _ _ _ _ _ _ hF hmq, rfl, rfl, rfl⟩
        exact EMove.mk (part := E.ghost.part)
          (mv := fun x B N l x' => E.ghost.move x B N l acc x')
          (q := (b₀, K, q)) (q' := ((if acc = true then none else b₀), K₂, q₂)) hF₁
          ⟨hmq, hK, rfl⟩ hmv hfit hd

theorem BGe.proof_pred {k : ℕ} {b : Option ℕ} (h : BGe (k + 1) b) : BGe k b :=
  fun j e => Nat.le_of_succ_le (h j e)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem BudStep.proof_exists_ge (cost : Prop) {k : ℕ} {b : Option ℕ} (h : BGe (k + 1) b) :
    ∃ b', BudStep cost b b' ∧ BGe k b' := by
  by_cases hc : cost
  · cases b with
    | none => exact ⟨none, BudStep.unb, fun j e => by cases e⟩
    | some j =>
      have hj := h j rfl
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact ⟨some j', BudStep.dec hc, fun i e => by
        cases e
        omega⟩
  · exact ⟨b, BudStep.free hc, h.proof_pred⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_gsys_move_budget {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} {acc : Bool}
    (hm : (gsys M sem E F).move u acc u') {k : ℕ} {b₀ : Option ℕ} (hb₀ : BGe (k + 1) b₀) :
    ∃ b₀', BGe k b₀' ∧
      (gsys M sem E F).move (u.1, u.2.1, (b₀, u.2.2.2)) acc (u'.1, u'.2.1, (b₀', u'.2.2.2)) := by
  rcases hm with hm | hm
  · cases hm with
    | @mk D σ σ₀ σ' b b' K q t B N z _ hx hF₁ hs hd hb hacc =>
      obtain ⟨b₀', hbs, hge⟩ := BudStep.proof_exists_ge (AtThr σ t ∧ ¬ F q) hb₀
      exact ⟨b₀', hge, Or.inl (GThr.mk hx hF₁ hs hd hbs hacc)⟩
    | bot ht hacc => exact ⟨b₀, hb₀.proof_pred, Or.inl (GThr.bot ht hacc)⟩
  · obtain ⟨D₂, σ₂, b₂, K₂, q₂⟩ := u'
    obtain ⟨D, σ, b, K, q⟩ := u
    cases hm with
    | mk hF₁ hmE hmv hfit hd =>
      obtain ⟨hmq, hK, -⟩ := hmE
      refine ⟨if acc = true then none else b₀, ?_, Or.inr ?_⟩
      · cases acc
        · exact hb₀.proof_pred
        · exact fun j e => by cases e
      · exact EMove.mk (part := E.ghost.part)
          (mv := fun x B N l x' => E.ghost.move x B N l acc x')
          (q := (b₀, K, q)) (q' := ((if acc = true then none else b₀), K₂, q₂)) hF₁
          ⟨hmq, hK, rfl⟩ hmv hfit hd

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_gsys_reach_budget {u u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    (hr : (gsys M sem E F).Reach u u₁) :
    ∃ k, ∀ b₀, BGe k b₀ → ∃ b₁, (gsys M sem E F).Reach (u.1, u.2.1, (b₀, u.2.2.2))
      (u₁.1, u₁.2.1, (b₁, u₁.2.2.2)) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun b₀ _ => ⟨b₀, Sys.Reach.refl _⟩⟩
  | head ht _ ih =>
    obtain ⟨k, hk⟩ := ih
    rcases ht with hs | ⟨acc, hm⟩
    · exact hs.elim
    · refine ⟨k + 1, fun b₀ hb₀ => ?_⟩
      obtain ⟨b₀', hge, hm'⟩ := proof_gsys_move_budget hm hb₀
      obtain ⟨b₁, hr₁⟩ := hk b₀' hge
      exact ⟨b₁, (Sys.Reach.move hm').trans hr₁⟩

theorem proof_gsys_inf_bounded {G : Finset 𝔸} (hFm : E.Marks F G) {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {b : Option ℕ} {K : KMap 𝔸} {q : E.Q}
    (hi : (gsys M sem E F).Inf (D, σ, (b, K, q))) :
    ∃ k, (gsys M sem E F).Inf (D, σ, (some k, K, q)) := by
  obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hi.unfold
  obtain ⟨k, hk⟩ := proof_gsys_reach_budget hr
  obtain ⟨b₁, hr₁⟩ := hk (some k) fun j e => by
    cases e
    exact le_rfl
  refine ⟨k, Sys.Inf.of_reach hr₁ ?_⟩
  rcases hm with hm | hm
  · cases hm with
    | @mk D₁ σ₁ σ₀ σ' b₁' b' K₁ q₁ t B N z _ hx hF₁ hs hd hb hacc =>
      have hF : F q₁ := hacc rfl
      have hR : GBudUp (S := S) E F (D₁ ∪ N ∪ supp z.1, σ', (b', K₁.add t B, q₁))
          (D₁ ∪ N ∪ supp z.1, σ', (b₁, K₁.add t B, q₁)) := ⟨hF, rfl, rfl, rfl⟩
      exact Sys.Inf.of_move (S := gsys M sem E F)
        (Or.inl (GThr.mk hx hF₁ hs hd (BudStep.free fun h => h.2 hF) hacc))
        ((proof_gbudUp_sim hFm).inf hR hi₂)
    | @bot D₁ σ₁ x₁ t p _ ht hacc =>
      have hR : GBudUp (S := S) E F (D₁, σ₁, x₁) (D₁, σ₁, (b₁, x₁.2)) :=
        ⟨hacc rfl, rfl, rfl, rfl⟩
      exact (proof_gbudUp_sim hFm).inf hR hi₂
  · obtain ⟨D₂, σ₂, b₂, K₂, q₂⟩ := u₂
    obtain ⟨D₁, σ₁, b₁', K₁, q₁⟩ := u₁
    cases hm with
    | mk hF₁ hmE hmv hfit hd =>
      obtain ⟨hmq, hK, hb⟩ := hmE
      obtain rfl : b₂ = none := hb
      exact Sys.Inf.of_move (S := gsys M sem E F) (Or.inr (EMove.mk (part := E.ghost.part)
        (mv := fun x B N l x' => E.ghost.move x B N l true x')
        (q := (b₁, K₁, q₁)) (q' := (none, K₂, q₂)) hF₁ ⟨hmq, hK, rfl⟩ hmv hfit hd)) hi₂

theorem Comes.proof_of_reach {x x' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (markSys M sem E F).Reach x x') (h : Comes M sem E F x') : Comes M sem E F x := by
  obtain ⟨x₁, x₂, hr', hm, hinv⟩ := h
  exact ⟨x₁, x₂, hr.trans hr', hm, hinv⟩

theorem proof_gmove_real (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D Dr : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {k : ℕ} {K : KMap 𝔸} {q : E.Q} {acc : Bool}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} (hDr : Dr ⊆ D) (hFm : E.Marks F D)
    (hG : GInv M sem E (D, σ, (some k, K, q)))
    (hm : (gsys M sem E F).move (D, σ, (some k, K, q)) acc u')
    (hi : (gsys M sem E F).Inf u')
    (ih : ∀ j, j < k → ∀ x, EInv M sem E F (some j) x → Comes M sem E F x) :
    Comes M sem E F (Dr, σ, q) ∨
      (acc = false ∧ ∃ x' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q,
        (markSys M sem E F).Reach (Dr, σ, q) x' ∧ x'.1 ⊆ u'.1 ∧ u'.2.1 = x'.2.1 ∧
        u'.2.2.2.2 = x'.2.2 ∧ u'.2.2.1 = some k ∧ E.Marks F u'.1 ∧ GInv M sem E u') := by
  have hG' : GInv M sem E u' := hG.move hW hm
  rcases hm with hm | hm
  · cases hm with
    | @mk _ _ σ₀ σ' _ b' _ _ t B N z _ hx hF₁ hs hd hb hacc =>
      have hd' : Disjoint B (Dr ∪ supp z.1) :=
        hd.mono_right (Finset.union_subset_union_left hDr)
      have hsub : Dr ∪ N ∪ supp z.1 ⊆ D ∪ N ∪ supp z.1 :=
        Finset.union_subset_union_left (Finset.union_subset_union_left hDr)
      have hDD : D ⊆ D ∪ N ∪ supp z.1 :=
        Finset.subset_union_left.trans Finset.subset_union_left
      cases hx with
      | same =>
        have hst : (sys M sem E).step (Dr, σ, q) (Dr ∪ N ∪ supp z.1, σ', q) :=
          EStep.mk hF₁ hs hd'
        have hinv : EInv M sem E F b' (Dr ∪ N ∪ supp z.1, σ', q) :=
          ⟨_, _, hsub, hFm.mono hDD, hG', hi⟩
        by_cases hFq : F q
        · exact Or.inl ⟨_, _, Sys.Reach.refl _, Or.inr (Or.inl ⟨hst, fun _ => hFq⟩), b', hinv⟩
        · have hacc' : acc = false := by
            cases acc
            · rfl
            · exact (hFq (hacc rfl)).elim
          have hmv : (markSys M sem E F).move (Dr, σ, q) false (Dr ∪ N ∪ supp z.1, σ', q) :=
            Or.inr (Or.inl ⟨hst, fun e => by cases e⟩)
          cases hb with
          | free _ =>
            exact Or.inr ⟨hacc', _, Sys.Reach.move hmv, hsub, rfl, rfl, rfl, hFm.mono hDD,
              hG'⟩
          | dec _ =>
            exact Or.inl (Comes.proof_of_reach (Sys.Reach.move hmv)
              (ih _ (Nat.lt_succ_self _) _ hinv))
      | @swap c c' p ht hthr hch hsafe =>
        have hFσ : FitsAt sem σ (E.part q) z := (fitsAt_setThr_tree ht).1 hF₁
        obtain ⟨σ'', D'', K'', hs'', hD'', hG'', hi''⟩ :=
          unexchange hW hM hE hI hsem hG ht hthr hch hFσ hs hd subset_rfl (hFm.mono hDD) hG' hi
        have hst : (sys M sem E).step (Dr, σ, q) (Dr ∪ N ∪ supp z.1, σ'', q) :=
          EStep.mk hFσ hs'' hd'
        have hinv : EInv M sem E F b' (Dr ∪ N ∪ supp z.1, σ'', q) :=
          ⟨D'', K'', hsub.trans hD'', hFm.mono (hDD.trans hD''), hG'', hi''⟩
        by_cases hFq : F q
        · exact Or.inl ⟨_, _, Sys.Reach.refl _, Or.inr (Or.inl ⟨hst, fun _ => hFq⟩), b', hinv⟩
        · have hmv : (markSys M sem E F).move (Dr, σ, q) false (Dr ∪ N ∪ supp z.1, σ'', q) :=
            Or.inr (Or.inl ⟨hst, fun e => by cases e⟩)
          cases hb with
          | free hn => exact (hn ⟨⟨c, p, ht, hthr⟩, hFq⟩).elim
          | dec _ =>
            exact Or.inl (Comes.proof_of_reach (Sys.Reach.move hmv)
              (ih _ (Nat.lt_succ_self _) _ hinv))
    | @bot _ _ _ t p _ ht hacc =>
      cases acc with
      | true =>
        exact Or.inl ⟨_, _, Sys.Reach.refl _,
          Or.inr (Or.inr ⟨⟨t, p, ht⟩, rfl, fun _ => hacc rfl⟩), some k, D, K, hDr, hFm, hG, hi⟩
      | false =>
        exact Or.inr ⟨rfl, _, Sys.Reach.refl _, hDr, rfl, rfl, rfl, hFm, hG⟩
  · obtain ⟨D₂, σ₂, b₂, K₂, q₂⟩ := u'
    cases hm with
    | @mk _ _ _ _ _ B N l z hF₁ hmE hmv hfit hd =>
      obtain ⟨hmq, hK, hb⟩ := hmE
      have hd' : Disjoint B (Dr ∪ supp z.1) :=
        hd.mono_right (Finset.union_subset_union_left hDr)
      have hsub : Dr ∪ N ∪ supp z.1 ⊆ D ∪ N ∪ supp z.1 :=
        Finset.union_subset_union_left (Finset.union_subset_union_left hDr)
      have hDD : D ⊆ D ∪ N ∪ supp z.1 :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hmove : (sys M sem E).move (Dr, σ, q) acc (Dr ∪ N ∪ supp z.1, σ₂, q₂) :=
        EMove.mk (part := E.part) (mv := fun x B N l x' => E.move x B N l acc x')
          (q := q) (q' := q₂) hF₁ hmq hmv hfit hd'
      cases acc with
      | true =>
        exact Or.inl ⟨_, _, Sys.Reach.refl _, Or.inl hmove, b₂, _, K₂, hsub, hFm.mono hDD,
          hG', hi⟩
      | false =>
        exact Or.inr ⟨rfl, _, Sys.Reach.move (S := markSys M sem E F) (Or.inl hmove), hsub, rfl, rfl, hb,
          hFm.mono hDD, hG'⟩

theorem proof_real_of_bounded (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (k : ℕ) : ∀ x, EInv M sem E F (some k) x → Comes M sem E F x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rintro ⟨Dr, σ, q⟩ ⟨D, K, hDr, hFm, hG, hi⟩
    obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hi.unfold
    have key : ∀ u, (gsys M sem E F).Reach u u₁ → ∀ (Dr D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
        (K : KMap 𝔸) (q : E.Q), u = (D, σ, (some k, K, q)) → Dr ⊆ D → E.Marks F D →
        GInv M sem E u → Comes M sem E F (Dr, σ, q) := by
      intro u hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rintro Dr D σ K q rfl hDr hFm hG
        rcases proof_gmove_real hW hM hE hI hsem hDr hFm hG hm hi₂ ih with h | ⟨hacc, -⟩
        · exact h
        · cases hacc
      | @head u u' ht hr' ih' =>
        rintro Dr D σ K q rfl hDr hFm hG
        rcases ht with hs | ⟨acc, hm'⟩
        · exact hs.elim
        · have hi' : (gsys M sem E F).Inf u' := Sys.Inf.of_reach hr' (Sys.Inf.of_move hm hi₂)
          rcases proof_gmove_real hW hM hE hI hsem hDr hFm hG hm' hi' ih with
            h | ⟨-, x', hrx, hsub, e2, e3, e4, hFm', hG'⟩
          · exact h
          · obtain ⟨D', σ', b', K', q'⟩ := u'
            obtain ⟨Dr', σx, qx⟩ := x'
            obtain rfl : σ' = σx := e2
            obtain rfl : q' = qx := e3
            obtain rfl : b' = some k := e4
            exact Comes.proof_of_reach hrx (ih' Dr' D' σ' K' q' rfl hsub hFm' hG')
    exact key _ hr Dr D σ K q rfl hDr hFm hG

theorem proof_gsys_inf_real (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {b : Option ℕ} (h : EInv M sem E F b x) :
    (markSys M sem E F).Inf x := by
  refine ⟨fun x => ∃ b, EInv M sem E F b x, ⟨b, h⟩, ?_⟩
  rintro x ⟨b, D, K, hDr, hFm, hG, hi⟩
  obtain ⟨k, hi'⟩ := proof_gsys_inf_bounded hFm hi
  exact proof_real_of_bounded hW hM hE hI hsem k x ⟨D, K, hDr, hFm,
    hG.more subset_rfl (ghost_supports_iff.1 hG.known.state).1, hi'⟩

end Pool

end SSA
