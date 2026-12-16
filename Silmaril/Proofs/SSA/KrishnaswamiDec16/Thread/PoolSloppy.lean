module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppy.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppy.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St : Type*}

variable {S : Sys St} {F : St → Prop}

theorem proof_mark_tr {s s' : St} (h : (S.mark F).tr s s') : S.Reach s s' := by
  rcases h with h | ⟨acc, h | ⟨h, -⟩ | ⟨-, rfl, -⟩⟩
  · exact h.elim
  · exact Reach.move h
  · exact Reach.step h
  · exact Reach.refl _

theorem proof_tr_mark {s s' : St} (h : S.tr s s') : (S.mark F).tr s s' := by
  rcases h with h | ⟨acc, h⟩
  · exact Or.inr ⟨false, Or.inr (Or.inl ⟨h, fun e => by cases e⟩)⟩
  · exact Or.inr ⟨acc, Or.inl h⟩

theorem proof_mark_reach_iff {s s' : St} : (S.mark F).Reach s s' ↔ S.Reach s s' := by
  constructor
  · intro h
    induction h with
    | refl => exact Reach.refl _
    | tail _ ht ih => exact ih.trans (proof_mark_tr ht)
  · exact rtg_mono fun _ _ h => proof_tr_mark h

theorem Inf.proof_mark {s : St} (h : S.Inf s) : (S.mark F).Inf s := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨I, hI, fun x hx => ?_⟩
  obtain ⟨x₁, x₂, hr, hm, hx₂⟩ := hstep x hx
  exact ⟨x₁, x₂, proof_mark_reach_iff.2 hr, Or.inl hm, hx₂⟩

theorem proof_inf_of_mark_false {s : St} (h : (S.mark fun _ => False).Inf s) : S.Inf s := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨I, hI, fun x hx => ?_⟩
  obtain ⟨x₁, x₂, hr, hm, hx₂⟩ := hstep x hx
  rcases hm with hm | ⟨-, hF⟩ | ⟨-, -, hF⟩
  · exact ⟨x₁, x₂, proof_mark_reach_iff.1 hr, hm, hx₂⟩
  · exact (hF rfl).elim
  · exact (hF rfl).elim

theorem Div.proof_mark_inf (hF : ∀ s s', F s → S.step s s' → F s') {s : St} (hs : F s)
    (h : S.Div s) : (S.mark F).Inf s := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨fun x => I x ∧ F x, ⟨hI, hs⟩, ?_⟩
  rintro x ⟨hx, hFx⟩
  rcases hstep x hx with hb | ⟨x', hxx', hx'⟩
  · exact ⟨x, x, Reach.refl _, Or.inr (Or.inr ⟨hb, rfl, fun _ => hFx⟩), hx, hFx⟩
  · exact ⟨x, x', Reach.refl _, Or.inr (Or.inl ⟨hxx', fun _ => hFx⟩), hx', hF _ _ hFx hxx'⟩

theorem Inf.proof_first {s : St} (hstep : ∀ s s', ¬ S.step s s') (h : S.Inf s) :
    ∃ acc s', S.move s acc s' ∧ S.Inf s' := by
  obtain ⟨s₁, s₂, hr, hm, hi⟩ := h.unfold
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨s', ht, hr'⟩
  · exact ⟨true, s₂, hm, hi⟩
  · rcases ht with ht | ⟨acc, ht⟩
    · exact (hstep _ _ ht).elim
    · exact ⟨acc, s', ht, Inf.of_reach hr' (Inf.of_move hm hi)⟩

theorem proof_mark_inf_step (hF : ∀ s s', F s → S.tr s s' → F s') {Up : St → St → Prop}
    (hmv : ∀ s acc s', F s → S.move s acc s' → ∃ s'', S.move s true s'' ∧ Up s' s'')
    (hUp : ∀ s s', Up s s' → (S.mark F).Inf s → (S.mark F).Inf s') {y : St} (hy : F y)
    (h : (S.mark F).Inf y) :
    (∃ z z', S.Reach y z ∧ S.move z true z' ∧ (S.mark F).Inf z') ∨ S.Div y := by
  by_cases hex : ∃ z z', S.SReach y z ∧ F z ∧ (∃ acc, S.move z acc z') ∧ (S.mark F).Inf z'
  · obtain ⟨z, z', hr, hz, ⟨acc, hm⟩, hi⟩ := hex
    obtain ⟨z'', hm', hup⟩ := hmv z acc z' hz hm
    exact Or.inl ⟨z, z'', hr.reach, hm', hUp _ _ hup hi⟩
  · refine Or.inr ⟨fun z => S.SReach y z ∧ F z ∧ (S.mark F).Inf z,
      ⟨Relation.ReflTransGen.refl, hy, h⟩, ?_⟩
    rintro z ⟨hr, hz, hi⟩
    obtain ⟨acc, z', hm, hi'⟩ := Inf.proof_first (S := S.mark F) (fun _ _ h => h) hi
    rcases hm with hm | ⟨hs, -⟩ | ⟨hb, -, -⟩
    · exact (hex ⟨z, z', hr, hz, ⟨acc, hm⟩, hi'⟩).elim
    · exact Or.inr ⟨z', hs, hr.tail hs, hF z z' hz (Or.inl hs), hi'⟩
    · exact Or.inl hb

theorem proof_mark_inf_cases (hF : ∀ s s', F s → S.tr s s' → F s') {Up : St → St → Prop}
    (hmv : ∀ s acc s', F s → S.move s acc s' → ∃ s'', S.move s true s'' ∧ Up s' s'')
    (hUp : ∀ s s', Up s s' → (S.mark F).Inf s → (S.mark F).Inf s') {s : St}
    (h : (S.mark F).Inf s) : S.Inf s ∨ ∃ w, S.Reach s w ∧ F w ∧ S.Div w := by
  by_cases hex : ∃ w, S.Reach s w ∧ F w ∧ S.Div w
  · exact Or.inr hex
  · refine Or.inl ⟨fun x => (S.mark F).Inf x ∧ S.Reach s x, ⟨h, Reach.refl _⟩, ?_⟩
    rintro x ⟨hi, hsx⟩
    obtain ⟨x₁, x₂, hr, hm, hi₂⟩ := hi.unfold
    have hr' := proof_mark_reach_iff.1 hr
    rcases hm with hm | ⟨hs, hFx⟩ | ⟨hb, -, hFx⟩
    · exact ⟨x₁, x₂, hr', hm, hi₂, (hsx.trans hr').trans (Reach.move hm)⟩
    · have hi₁ : (S.mark F).Inf x₁ :=
        Inf.of_move (S := S.mark F) (Or.inr (Or.inl ⟨hs, hFx⟩)) hi₂
      rcases proof_mark_inf_step hF hmv hUp (hFx rfl) hi₁ with ⟨z, z', hz, hm, hi'⟩ | hd
      · exact ⟨z, z', hr'.trans hz, hm, hi', ((hsx.trans hr').trans hz).trans (Reach.move hm)⟩
      · exact (hex ⟨x₁, hsx.trans hr', hFx rfl, hd⟩).elim
    · exact (hex ⟨x₁, hsx.trans hr', hFx rfl, Div.of_bot hb⟩).elim

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem NSet.proof_smul_val (π : FinPerm 𝔸) (s : NSet 𝔸) : (π • s).val = s.val.map π.toEmbedding :=
  rfl

theorem NSet.proof_subset_of_supports {x : NSet 𝔸} {s : Finset 𝔸}
    (h : Supports (↑s : Set 𝔸) x) : x.val ⊆ s := by
  intro a ha
  by_contra has
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (s ∪ x.val)
  have hfix : ∀ c ∈ (↑s : Set 𝔸), FinPerm.swap a b c = c := fun c hc =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => has (e ▸ Finset.mem_coe.1 hc))
      (fun e => hb (Finset.mem_union_left _ (e ▸ Finset.mem_coe.1 hc)))
  have e := congrArg NSet.val (h (FinPerm.swap a b) hfix)
  rw [NSet.proof_smul_val] at e
  have hbm : b ∈ x.val.map (FinPerm.swap a b).toEmbedding := by
    rw [FinPerm.mem_map, FinPerm.swap_inv, FinPerm.swap_apply_right]
    exact ha
  rw [e] at hbm
  exact hb (Finset.mem_union_right _ hbm)

namespace KMap

variable {K : KMap 𝔸} {t s : 𝔸} {B : Finset 𝔸}

omit [Infinite 𝔸] in
theorem proof_get_add_self (K : KMap 𝔸) (t : 𝔸) (B : Finset 𝔸) : (K.add t B).get t = K.get t ∪ B := by
  rw [get, add, FMap.val_insert_self]

omit [Infinite 𝔸] in
theorem proof_get_add_of_ne (K : KMap 𝔸) (h : s ≠ t) (B : Finset 𝔸) : (K.add t B).get s = K.get s := by
  rw [get, add, FMap.val_insert_of_ne _ h, get]

omit [Infinite 𝔸] in
theorem proof_get_subset_add (K : KMap 𝔸) (s t : 𝔸) (B : Finset 𝔸) : K.get s ⊆ (K.add t B).get s := by
  by_cases h : s = t
  · subst h
    rw [proof_get_add_self]
    exact Finset.subset_union_left
  · rw [proof_get_add_of_ne K h]

theorem proof_get_subset {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) K) (t : 𝔸) : K.get t ⊆ D := by
  rw [get]
  cases e : K.val t with
  | none => exact Finset.empty_subset _
  | some x => exact NSet.proof_subset_of_supports (FMap.supports_val h e)

omit [Infinite 𝔸] in
theorem proof_add_mono {K K' : KMap 𝔸} (h : K.get s ⊆ K'.get s) (t : 𝔸) (B : Finset 𝔸) :
    (K.add t B).get s ⊆ (K'.add t B).get s := by
  by_cases hst : s = t
  · subst hst
    rw [proof_get_add_self, proof_get_add_self]
    exact Finset.union_subset_union_left h
  · rw [proof_get_add_of_ne K hst, proof_get_add_of_ne K' hst]
    exact h

theorem proof_supports_add {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) K) (ht : t ∈ D) (hB : B ⊆ D) :
    Supports (↑D : Set 𝔸) (K.add t B) :=
  FMap.supports_insert h (Finset.mem_coe.2 ht) fun _ hπ =>
    congrArg NSet.mk (FinPerm.map_eq_of_fixes fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.union_subset (proof_get_subset h t) hB ha)))

end KMap

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

variable {M sem}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_stopOk_stopPost (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    StopOk sem (σ.stopPost sem t) (σ.tok.val t) := by
  unfold Cfg.stopPost
  cases h : σ.tok.val t with
  | none =>
    intro D
    ext x
    simp
  | some Q =>
    rintro D x ⟨Q', hQ', hx⟩
    obtain rfl := Option.some.inj hQ'
    exact hx

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem BudStep.proof_congr {cost cost' : Prop} {b b' : Option ℕ} (h : cost ↔ cost')
    (hb : BudStep cost b b') : BudStep cost' b b' := by
  cases hb with
  | free hc => exact BudStep.free fun hc' => hc (h.2 hc')
  | unb => exact BudStep.unb
  | dec hc => exact BudStep.dec (h.1 hc)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem BudStep.proof_eq_of_not {cost : Prop} {b b' : Option ℕ} (hc : ¬ cost)
    (hb : BudStep cost b b') : b' = b := by
  cases hb with
  | free _ => rfl
  | unb => rfl
  | dec h => exact (hc h).elim

section Ghost

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_ghost_smul (π : FinPerm 𝔸) (x : E.ghost.Q) : π • x = (x.1, π • x.2.1, π • x.2.2) :=
  rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_ghost_supports_iff {s : Set 𝔸} {x : E.ghost.Q} :
    Supports s x ↔ Supports s x.2.1 ∧ Supports s x.2.2 := by
  constructor
  · intro h
    exact ⟨fun π hπ => congrArg (fun y : E.ghost.Q => y.2.1) (h π hπ),
      fun π hπ => congrArg (fun y : E.ghost.Q => y.2.2) (h π hπ)⟩
  · rintro ⟨h1, h2⟩ π hπ
    rw [proof_ghost_smul, h1 π hπ, h2 π hπ]
    rfl

theorem Env.Named.proof_ghost {G : Finset 𝔸} (hN : E.Named G) : E.ghost.Named G where
  part π hπ x := hN.part π hπ x.2.2
  move π hπ x B N l acc x' h := ⟨hN.move π hπ _ B N l acc _ h.1,
    congrArg (fun K : KMap 𝔸 => π • K) h.2.1, h.2.2⟩
  known x B N l acc x' h := hN.known _ B N l acc _ h.1
  made s x B N l acc x' hG hs h := by
    obtain ⟨h1, h2⟩ := proof_ghost_supports_iff.1 hs
    obtain ⟨hq', hl⟩ := hN.made s _ B N l acc _ hG h2 h.1
    refine ⟨proof_ghost_supports_iff.2 ⟨?_, hq'⟩, hl⟩
    rw [h.2.1]
    exact h1.mono (Finset.coe_subset.2
      (Finset.subset_union_left.trans Finset.subset_union_left))
  fresh x B N l acc x' h := hN.fresh _ B N l acc _ h.1

end Ghost

theorem proof_mark_le_gsys (E : Env 𝔸 W Fml X) (F : E.Q → Prop) :
    Sys.Sim ((sys M sem E).mark fun u => F u.2.2) (gsys M sem E F)
      (fun u v => v.1 = u.1 ∧ v.2.1 = u.2.1 ∧ v.2.2.1 = none ∧ v.2.2.2.2 = u.2.2) where
  step u v u' _ hs := hs.elim
  move := by
    rintro ⟨_, _, _⟩ ⟨D, σ, _, K, q⟩ acc u' ⟨rfl, rfl, rfl, rfl⟩ hm
    rcases hm with hm | ⟨hs, hacc⟩ | ⟨hb, rfl, hacc⟩
    · cases hm with
      | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit hd =>
        refine ⟨acc, (D ∪ N ∪ supp z.1, σ', (none, K, q')), Or.inr ?_, id, rfl, rfl, rfl, rfl⟩
        exact EMove.mk (part := E.ghost.part)
          (mv := fun x B N l x' => E.ghost.move x B N l acc x')
          (q := (none, K, q)) (q' := (none, K, q')) hF
          ⟨hmE, rfl, by cases acc <;> rfl⟩ hmv hfit hd
    · cases hs with
      | @mk _ _ σ' _ t B N z hF hst hd =>
        exact ⟨acc, (D ∪ N ∪ supp z.1, σ', (none, K.add t B, q)),
          Or.inl (GThr.mk Exch.same hF hst hd BudStep.unb hacc), id, rfl, rfl, rfl, rfl⟩
    · obtain ⟨t, p, ht⟩ := hb
      exact ⟨acc, (D, σ, (none, K, q)), Or.inl (GThr.bot ht hacc), id, rfl, rfl, rfl, rfl⟩
  bot u v _ hb := hb.elim

section Inv

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

theorem Exch.proof_inv {D : Finset 𝔸} {σ σ₀ : Cfg 𝔸 S W Fml X} {x : E.ghost.Q} {t : 𝔸}
    (hx : Exch M sem x.2.1 t σ σ₀) (hI : GInv M sem E (D, σ, x)) : GInv M sem E (D, σ₀, x) := by
  cases hx with
  | same => exact hI
  | @swap c c' p ht _ _ hsafe =>
    have hKD : x.2.1.get t ⊆ D := KMap.proof_get_subset (proof_ghost_supports_iff.1 hI.known.state).1 t
    obtain ⟨htD, -, hp⟩ := Cfg.supports_thr hI.known.pool ht
    exact ⟨hI.env, ⟨hI.known.env, Cfg.supports_setThr hI.known.pool (Finset.mem_coe.2 htD)
        (hsafe.supports.mono (Finset.coe_subset.2 hKD)) (supports_iff_supp.2 hp),
        hI.known.state⟩,
      hI.good.setThr ht hsafe hKD (proof_stopOk_stopPost σ t)⟩

theorem GInv.proof_move (hW : NomSepAlg.W1 𝔸 W) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    {acc : Bool} (hI : GInv M sem E u) (h : (gsys M sem E F).move u acc u') :
    GInv M sem E u' := by
  rcases h with h | h
  · cases h with
    | @mk D σ σ₀ σ' b b' K q t B N z _ hx hF hs hd hb hacc =>
      have hI₀ : GInv M sem E (D, σ₀, (b, K, q)) := hx.proof_inv hI
      have hst : (sys M sem E.ghost).step (D, σ₀, (b, K, q)) (D ∪ N ∪ supp z.1, σ', (b, K, q)) :=
        EStep.mk (part := E.ghost.part) (q := (b, K, q)) hF hs hd
      have hK' := hI₀.known.step hW hst
      have hG' := EStep.goodRev hst hI₀.good
      obtain ⟨h1, h2⟩ := proof_ghost_supports_iff.1 hK'.state
      obtain ⟨cp, hcp⟩ := FMap.mem_dom_iff.1 hs.mem_pool
      have htD : t ∈ D := (Cfg.supports_thr (c := cp.1) (p := cp.2) hI₀.known.pool hcp).1
      refine ⟨hI.env.mono (Finset.subset_union_left.trans Finset.subset_union_left),
        ⟨hK'.env, hK'.pool, proof_ghost_supports_iff.2 ⟨KMap.proof_supports_add h1 ?_ ?_, h2⟩⟩, hG'⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ htD)
      · exact hs.made_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
    | bot _ _ => exact hI
  · refine ⟨?_, hI.known.move h, EMove.goodRev h hI.good⟩
    cases h with
    | mk _ _ _ _ _ =>
      exact hI.env.mono (Finset.subset_union_left.trans Finset.subset_union_left)

end Inv

end Pool

end SSA
