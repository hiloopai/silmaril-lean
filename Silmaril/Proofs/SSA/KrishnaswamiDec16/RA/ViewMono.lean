module

public import Silmaril.SSA.KrishnaswamiDec16.RA.ViewMono.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewMono.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Base

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X] {R : RSafeRel 𝔸 S Mem Fml X}
  {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {p : Part 𝔸 Mem Fml}

/-- A clause of `RSafeDF` for another kind of node holds of a node. -/
local macro "other_node" : tactic =>
  `(tactic| (intros; first
      | (have h := Tree.node_kind_eq ‹Tree.node _ _ = Tree.node _ _›; cases h; done)
      | exact (Tree.ret_ne_node _ _ _ (Eq.symm ‹Tree.node _ _ = Tree.ret _›)).elim))

theorem proof_rSafeDF_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (h : ∀ g m, Join p.1 g m →
      MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ≠ none ∧
        ∀ B b V' m', MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' →
          Disjoint B D → ∃ p', Join p' g m' ∧
            R Q Sp (D ∪ supp m ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem)) V' (κ b)
              (p', p.2)) :
    RSafeDF MR semR R Q Sp D V (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  constructor <;> try other_node
  · exact hs
  · exact hV
  intro k' v' κ' e
  obtain rfl : k = k' := Sum.inl.inj (Tree.node_kind_eq e)
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
  exact h

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_supp_view_subset_out {k : S.Kind} (b : S.Ret k) (V' : RA.View 𝔸)
    (m' : Mem) :
    supp (𝔸 := 𝔸) V' ⊆ supp (𝔸 := 𝔸) (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem) := by
  rw [supp_prod, supp_prod]
  exact Finset.subset_union_right.trans Finset.subset_union_left

end Base

variable {Fml : Type} [Nominal 𝔸 Fml]

theorem proof_supports_writeT (l : 𝔸) (v : Val 𝔸) :
    Supports (↑(supp (𝔸 := 𝔸) (writeA Fml l v)) : Set 𝔸) (writeT Fml l v) :=
  Tree.supports_op (supp_supports (writeA Fml l v))

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_lastVwPost_view (l a : 𝔸) (D : Finset 𝔸) (x : PUnit) (V₁ V₂ : RA.View 𝔸)
    (q : Part 𝔸 (Mem 𝔸) Fml) (h : (x, V₁, q) ∈ lastVwPost (Fml := Fml) l a D) :
    (x, V₂, q) ∈ lastVwPost (Fml := Fml) l a D :=
  h

theorem proof_rSafeD_writeT (semR : RSem 𝔸 (Mem 𝔸) Fml) {l a : 𝔸} (hla : a ≠ l) (v v₀ : Val 𝔸)
    (V₀ : RA.View 𝔸) {V : RA.View 𝔸} (hVl : 1 ≤ V.ts l) (hVa : V.ts a = 0) {D : Finset 𝔸}
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hc : Supports (↑D : Set 𝔸) (writeT Fml l v)) :
    RSafeD (mach 𝔸) semR (lastVwPost l a) (fun _ => ∅) D V (writeT Fml l v)
      (onePart l v₀ V₀) := by
  refine RSafeD.fold (proof_rSafeDF_base (S := Std.asigD16 𝔸) (k := SEOpD16.write) (v := (l, v)) hc hV
    fun g m hj => ?_)
  have e₀ : (FMap.single l ⟨Hist.one 1 Nat.one_pos (v₀, V₀)⟩ : Mem 𝔸).val l =
      some ⟨Hist.one 1 Nat.one_pos (v₀, V₀)⟩ := FMap.val_single_self l _
  have em := FMap.excl_join_val_left hj e₀
  have hfirst : (Hist.one 1 Nat.one_pos (v₀, V₀)).firstTs ≤ V.ts l := by
    rw [Hist.firstTs_one]
    exact hVl
  refine ⟨by rw [step_write em hfirst]; exact Option.some_ne_none _,
    fun B b V' m' hstep hd => ?_⟩
  obtain ⟨O, hO, hmem, hsub, -⟩ := hstep
  obtain ⟨-, -, t, ht, -, -, rfl, rfl⟩ := write_mem em hO hmem hsub
  refine ⟨wr (FMap.single l ⟨Hist.one 1 Nat.one_pos (v₀, V₀)⟩) l t ht v V,
    join_wr hj (FMap.excl_not_mem_right hj (FMap.mem_dom_of_eq_some e₀)) t ht v V, ?_⟩
  refine rSafeD_ret_iff.2 ⟨fun π _ => Tree.smul_ret π _, ?_, fun h eh => ?_⟩
  · exact (proof_supp_view_subset_out (S := Std.asigD16 𝔸) (k := SEOpD16.write) b _ _).trans
      Finset.subset_union_right
  · obtain rfl : Hist.one t ht (v, V.set l t) = h :=
      Excl.mk.inj (Option.some.inj ((wr_val_self _ l t ht v V).symm.trans eh))
    rw [Hist.lastVw_one, RA.View.set_ts_ne V t hla]
    exact hVa

theorem proof_not_rSafeD_writeT (semR : RSem 𝔸 (Mem 𝔸) Fml) {l a : 𝔸} (hla : a ≠ l) (v v₀ : Val 𝔸)
    (V₀ : RA.View 𝔸) {V : RA.View 𝔸} (hVl : 1 ≤ V.ts l) (hVa : V.ts a ≠ 0) {D : Finset 𝔸} :
    ¬ RSafeD (mach 𝔸) semR (lastVwPost l a) (fun _ => ∅) D V (writeT Fml l v)
      (onePart l v₀ V₀) := by
  intro hs
  have e₀ : (FMap.single l ⟨Hist.one 1 Nat.one_pos (v₀, V₀)⟩ : Mem 𝔸).val l =
      some ⟨Hist.one 1 Nat.one_pos (v₀, V₀)⟩ := FMap.val_single_self l _
  have hfirst : (Hist.one 1 Nat.one_pos (v₀, V₀)).firstTs ≤ V.ts l := by
    rw [Hist.firstTs_one]
    exact hVl
  have ht : 0 < V.ts l + 1 := Nat.succ_pos _
  have hstep : (mach 𝔸).ActStep (⟨SEOpD16.write, ((l, v), V)⟩ : (asig 𝔸).Act)
      (FMap.single l ⟨Hist.one 1 Nat.one_pos (v₀, V₀)⟩) ∅ (PUnit.unit, V.set l (V.ts l + 1))
      (wr (FMap.single l ⟨Hist.one 1 Nat.one_pos (v₀, V₀)⟩) l (V.ts l + 1) ht v V) :=
    ⟨_, step_write e₀ hfirst, ⟨V.ts l + 1, ht, Nat.lt_succ_self _, by
      rw [Hist.lastTs_one]
      exact Nat.lt_succ_of_le hVl, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  obtain ⟨p', hj', hr⟩ := (hs.unfold.base SEOpD16.write (l, v) (fun r => Tree.ret r) rfl emp _
    (join_emp _)).2 ∅ PUnit.unit _ _ hstep (Finset.disjoint_empty_left _)
  obtain rfl := join_func hj' (join_emp p')
  have hpost := (rSafeD_ret_iff.1 hr).2.2 _ (wr_val_self _ l (V.ts l + 1) ht v V)
  rw [Hist.lastVw_one, RA.View.set_ts_ne V _ hla] at hpost
  exact hVa hpost

theorem proof_not_rSafeD_view_mono_write (semR : RSem 𝔸 (Mem 𝔸) Fml) {l a : 𝔸} (hla : a ≠ l)
    (v v₀ : Val 𝔸) :
    ∃ (Q : RPostQ 𝔸 (Mem 𝔸) Fml PUnit) (V V' : RA.View 𝔸) (p : Part 𝔸 (Mem 𝔸) Fml)
      (D : Finset 𝔸),
      (∀ D x V₁ V₂ q, V₁ ≤ V₂ → (x, V₁, q) ∈ Q D → (x, V₂, q) ∈ Q D) ∧
      V ≤ V' ∧ Cur V p.1 ∧ supp (𝔸 := 𝔸) V' ⊆ D ∧
      RSafeD (mach 𝔸) semR Q (fun _ => ∅) D V (writeT Fml l v) p ∧
      ¬ RSafeD (mach 𝔸) semR Q (fun _ => ∅) D V' (writeT Fml l v) p := by
  have hl : (RA.View.zero.set l 1 : RA.View 𝔸).ts l = 1 := RA.View.set_ts_self _ _ _
  have ha : (RA.View.zero.set l 1 : RA.View 𝔸).ts a = 0 := RA.View.set_ts_ne _ _ hla
  have hle : (RA.View.zero.set l 1 : RA.View 𝔸) ≤ (RA.View.zero.set l 1).set a 1 :=
    RA.View.le_set (by rw [ha]; exact Nat.zero_le 1)
  refine ⟨lastVwPost l a, RA.View.zero.set l 1, (RA.View.zero.set l 1).set a 1,
    onePart l v₀ (RA.View.zero.set l 1),
    supp (writeA Fml l v) ∪ supp ((RA.View.zero.set l 1).set a 1 : RA.View 𝔸),
    fun D x V₁ V₂ q _ h => proof_lastVwPost_view l a D x V₁ V₂ q h, hle, ?_, Finset.subset_union_right,
    proof_rSafeD_writeT semR hla v v₀ _ (le_of_eq hl.symm) ha
      ((RA.View.supp_subset_of_le hle).trans Finset.subset_union_right)
      (supports_mono Finset.subset_union_left (proof_supports_writeT l v)),
    proof_not_rSafeD_writeT semR hla v v₀ _ ?_ ?_⟩
  · intro l' h e
    by_cases hl' : l' = l
    · subst hl'
      obtain rfl : Hist.one 1 Nat.one_pos (v₀, RA.View.zero.set l' 1) = h :=
        Excl.mk.inj (Option.some.inj ((FMap.val_single_self l' _).symm.trans e))
      rw [Hist.lastVw_one, Hist.lastTs_one, hl]
      exact ⟨le_rfl, le_rfl⟩
    · have : (FMap.single l (⟨Hist.one 1 Nat.one_pos (v₀, RA.View.zero.set l 1)⟩ :
          Excl (Hist 𝔸))).val l' = none := FMap.val_single_of_ne hl' _
      exact absurd (this.symm.trans e) (by simp)
  · rw [RA.View.set_ts_ne _ _ (Ne.symm hla), hl]
  · rw [RA.View.set_ts_self]
    exact one_ne_zero

end RAV

end SSA
