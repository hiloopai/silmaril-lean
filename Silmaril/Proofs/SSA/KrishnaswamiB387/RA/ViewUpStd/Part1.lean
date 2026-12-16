module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUpStd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewUpStd.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type}

namespace Hist

theorem Le.proof_one (t : ℕ) (ht : 0 < t) (v : Val 𝔸) {W W' : RA.View 𝔸} (hW : W ≤ W') :
    (one t ht (v, W)).Le (one t ht (v, W')) := by
  refine ⟨fun t' => ?_, fun t' e e' he he' => ?_⟩
  · rw [one_msg, one_msg]
    by_cases h : t' = t
    · rw [RA.ifp h, RA.ifp h]
      exact ⟨fun h => (Option.some_ne_none _ h).elim, fun h => (Option.some_ne_none _ h).elim⟩
    · rw [RA.ifn h, RA.ifn h]
  · rw [one_msg] at he he'
    by_cases h : t' = t
    · rw [RA.ifp h] at he he'
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj he'
      exact ⟨rfl, hW⟩
    · rw [RA.ifn h] at he
      cases he

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem Le.proof_supp_subset {h h' : Hist 𝔸} (hl : h.Le h') : supp (𝔸 := 𝔸) h ⊆ supp h' := by
  refine Nom.supp_subset fun π hπ => ext_msg fun t => ?_
  rw [smul_msg]
  cases e : h.msg t with
  | none => rfl
  | some x =>
    cases e' : h'.msg t with
    | none => exact absurd ((hl.1 t).2 e') (by rw [e]; exact Option.some_ne_none x)
    | some x' =>
      obtain ⟨v, W⟩ := x
      obtain ⟨v', W'⟩ := x'
      obtain ⟨hv, hW⟩ := hl.2 t _ _ e e'
      have hv : v = v' := hv
      have hW : W ≤ W' := hW
      subst hv
      have hx' : supp (𝔸 := 𝔸) ((v, W') : Val 𝔸 × RA.View 𝔸) ⊆ supp h' := by
        refine Nom.supp_subset fun σ hσ => ?_
        have hfix : (σ • h').msg t = h'.msg t := by rw [supp_supports h' σ hσ]
        rw [smul_msg, e'] at hfix
        exact Option.some.inj hfix
      rw [supp_prod] at hx'
      have h1 : π • v = v := smul_eq_of_fixes_supp fun a ha =>
        hπ a (Finset.mem_coe.2 (hx' (Finset.mem_union_left _ ha)))
      have h2 : π • W = W := smul_eq_of_fixes_supp fun a ha =>
        hπ a (Finset.mem_coe.2 (hx' (Finset.mem_union_right _
          (RA.View.supp_subset_of_le hW ha))))
      show some (π • v, π • W) = some (v, W)
      rw [h1, h2]

end Hist

theorem proof_cLe_refl (x : Option (Excl (Hist 𝔸))) : CLe x x := by
  cases x with
  | none => trivial
  | some c => exact Hist.Le.refl c.val

theorem proof_cLe_none_left {y : Option (Excl (Hist 𝔸))} : CLe none y ↔ y = none := by
  cases y <;> simp [CLe]

theorem proof_cLe_none_right {x : Option (Excl (Hist 𝔸))} : CLe x none ↔ x = none := by
  cases x <;> simp [CLe]

theorem proof_cLe_some_left {c : Excl (Hist 𝔸)} {y : Option (Excl (Hist 𝔸))} :
    CLe (some c) y ↔ ∃ c', y = some c' ∧ c.val.Le c'.val := by
  cases y <;> simp [CLe]

theorem MLe.proof_some {m m' : Mem 𝔸} (hm : MLe m m') {l : 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩) :
    ∃ h', m'.val l = some ⟨h'⟩ ∧ h.Le h' := by
  have := hm l
  rw [e] at this
  obtain ⟨c', e', hle⟩ := proof_cLe_some_left.1 this
  exact ⟨c'.val, e', hle⟩

theorem MLe.proof_none {m m' : Mem 𝔸} (hm : MLe m m') (l : 𝔸) : m.val l = none ↔ m'.val l = none := by
  have := hm l
  constructor
  · intro e
    rw [e] at this
    exact proof_cLe_none_left.1 this
  · intro e
    rw [e] at this
    exact proof_cLe_none_right.1 this

theorem MLe.proof_dom {m m' : Mem 𝔸} (hm : MLe m m') : m.dom = m'.dom :=
  Finset.ext fun l => by
    rw [← not_iff_not, FMap.not_mem_dom_iff, FMap.not_mem_dom_iff]
    exact hm.proof_none l

theorem MLe.proof_erase {m m' : Mem 𝔸} (hm : MLe m m') : erase m = erase m' :=
  Heap.ext_val (funext fun a => by
    rw [erase_val, erase_val]
    cases e : m.val a with
    | none => rw [(hm.proof_none a).1 e]
    | some c =>
      obtain ⟨h', e', hle⟩ := hm.proof_some (h := c.val) e
      rw [e']
      exact congrArg Option.some hle.last.1)

section Join

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem MLe.proof_split {a b m m' : Mem 𝔸} (hm : MLe m m') (hj : Join a b m) :
    ∃ a' b', Join a' b' m' ∧ MLe a a' ∧ MLe b b' := by
  refine ⟨m'.restrict a.dom, m'.restrict b.dom,
    FMap.excl_join_restrict (FMap.excl_join_iff.1 hj).1 (by rw [← hm.proof_dom, FMap.join_dom hj]),
    fun l => ?_, fun l => ?_⟩
  · rw [FMap.val_restrict]
    by_cases hl : l ∈ a.dom
    · rw [RA.ifp hl]
      obtain ⟨c, e⟩ := FMap.mem_dom_iff.1 hl
      have := hm l
      rw [FMap.excl_join_val_left hj e] at this
      rw [e]
      exact this
    · rw [RA.ifn hl, FMap.val_eq_none hl]
      exact proof_cLe_refl Option.none
  · rw [FMap.val_restrict]
    by_cases hl : l ∈ b.dom
    · rw [RA.ifp hl]
      obtain ⟨c, e⟩ := FMap.mem_dom_iff.1 hl
      have := hm l
      rw [FMap.excl_join_val_right hj e] at this
      rw [e]
      exact this
    · rw [RA.ifn hl, FMap.val_eq_none hl]
      exact proof_cLe_refl Option.none

theorem MLe.proof_join {a a' b m' : Mem 𝔸} (ha : MLe a a') (hj : Join a' b m') :
    ∃ m, Join a b m ∧ MLe m m' := by
  obtain ⟨hd, rfl⟩ := FMap.excl_join_iff.1 hj
  refine ⟨FMap.union a b, FMap.excl_join_union (by rw [ha.proof_dom]; exact hd), fun l => ?_⟩
  rw [FMap.val_union, FMap.val_union]
  have := ha l
  cases e : a.val l with
  | none =>
    rw [e] at this
    rw [proof_cLe_none_left.1 this]
    exact proof_cLe_refl _
  | some c =>
    rw [e] at this
    obtain ⟨c', e', hle⟩ := proof_cLe_some_left.1 this
    rw [e']
    exact hle

theorem MLe.proof_cancel {a a' g m m' : Mem 𝔸} (hj : Join a g m) (hj' : Join a' g m')
    (hm : MLe m m') : MLe a a' := fun l => by
  by_cases hl : l ∈ g.dom
  · rw [FMap.val_eq_none fun ha => FMap.excl_not_mem_right hj ha hl,
      FMap.val_eq_none fun ha => FMap.excl_not_mem_right hj' ha hl]
    exact proof_cLe_refl Option.none
  · rw [← FMap.join_val_right_none hj (FMap.val_eq_none hl),
      ← FMap.join_val_right_none hj' (FMap.val_eq_none hl)]
    exact hm l

omit [Infinite 𝔸] in
theorem MLe.proof_wr {m m' : Mem 𝔸} (hm : MLe m m') {V V' : RA.View 𝔸} (hV : V ≤ V') (l : 𝔸) (t : ℕ)
    (ht : 0 < t) (v : Val 𝔸) : MLe (wr m l t ht v V) (wr m' l t ht v V') := fun a => by
  by_cases e : a = l
  · subst e
    rw [wr_val_self, wr_val_self]
    exact Hist.Le.proof_one t ht v fun x => by
      by_cases ex : x = a
      · rw [ex, RA.View.set_ts_self, RA.View.set_ts_self]
      · rw [RA.View.set_ts_ne _ _ ex, RA.View.set_ts_ne _ _ ex]
        exact hV x
  · rw [wr_val_of_ne m e, wr_val_of_ne m' e]
    exact hm a

omit [Infinite 𝔸] in
theorem MLe.proof_remove {m m' : Mem 𝔸} (hm : MLe m m') (l : 𝔸) :
    MLe (FMap.erase m l) (FMap.erase m' l) := fun a => by
  rw [FMap.val_erase, FMap.val_erase]
  by_cases e : a = l
  · rw [RA.ifp e, RA.ifp e]
    exact proof_cLe_refl Option.none
  · rw [RA.ifn e, RA.ifn e]
    exact hm a

end Join

variable [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem proof_set_mono {V V' : RA.View 𝔸} (hV : V ≤ V') (l : 𝔸) (t : ℕ) : V.set l t ≤ V'.set l t :=
  fun x => by
    by_cases ex : x = l
    · rw [ex, RA.View.set_ts_self, RA.View.set_ts_self]
    · rw [RA.View.set_ts_ne _ _ ex, RA.View.set_ts_ne _ _ ex]
      exact hV x

theorem MLe.proof_supp_subset {m m' : Mem 𝔸} (hm : MLe m m') : supp (𝔸 := 𝔸) m ⊆ supp m' := by
  intro x hx
  rw [FMap.mem_supp] at hx ⊢
  rcases hx with hd | ⟨a, c, e, hxc⟩
  · exact Or.inl (hm.proof_dom ▸ hd)
  · obtain ⟨h', e', hle⟩ := hm.proof_some (h := c.val) e
    refine Or.inr ⟨a, ⟨h'⟩, e', ?_⟩
    rw [Excl.supp_eq] at hxc ⊢
    exact hle.proof_supp_subset hxc

section Steps

variable {V V' : RA.View 𝔸} {m m' : Mem 𝔸}

theorem proof_nofault_read {l : 𝔸} (hV : V ≤ V') (hm : MLe m m')
    (h0 : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m ≠ none) :
    (mach 𝔸).step ⟨SEOpD16.read, (l, V')⟩ m' ≠ none := by
  obtain ⟨h, e, hts⟩ := read_ne_none h0
  obtain ⟨h', e', hle⟩ := hm.proof_some e
  rw [step_read e' (by rw [hle.lastTs]; exact hts.trans (hV l))]
  exact Option.some_ne_none _

theorem proof_up_read {l : 𝔸} {B : Finset 𝔸} {b : Val 𝔸} {V₁' : RA.View 𝔸} {m₁' : Mem 𝔸}
    (hV : V ≤ V') (hm : MLe m m') (h0 : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m ≠ none)
    (hstep : (mach 𝔸).ActStep (⟨SEOpD16.read, (l, V')⟩ : (asig 𝔸).Act) m' B (b, V₁') m₁') :
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨SEOpD16.read, (l, V)⟩ : (asig 𝔸).Act) m B (b, V₁) m₁ ∧
      V₁ ≤ V₁' ∧ MLe m₁ m₁' := by
  obtain ⟨h, e, hts⟩ := read_ne_none h0
  obtain ⟨h', e', hle⟩ := hm.proof_some e
  obtain ⟨O, hO, hmem, hsub, -⟩ := hstep
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := read_mem e' hO hmem hsub
  refine ⟨V ⊔ h.lastVw, m, ⟨_, step_read e hts, ?_, Finset.empty_subset _,
    Finset.disjoint_empty_left _⟩,
    RA.View.sup_le (hV.trans (RA.View.le_sup_left _ _))
      (hle.last.2.trans (RA.View.le_sup_right _ _)), hm⟩
  rw [← hle.last.1]
  exact Set.mem_singleton _

theorem proof_nofault_write {l : 𝔸} {v : Val 𝔸} (hV : V ≤ V') (hm : MLe m m')
    (h0 : (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m ≠ none) :
    (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V')⟩ m' ≠ none := by
  obtain ⟨h, e, hts⟩ := write_ne_none h0
  obtain ⟨h', e', hle⟩ := hm.proof_some e
  rw [step_write e' (by rw [hle.firstTs]; exact hts.trans (hV l))]
  exact Option.some_ne_none _

theorem proof_up_write {l : 𝔸} {v : Val 𝔸} {B : Finset 𝔸} {b : PUnit} {V₁' : RA.View 𝔸} {m₁' : Mem 𝔸}
    (hV : V ≤ V') (hm : MLe m m') (h0 : (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m ≠ none)
    (hstep : (mach 𝔸).ActStep (⟨SEOpD16.write, ((l, v), V')⟩ : (asig 𝔸).Act) m' B (b, V₁') m₁') :
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨SEOpD16.write, ((l, v), V)⟩ : (asig 𝔸).Act) m B (b, V₁) m₁ ∧
      V₁ ≤ V₁' ∧ MLe m₁ m₁' := by
  obtain ⟨h, e, hts⟩ := write_ne_none h0
  obtain ⟨h', e', hle⟩ := hm.proof_some e
  obtain ⟨O, hO, hmem, hsub, -⟩ := hstep
  obtain ⟨-, rfl, t, ht, h1, h2, rfl, rfl⟩ := write_mem e' hO hmem hsub
  exact ⟨V.set l t, wr m l t ht v V, ⟨_, step_write e hts,
    ⟨t, ht, lt_of_le_of_lt (hV l) h1, by rw [← hle.lastTs]; exact h2, rfl⟩,
    Finset.empty_subset _, Finset.disjoint_empty_left _⟩, proof_set_mono hV l t, hm.proof_wr hV l t ht v⟩

theorem proof_up_alloc {v : Val 𝔸} {B : Finset 𝔸} {b : 𝔸} {V₁' : RA.View 𝔸} {m₁' : Mem 𝔸}
    (hV : V ≤ V') (hm : MLe m m')
    (hstep : (mach 𝔸).ActStep (⟨SEOpD16.alloc, (v, V')⟩ : (asig 𝔸).Act) m' B (b, V₁') m₁') :
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨SEOpD16.alloc, (v, V)⟩ : (asig 𝔸).Act) m B (b, V₁) m₁ ∧
      V₁ ≤ V₁' ∧ MLe m₁ m₁' := by
  obtain ⟨O, hO, hmem, hsub, -⟩ := hstep
  obtain ⟨rfl, hbm, hbv, hbV, t, ht, rfl, rfl⟩ := alloc_mem hO hmem hsub
  have hbm' : b ∉ supp (𝔸 := 𝔸) m := fun h => hbm (hm.proof_supp_subset h)
  have hsx : supp (𝔸 := 𝔸) (((b, V.set b t), wr m b t ht v V) : (𝔸 × RA.View 𝔸) × Mem 𝔸) =
      ({b} ∪ supp (V.set b t)) ∪ supp (wr m b t ht v V) := by
    rw [supp_prod, supp_prod, supp_name]
  refine ⟨V.set b t, wr m b t ht v V, ⟨_, step_alloc v V m,
    ⟨b, t, ht, hbm', hbv, fun h => hbV (RA.View.supp_subset_of_le hV h), rfl⟩, ?_,
    Finset.disjoint_singleton_left.2 hbm'⟩, proof_set_mono hV b t, hm.proof_wr hV b t ht v⟩
  refine Finset.singleton_subset_iff.2 ?_
  show b ∈ supp (𝔸 := 𝔸) (((b, V.set b t), wr m b t ht v V) : (𝔸 × RA.View 𝔸) × Mem 𝔸)
  rw [hsx]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self b))

theorem proof_nofault_free {l : 𝔸} (hV : V ≤ V') (hm : MLe m m')
    (h0 : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m ≠ none) :
    (mach 𝔸).step ⟨SEOpD16.free, (l, V')⟩ m' ≠ none := by
  obtain ⟨h, e, hts⟩ := free_ne_none h0
  obtain ⟨h', e', hle⟩ := hm.proof_some e
  rw [step_free e' (by rw [hle.firstTs]; exact hts.trans (hV l))]
  exact Option.some_ne_none _

theorem proof_up_free {l : 𝔸} {B : Finset 𝔸} {b : PUnit} {V₁' : RA.View 𝔸} {m₁' : Mem 𝔸}
    (hV : V ≤ V') (hm : MLe m m') (h0 : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m ≠ none)
    (hstep : (mach 𝔸).ActStep (⟨SEOpD16.free, (l, V')⟩ : (asig 𝔸).Act) m' B (b, V₁') m₁') :
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨SEOpD16.free, (l, V)⟩ : (asig 𝔸).Act) m B (b, V₁) m₁ ∧
      V₁ ≤ V₁' ∧ MLe m₁ m₁' := by
  obtain ⟨h, e, hts⟩ := free_ne_none h0
  obtain ⟨h', e', hle⟩ := hm.proof_some e
  obtain ⟨O, hO, hmem, hsub, -⟩ := hstep
  obtain ⟨-, rfl, rfl, rfl⟩ := free_mem e' hO hmem hsub
  exact ⟨V, FMap.erase m l, ⟨_, step_free e hts, Set.mem_singleton_iff.2 rfl,
    Finset.empty_subset _, Finset.disjoint_empty_left _⟩, hV, hm.proof_remove l⟩

theorem proof_up_flip {u : PUnit} {B : Finset 𝔸} {b : PUnit ⊕ PUnit} {V₁' : RA.View 𝔸} {m₁' : Mem 𝔸}
    (hV : V ≤ V') (hm : MLe m m')
    (hstep : (mach 𝔸).ActStep (⟨SEOpD16.flip, (u, V')⟩ : (asig 𝔸).Act) m' B (b, V₁') m₁') :
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨SEOpD16.flip, (u, V)⟩ : (asig 𝔸).Act) m B (b, V₁) m₁ ∧
      V₁ ≤ V₁' ∧ MLe m₁ m₁' := by
  obtain ⟨O, hO, hmem, hsub, -⟩ := hstep
  obtain ⟨rfl, rfl, rfl⟩ := flip_mem hO hmem hsub
  refine ⟨V, m, ⟨_, step_flip u V m, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩,
    hV, hm⟩
  cases b with
  | inl x => exact Or.inl rfl
  | inr x => exact Or.inr rfl

end Steps

theorem proof_msgOrder_nofault : ∀ (k : (Std.asigD16 𝔸).Kind) (v : (Std.asigD16 𝔸).Arg k)
    {V V' : RA.View 𝔸} {m m' : Mem 𝔸}, V ≤ V' → MLe m m' →
    (mach 𝔸).step (⟨k, (v, V)⟩ : ((Std.asigD16 𝔸).withView 𝔸).Act) m ≠ none →
    (mach 𝔸).step (⟨k, (v, V')⟩ : ((Std.asigD16 𝔸).withView 𝔸).Act) m' ≠ none := by
  intro k v V V' m m' hV hm h0
  cases k with
  | read => exact proof_nofault_read hV hm h0
  | write => exact proof_nofault_write (l := v.1) (v := v.2) hV hm h0
  | alloc => exact fun h => Option.some_ne_none _ ((step_alloc v V' m').symm.trans h)
  | free => exact proof_nofault_free hV hm h0
  | flip => exact fun h => Option.some_ne_none _ ((step_flip v V' m').symm.trans h)

theorem proof_msgOrder_step : ∀ (k : (Std.asigD16 𝔸).Kind) (v : (Std.asigD16 𝔸).Arg k)
    {V V' : RA.View 𝔸} {m m' : Mem 𝔸} (B : Finset 𝔸)
    (b : (Std.asigD16 𝔸).Ret k) (V₁' : RA.View 𝔸) (m₁' : Mem 𝔸), V ≤ V' → MLe m m' →
    (mach 𝔸).step (⟨k, (v, V)⟩ : ((Std.asigD16 𝔸).withView 𝔸).Act) m ≠ none →
    (mach 𝔸).ActStep (⟨k, (v, V')⟩ : ((Std.asigD16 𝔸).withView 𝔸).Act) m' B (b, V₁') m₁' →
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨k, (v, V)⟩ : ((Std.asigD16 𝔸).withView 𝔸).Act) m B (b, V₁) m₁ ∧ V₁ ≤ V₁' ∧
      MLe m₁ m₁' := by
  intro k v V V' m m' B b V₁' m₁' hV hm h0 hstep
  cases k with
  | read => exact proof_up_read hV hm h0 hstep
  | write => exact proof_up_write (l := v.1) (v := v.2) hV hm h0 hstep
  | alloc => exact proof_up_alloc hV hm hstep
  | free => exact proof_up_free hV hm h0 hstep
  | flip => exact proof_up_flip hV hm hstep

end RAV

end SSA
