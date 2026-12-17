module

public import Silmaril.SSA.KrishnaswamiPoolLazySeen.Comparison.Defs
import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thread.PoolLazy.Thms

/- Independent Silmaril comparison of Neel Krishnaswami's lazy observer
   at dc3d3179 and 93091d3d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V93091d3d.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml Y Z Q : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [MulAction (FinPerm 𝔸) Q] {M : Machine 𝔸 S W}

theorem LzSt.proof_supports_forget_iff (x : LzSt 𝔸 S W Fml Y Q) (s : Finset 𝔸) :
    Supports (↑s : Set 𝔸) x ↔ Supports (↑s : Set 𝔸) x.forget ∧ x.seen ⊆ s := by
  rw [LzSt.supports_iff, SSA.SC.Pool.LzSt.supports_iff]
  simp only [LzSt.forget, and_assoc]

theorem LzSt.proof_fresh_iff (x : LzSt 𝔸 S W Fml Y Q) (a : 𝔸) :
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x ∧ a ∉ s) ↔
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x.forget ∧ a ∉ s) ∧ a ∉ x.seen := by
  constructor
  · rintro ⟨s, hs, ha⟩
    obtain ⟨hf, hsn⟩ := (x.proof_supports_forget_iff s).mp hs
    exact ⟨⟨s, hf, ha⟩, fun h => ha (hsn h)⟩
  · rintro ⟨⟨s, hs, ha⟩, hn⟩
    refine ⟨s ∪ x.seen, (x.proof_supports_forget_iff _).mpr ⟨?_, Finset.subset_union_right⟩, ?_⟩
    · exact hs.mono (Finset.coe_subset.mpr Finset.subset_union_left)
    · simp [ha, hn]

theorem LzBd.proof_forget {x y : LzSt 𝔸 S W Fml Y Q} {l : MvLbl 𝔸 W Fml Z}
    (h : LzBd x l y) : SSA.SC.Pool.LzBd x.forget l y.forget := by
  induction h with
  | one hw hu hs hd => exact .one hw hu ((LzSt.proof_fresh_iff _ _).mp hs).1 hd
  | more _ hw hu hs ih => exact .more ih hw hu ((LzSt.proof_fresh_iff _ _).mp hs).1

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G B N : Finset 𝔸}
  {hid : E.Q → Finset 𝔸} {F : E.Q → Prop} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x y : LzSt 𝔸 S W Fml Y E.Q}

theorem LzThr.proof_forget (h : LzThr M sem E G Rs x B N l y) :
    SSA.SC.Pool.LzThr M sem E (G ∪ x.seen) Rs x.forget B N l y.forget := by
  cases h with
  | out a b c d => exact .out a b c d
  | own a b c d e f g => exact .own a b c d e f g
  | resume a b c d e =>
    refine .resume a b c ?_ e
    intro s hGs hs
    exact d s (Finset.subset_union_left.trans hGs)
      ((LzSt.proof_supports_forget_iff _ s).mpr ⟨hs, Finset.subset_union_right.trans hGs⟩)

theorem LzThr.proof_record {a b : SSA.SC.Pool.LzSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (h : SSA.SC.Pool.LzThr M sem E (G ∪ sn) Rs a B N l b) :
    LzThr M sem E G Rs (LzSt.record a sn) B N l (LzSt.record b (sn ∪ B ∪ l.names)) := by
  cases h with
  | out a b c d => exact .out a b c d
  | own a b c d e f g =>
    simp only [MvLbl.names, Finset.union_empty]
    exact .own a b c d e f g
  | resume a b c d e =>
    refine .resume a b c ?_ e
    intro s hGs hs
    obtain ⟨hf, hsn⟩ := (LzSt.proof_supports_forget_iff _ s).mp hs
    exact d s (Finset.union_subset hGs hsn) hf

theorem Env.proof_rest_history (h : (Env.rest M sem E G hid Rs F).move x B N l acc y) :
    y.seen = x.seen ∪ B ∪ l.names ∧ y.bound = x.bound := by
  rcases h.1 with ⟨ht, _⟩ | ⟨hp, rfl, _⟩ | ⟨_, _, _, _, _, _, hb, hs⟩
  · cases ht <;> simp only [MvLbl.names, Finset.union_empty, and_self]
  · cases hp <;> simp only [Finset.union_empty, and_self]
  · exact ⟨hs, hb⟩

theorem Env.proof_rest_iff (x y : LzSt 𝔸 S W Fml Y E.Q) :
    (Env.rest M sem E G (fun _ => ∅) Rs F).move x B N l acc y ↔
      (SSA.SC.Pool.Env.rest M sem E (G ∪ x.seen) Rs F).move x.forget B N l acc y.forget ∧
      y.seen = x.seen ∪ B ∪ l.names := by
  constructor
  · intro h
    refine ⟨⟨?_, h.2⟩, (Env.proof_rest_history h).1⟩
    rcases h.1 with ⟨ht, hf, _⟩ | ⟨hp, hb, hn, hm, _⟩ | ⟨k, hr, hm, hc, hw, hp, hd, _⟩
    · exact .inl ⟨ht.proof_forget, hf⟩
    · refine .inr (.inl ⟨?_, hb, hn, hm⟩)
      cases hp with
      | rel a b c => exact .rel a b c
      | stop a b c d => exact .stop a b c d
      | gone a b c d e => exact .gone a b c d e
    · exact .inr (.inr ⟨k, hr, hm, hc, hw, hp, hd⟩)
  · rintro ⟨⟨h, hd⟩, hs⟩
    refine ⟨?_, hd⟩
    rcases h with ⟨ht, hf⟩ | ⟨hp, rfl, hn, hm⟩ | ⟨k, hr, hm, hc, hw, hp, hb⟩
    · have ht' := LzThr.proof_record ht
      rw [← hs] at ht'
      exact .inl ⟨ht', hf, Finset.disjoint_empty_right _⟩
    · refine .inr (.inl ⟨?_, rfl, hn, hm, Finset.disjoint_empty_right _⟩)
      have liftPub : ∀ {a b : SSA.SC.Pool.LzSt 𝔸 S W Fml Y E.Q} {k : MvLbl 𝔸 W Fml Z},
          SSA.SC.Pool.LzPub sem E a k b →
          LzPub sem E (LzSt.record a x.seen) k (LzSt.record b (x.seen ∪ k.names)) := by
        intro a b k pub
        cases pub with
        | rel a b c => exact .rel a b c
        | stop a b c d => exact .stop a b c d
        | gone a b c d e => exact .gone a b c d e
      rw [Finset.union_empty] at hs
      have hx := liftPub hp
      rw [← hs] at hx
      exact hx
    · exact .inr (.inr ⟨k, hr, hm, hc, hw, hp, hb, hs⟩)

theorem LzSt.proof_fresh_not_history {z : LzSt 𝔸 S W Fml Y Q} {u : 𝔸}
    (h : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) z ∧ u ∉ s) : u ∉ z.history := by
  obtain ⟨s, hs, hu⟩ := h
  obtain ⟨_, _, _, _, _, bd, sn⟩ := LzSt.supports_iff.mp hs
  rintro (h | ⟨b, hb, rfl | rfl⟩)
  · exact hu (sn h)
  · exact hu (bd b hb).1
  · exact hu (bd b hb).2

omit [Infinite 𝔸] in
theorem LzSt.proof_history_bind (z : LzSt 𝔸 S W Fml Y Q) (w u : 𝔸) :
    z.history ⊆ (z.bind w u).history := by
  intro a ha
  by_cases hw : a = w
  · exact .inr ⟨(w, u), List.mem_cons_self, .inl hw⟩
  by_cases hu : a = u
  · exact .inr ⟨(w, u), List.mem_cons_self, .inr hu⟩
  have same := FinPerm.swap_apply_of_ne_of_ne hw hu
  rcases ha with ha | ⟨b, hb, eq⟩
  · exact .inl (Finset.mem_map.mpr ⟨a, ha, same⟩)
  · refine .inr ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hb), ?_⟩
    rcases eq with rfl | rfl
    · exact .inl same.symm
    · exact .inr same.symm

theorem LzBd.proof_history_mono {a b : LzSt 𝔸 S W Fml Y Q} (h : LzBd a l b) :
    a.history ⊆ b.history := by
  induction h with
  | one => exact LzSt.proof_history_bind _ _ _
  | more _ _ _ _ ih => exact ih.trans (LzSt.proof_history_bind _ _ _)

theorem LzBd.proof_exists_fresh {a b : LzSt 𝔸 S W Fml Y Q} (h : LzBd a l b) :
    ∃ u ∈ l.given, u ∉ a.history := by
  induction h with
  | one _ hu hs _ => exact ⟨_, hu, LzSt.proof_fresh_not_history hs⟩
  | more _ _ _ _ ih => exact ih

theorem Env.proof_lazy_history {a b : (Env.lazy M sem E G hid Rs F).Q}
    (h : (Env.lazy M sem E G hid Rs F).move a B N l acc b) :
    lazyHistory a ⊆ lazyHistory b ∧ ↑(B ∪ l.names) ⊆ lazyHistory b := by
  have rest : ∀ x y : LzSt 𝔸 S W Fml Y E.Q, (Env.rest M sem E G hid Rs F).move x B N l acc y →
      x.history ⊆ y.history ∧ ↑(B ∪ l.names) ⊆ y.history := by
    intro x y step
    obtain ⟨hs, hb⟩ := Env.proof_rest_history step
    rw [Finset.union_assoc] at hs
    constructor
    · rintro i (hi | ⟨k, hk, eq⟩)
      · exact .inl (hs.symm ▸ Finset.mem_union_left _ hi)
      · exact .inr ⟨k, hb.symm ▸ hk, eq⟩
    · intro i hi
      exact .inl (hs.symm ▸ Finset.mem_union_right _ hi)
  rcases a with x | ⟨x, p⟩ <;> rcases b with y | ⟨y, p'⟩
  · exact rest x y h
  · obtain ⟨z, bd, step, _⟩ := h
    obtain ⟨hm, hn⟩ := rest z y step
    exact ⟨bd.proof_history_mono.trans hm, hn⟩
  · obtain ⟨rfl, rfl, _, rfl, _⟩ := h
    exact ⟨Set.Subset.rfl, by simp [MvLbl.names]⟩
  · exact h.elim

theorem Env.proof_reach_lazy_history {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazy M sem E G hid Rs F).Q}
    (h : (sys M sem (Env.lazy M sem E G hid Rs F)).Reach a b) :
    lazyHistory a.2.2 ⊆ lazyHistory b.2.2 := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ tr ih =>
    rcases tr with st | ⟨_, mv⟩
    · cases st; exact ih
    · cases mv with
      | mk _ h _ _ _ => exact ih.trans (Env.proof_lazy_history h).1

theorem Env.proof_fresh_after_move {a b : (Env.lazy M sem E G hid Rs F).Q}
    {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {k : MvLbl 𝔸 W Fml Z}
    {z : LzSt 𝔸 S W Fml Y E.Q} {u : 𝔸}
    (hm : (Env.lazy M sem E G hid Rs F).move a B N l acc b)
    (hr : (sys M sem (Env.lazy M sem E G hid Rs F)).Reach (D, σ, b) (D', σ', .inl x))
    (hb : x = z ∨ LzBd x k z)
    (hf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) z ∧ u ∉ s) : u ∉ B ∪ l.names := by
  have hz : x.history ⊆ z.history := hb.elim (fun e => e ▸ Set.Subset.rfl) LzBd.proof_history_mono
  intro hu
  exact LzSt.proof_fresh_not_history hf (hz (Env.proof_reach_lazy_history hr ((Env.proof_lazy_history hm).2 hu)))

end SSA.V93091d3d.SC.Pool
