module

public import Silmaril.SSA.RoundSides.State.Defs

/-! Fresh allocation in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

theorem init (known : Known E D σ q) {ids : Finset A} (sub : ids ⊆ D) :
    Invariant sem E D sym (Sides.start ids) (D, σ, q) := by
  have allow : ∀ i t, (Sides.start ids).permits sym i t := by
    intro i t
    cases i <;> simp [Sides.permits, Sides.start]
  have holds : ∀ i (p : Part A W F), (Sides.start ids).holds sym i p :=
    fun i _ b _ => allow i b
  refine ⟨known, ⟨subset_rfl, sub, Finset.empty_subset _, Finset.empty_subset _⟩,
    ⟨?_, ?_, ?_, holds _ _⟩⟩
  · constructor <;> simp [Sides.start]
  · refine ⟨?_, ?_, ?_⟩
    · intro a Q e eq
      exact ⟨fun _ _ => (Tbl.supports_th (Cfg.supports_tbl known.pool) eq).2.1, fun _ _ => holds _ _⟩
    · intro a Q e eq
      exact ⟨fun _ _ => (Tbl.supports_lk (Cfg.supports_tbl known.pool) eq).2.1, fun _ _ => holds _ _⟩
    · intro a Q e eq mode own
      simp [Sides.start] at own
  · exact ⟨fun _ _ _ _ => ⟨by simp [Sides.start], holds _ _⟩, fun _ _ _ _ => ⟨allow _ _, holds _ _⟩⟩

omit [Infinite A] in
theorem extend (m : Sides A) (i : Bool) (B C : Finset A) : Extends m (m.add i B C) := by
  cases i <;> constructor <;> simp [Sides.add]

omit [Infinite A] in
theorem reserve (h : Reserved D₀ m D) {D' : Finset A} (hd : D ⊆ D') (hb : B ⊆ D') (hc : C ⊆ D') :
    Reserved D₀ (m.add i B C) D' := by
  cases i
  · exact ⟨h.initial.trans hd, h.ids.trans hd, h.inside.trans hd, Finset.union_subset (h.outside.trans hd) hb⟩
  · exact ⟨h.initial.trans hd, Finset.union_subset (h.ids.trans hd) hc,
      Finset.union_subset (h.inside.trans hd) hb, h.outside.trans hd⟩

omit [Infinite A] in
private theorem separate (h : m.Separate D₀) (hr : Reserved D₀ m D) (hb : Disjoint B D) (hc : Disjoint C D) :
    (m.add i B C).Separate D₀ := by
  cases i
  · exact ⟨h.initialIn, Finset.disjoint_union_right.mpr ⟨h.initialOut, hb.symm.mono_left hr.initial⟩,
      Finset.disjoint_union_right.mpr ⟨h.entries, hb.symm.mono_left hr.inside⟩,
      Finset.disjoint_union_right.mpr ⟨h.threads, hb.symm.mono_left hr.ids⟩⟩
  · exact ⟨Finset.disjoint_union_right.mpr ⟨h.initialIn, hb.symm.mono_left hr.initial⟩, h.initialOut,
      Finset.disjoint_union_left.mpr ⟨h.entries, hb.mono_right hr.outside⟩,
      Finset.disjoint_union_left.mpr ⟨h.threads, hc.mono_right hr.outside⟩⟩

theorem refresh (named : TokNamed sem) (h : Invariant sem E D₀ sym m (D, σ, q))
    (hb : Disjoint B D) (hc : Disjoint C D) :
    Separated sem D₀ (m.add i B C) sym σ (E.part q) := by
  let n := m.add i B C
  have left : ∀ a ∈ D, a ∈ n.inside ↔ a ∈ m.inside := by
    intro a ha
    cases i <;> simp [n, Sides.add, Finset.disjoint_right.mp hb ha]
  have right : ∀ a ∈ D, a ∈ n.outside ↔ a ∈ m.outside := by
    intro a ha
    cases i <;> simp [n, Sides.add, Finset.disjoint_right.mp hb ha]
  have ids : ∀ a ∈ D, a ∈ n.ids ↔ a ∈ m.ids := by
    intro a ha
    cases i <;> simp [n, Sides.add, Finset.disjoint_right.mp hc ha]
  have allow : ∀ s j a, a ∈ D → (n.permits s j a ↔ m.permits s j a) := by
    intro s j a ha
    cases j <;> simp [Sides.permits, left a ha, right a ha]
  have keep : ∀ s j (p : Part A W F), keys p ⊆ D → m.holds s j p → n.holds s j p :=
    fun s j _ sub ok a ha => (allow s j a (sub ha)).mpr (ok a ha)
  have entry : ∀ a Q (p : Part A W F), a ∈ D → keys p ⊆ D →
      Entry D₀ m sym a Q p → Entry D₀ n sym a Q p := by
    intro a Q p ha sub he
    exact ⟨fun x y => he.original ((left a ha).not.mp x) ((right a ha).not.mp y),
      fun j ok => keep sym j p sub (he.stored j ((allow sym j a ha).mp ok))⟩
  obtain ⟨known, hr, sep, tbl, slots, env⟩ := h
  have ht := Cfg.supports_tbl known.pool
  refine ⟨separate sep hr hb hc, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro a Q e eq
    obtain ⟨ha, _, he⟩ := Tbl.supports_th ht eq
    refine entry _ _ _ ha ?_ (tbl.thread _ _ _ eq)
    cases e with
    | running => simp [ThrE.part]
    | stopped p => exact (keys_part p).trans (ThrE.supp_of_stopped he)
  · intro a Q e eq
    obtain ⟨ha, _, he⟩ := Tbl.supports_lk ht eq
    refine entry _ _ _ ha ?_ (tbl.lock _ _ _ eq)
    cases e with
    | held => simp [LockE.part]
    | free r => exact (keys_part r).trans (LockE.supp_of_free he)
  · intro a Q e eq mode own p hp
    obtain ⟨ha, hQ, _⟩ := Tbl.supports_lk ht eq
    exact keep _ _ p ((keys_tokens p).trans ((named _ _ hp).trans hQ))
      (tbl.future _ _ _ eq mode ((left a ha).mp own) _ hp)
  · intro t c p eq
    obtain ⟨ha, _, hp⟩ := Cfg.supports_thr known.pool eq
    obtain ⟨who, ok⟩ := slots.live _ _ _ eq
    have sel : n.selected t = m.selected t := by simp [Sides.selected, ids t ha]
    exact ⟨fun x => (ids t ha).mpr (who ((left t ha).mp x)),
      sel.symm ▸ keep sym _ p ((keys_part p).trans hp) ok⟩
  · intro t x p eq
    obtain ⟨ha, _, hp⟩ := Cfg.supports_out known.pool eq
    obtain ⟨who, ok⟩ := slots.result _ _ _ eq
    exact ⟨(allow _ _ _ ha).mpr who, keep _ _ p ((keys_part p).trans hp) ok⟩
  · exact keep _ _ _ ((keys_part _).trans (known.env.supp_part subset_rfl known.state)) env

end SSA.Pool.RoundSides.Proofs
