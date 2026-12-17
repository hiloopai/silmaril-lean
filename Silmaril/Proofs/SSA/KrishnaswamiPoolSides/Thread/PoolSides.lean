module

public import Silmaril.SSA.KrishnaswamiPoolSides.Thread.PoolSides.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSides.lean
   Revision efc4d371f26243b144b542219110dfae3b6fc4c4. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace FMap.Proofs

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] {m : FMap 𝔸 β} {a n : 𝔸} {b x : β}

theorem val_insert_eq_some (h : (m.insert a b).val n = some x) :
    m.val n = some x ∨ (n = a ∧ x = b) := by
  by_cases hn : n = a
  · rw [hn, val_insert_self] at h
    exact Or.inr ⟨hn, (Option.some.inj h).symm⟩
  · rw [val_insert_of_ne _ hn] at h
    exact Or.inl h

theorem val_erase_eq_some (h : (m.erase a).val n = some x) : m.val n = some x := by
  by_cases hn : n = a
  · rw [hn, val_erase_self] at h
    cases h
  · rwa [val_erase_of_ne _ hn] at h

end FMap.Proofs

namespace SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

theorem tk_join {p q r : Part 𝔸 W Fml} (h : Join p q r) : tk r = tk p ∪ tk q := by
  obtain ⟨-, h1, h2, h3⟩ := part_join_iff.1 h
  unfold tk
  rw [FMap.join_dom h1, FMap.join_dom h2, FMap.join_dom h3]
  ext x
  simp only [Finset.mem_union]
  tauto

theorem tk_subset_left {p q r : Part 𝔸 W Fml} (h : Join p q r) : tk p ⊆ tk r := by
  rw [tk_join h]
  exact Finset.subset_union_left

theorem tk_subset_right {p q r : Part 𝔸 W Fml} (h : Join p q r) : tk q ⊆ tk r := by
  rw [tk_join h]
  exact Finset.subset_union_right

omit [NomSepAlg 𝔸 W] in
theorem tk_subset_supp (p : Part 𝔸 W Fml) : tk p ⊆ supp (𝔸 := 𝔸) p.2 := by
  have e1 : supp (𝔸 := 𝔸) p.2 = supp p.2.1 ∪ supp p.2.2 := supp_prod p.2.1 p.2.2
  have e2 : supp (𝔸 := 𝔸) p.2.2 = supp p.2.2.1 ∪ supp p.2.2.2 := supp_prod p.2.2.1 p.2.2.2
  rw [e1, e2]
  exact Finset.union_subset (Finset.union_subset
    ((FMap.dom_subset_supp _).trans Finset.subset_union_left)
    ((FMap.dom_subset_supp _).trans (Finset.subset_union_left.trans Finset.subset_union_right)))
    ((FMap.dom_subset_supp _).trans (Finset.subset_union_right.trans Finset.subset_union_right))

theorem tk_subset_supp_part (p : Part 𝔸 W Fml) : tk p ⊆ supp (𝔸 := 𝔸) p := by
  have e : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
  rw [e]
  exact (tk_subset_supp p).trans Finset.subset_union_right

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem tk_eq_of_snd {p q : Part 𝔸 W Fml} (h : p.2 = q.2) : tk p = tk q := by
  unfold tk
  rw [h]

namespace Tbl

variable {T : Tbl 𝔸 W Fml} {n a : 𝔸} {φ Q : Fml} {r : Part 𝔸 W Fml}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Has.of_thIns {e : ThrE (Part 𝔸 W Fml)} (h : (T.thIns a (Q, e)).Has n φ) :
    T.Has n φ ∨ (n = a ∧ φ = Q) := by
  rcases h with h | ⟨e', h⟩
  · exact Or.inl (Or.inl h)
  · rcases FMap.Proofs.val_insert_eq_some h with h | ⟨hn, he⟩
    · exact Or.inl (Or.inr ⟨e', h⟩)
    · exact Or.inr ⟨hn, (Prod.mk.inj he).1⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Keeps.of_thIns {e : ThrE (Part 𝔸 W Fml)} (h : (T.thIns a (Q, e)).Keeps n φ r) :
    T.Keeps n φ r ∨ (n = a ∧ φ = Q ∧ e = .stopped r) := by
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · rcases FMap.Proofs.val_insert_eq_some h with h | ⟨hn, he⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨hn, (Prod.mk.inj he).1, (Prod.mk.inj he).2.symm⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Has.of_lkIns {e : LockE (Part 𝔸 W Fml)} (h : (T.lkIns a (Q, e)).Has n φ) :
    T.Has n φ ∨ (n = a ∧ φ = Q) := by
  rcases h with ⟨e', h⟩ | h
  · rcases FMap.Proofs.val_insert_eq_some h with h | ⟨hn, he⟩
    · exact Or.inl (Or.inl ⟨e', h⟩)
    · exact Or.inr ⟨hn, (Prod.mk.inj he).1⟩
  · exact Or.inl (Or.inr h)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Keeps.of_lkIns {e : LockE (Part 𝔸 W Fml)} (h : (T.lkIns a (Q, e)).Keeps n φ r) :
    T.Keeps n φ r ∨ (n = a ∧ φ = Q ∧ e = .free r) := by
  rcases h with h | h
  · rcases FMap.Proofs.val_insert_eq_some h with h | ⟨hn, he⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨hn, (Prod.mk.inj he).1, (Prod.mk.inj he).2.symm⟩
  · exact Or.inl (Or.inr h)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Has.of_thDel (h : (T.thDel a).Has n φ) : T.Has n φ := by
  rcases h with h | ⟨e', h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e', FMap.Proofs.val_erase_eq_some h⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Keeps.of_thDel (h : (T.thDel a).Keeps n φ r) : T.Keeps n φ r := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (FMap.Proofs.val_erase_eq_some h)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Has.of_lkDel (h : (T.lkDel a).Has n φ) : T.Has n φ := by
  rcases h with ⟨e', h⟩ | h
  · exact Or.inl ⟨e', FMap.Proofs.val_erase_eq_some h⟩
  · exact Or.inr h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Keeps.of_lkDel (h : (T.lkDel a).Keeps n φ r) : T.Keeps n φ r := by
  rcases h with h | h
  · exact Or.inl (FMap.Proofs.val_erase_eq_some h)
  · exact Or.inr h

end Tbl

variable {sem : Fml → Set (Part 𝔸 W Fml)} {D₀ N₁ N₂ No Nf : Finset 𝔸}

omit [NomSepAlg 𝔸 W] in
theorem TblSides.symm {T : Tbl 𝔸 W Fml} (h : TblSides D₀ N₁ N₂ T) : TblSides D₀ N₂ N₁ T :=
  ⟨fun n φ hh h2 h1 => h.old n φ hh h1 h2, h.keep₂, h.keep₁⟩

omit [NomSepAlg 𝔸 W] in
theorem TblSides.sub {T T' : Tbl 𝔸 W Fml} (h : TblSides D₀ N₁ N₂ T)
    (hH : ∀ n φ, T'.Has n φ → T.Has n φ) (hK : ∀ n φ r, T'.Keeps n φ r → T.Keeps n φ r) :
    TblSides D₀ N₁ N₂ T' :=
  ⟨fun n φ hh => h.old n φ (hH n φ hh), fun n φ r hk => h.keep₁ n φ r (hK n φ r hk),
    fun n φ r hk => h.keep₂ n φ r (hK n φ r hk)⟩

theorem TAct.sides (hF : TokNamed sem) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h : TAct sem T p l T' p') (hT : TblSides D₀ No Nf T)
    (hp : Disjoint (tk p) Nf) (hNo : Disjoint No D₀) (hmade : Disjoint l.made Nf)
    (hkept : ∀ n φ r, T.Keeps n φ r → Disjoint (tk r) l.made)
    (hstop : ∀ a pq, l = .stop a pq → a ∉ Nf) :
    TblSides D₀ (No ∪ l.made) Nf T' ∧ Disjoint (tk p') Nf := by
  -- by (F), a part of the formula of an entry that neither side made has no token of `No`
  have hold : ∀ {n : 𝔸} {φ : Fml} {r : Part 𝔸 W Fml}, T.Has n φ → n ∉ No → n ∉ Nf → r ∈ sem φ →
      Disjoint (tk r) No := fun hh h1 h2 hr =>
    (hNo.mono_right (((tk_subset_supp _).trans (hF _ _ hr)).trans (hT.old _ _ hh h1 h2))).symm
  cases h with
  | fork a Q hn hj =>
    simp only [Lbl.made] at hmade hkept ⊢
    refine ⟨⟨fun n φ hh h1 h2 => ?_, fun n φ r hk h1 => ?_, fun n φ r hk h2 => ?_⟩, ?_⟩
    · rcases Tbl.Has.of_thIns hh with hh | ⟨rfl, -⟩
      · exact hT.old n φ hh (fun h => h1 (Finset.mem_union_left _ h)) h2
      · exact (h1 (Finset.mem_union_right _ (Finset.mem_singleton_self _))).elim
    · rcases Tbl.Keeps.of_thIns hk with hk | ⟨-, -, e⟩
      · exact Finset.disjoint_union_right.2
          ⟨hT.keep₁ n φ r hk fun h => h1 (Finset.mem_union_left _ h), hkept n φ r hk⟩
      · cases e
    · rcases Tbl.Keeps.of_thIns hk with hk | ⟨-, -, e⟩
      · exact hT.keep₂ n φ r hk h2
      · cases e
    · rw [tk_join hj, tk_hdl]
      exact Finset.disjoint_union_left.2 ⟨hp, hmade⟩
  | stop a Q pq ht hq hj =>
    simp only [Lbl.made, Finset.union_empty]
    have haf : a ∉ Nf := hstop a pq rfl
    refine ⟨⟨fun n φ hh h1 h2 => ?_, fun n φ r hk h1 => ?_, fun n φ r hk h2 => ?_⟩,
      hp.mono_left (tk_subset_right hj)⟩
    · rcases Tbl.Has.of_thIns hh with hh | ⟨rfl, rfl⟩
      · exact hT.old n φ hh h1 h2
      · exact hT.old _ _ (Or.inr ⟨_, ht⟩) h1 h2
    · rcases Tbl.Keeps.of_thIns hk with hk | ⟨rfl, rfl, e⟩
      · exact hT.keep₁ n φ r hk h1
      · cases e
        exact hold (Or.inr ⟨_, ht⟩) h1 haf hq
    · rcases Tbl.Keeps.of_thIns hk with hk | ⟨-, -, e⟩
      · exact hT.keep₂ n φ r hk h2
      · cases e
        exact hp.mono_left (tk_subset_left hj)
  | join a Q pq hj ht hj' =>
    simp only [Lbl.made, Finset.union_empty]
    have ha : a ∉ Nf := Finset.disjoint_left.1 hp (by
      rw [tk_join hj, tk_hdl]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self a))
    refine ⟨TblSides.sub hT (fun n φ hh => Tbl.Has.of_thDel hh) (fun n φ r hk => Tbl.Keeps.of_thDel hk), ?_⟩
    rw [tk_join hj']
    exact Finset.disjoint_union_left.2
      ⟨hp.mono_left (tk_subset_left hj), hT.keep₂ a Q pq (Or.inr ht) ha⟩
  | detach a Q e hj hemp ht he =>
    simp only [Lbl.made, Finset.union_empty]
    exact ⟨TblSides.sub hT (fun n φ hh => Tbl.Has.of_thDel hh) (fun n φ r hk => Tbl.Keeps.of_thDel hk),
      hp.mono_left (tk_subset_left hj)⟩
  | newlock ℓ R pR hP hn hR hj hj' =>
    simp only [Lbl.made] at hmade hkept ⊢
    refine ⟨⟨fun n φ hh h1 h2 => ?_, fun n φ r hk h1 => ?_, fun n φ r hk h2 => ?_⟩, ?_⟩
    · rcases Tbl.Has.of_lkIns hh with hh | ⟨rfl, -⟩
      · exact hT.old n φ hh (fun h => h1 (Finset.mem_union_left _ h)) h2
      · exact (h1 (Finset.mem_union_right _ (Finset.mem_singleton_self _))).elim
    · rcases Tbl.Keeps.of_lkIns hk with hk | ⟨rfl, -, -⟩
      · exact Finset.disjoint_union_right.2
          ⟨hT.keep₁ n φ r hk fun h => h1 (Finset.mem_union_left _ h), hkept n φ r hk⟩
      · exact (h1 (Finset.mem_union_right _ (Finset.mem_singleton_self _))).elim
    · rcases Tbl.Keeps.of_lkIns hk with hk | ⟨-, -, e⟩
      · exact hT.keep₂ n φ r hk h2
      · cases e
        exact hp.mono_left (tk_subset_left hj)
    · rw [tk_join hj', tk_cell]
      exact Finset.disjoint_union_left.2 ⟨hp.mono_left (tk_subset_right hj), hmade⟩
  | acquire ℓ cl r hheld hj ht hj₁ hj' =>
    simp only [Lbl.made, Finset.union_empty]
    have hℓ : ℓ ∉ Nf := Finset.disjoint_left.1 hp (by
      rw [tk_join hj, tk_cell]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ))
    refine ⟨TblSides.sub hT (fun n φ hh => ?_) (fun n φ r' hk => ?_), ?_⟩
    · rcases Tbl.Has.of_lkIns hh with hh | ⟨rfl, rfl⟩
      · exact hh
      · exact Or.inl ⟨_, ht⟩
    · rcases Tbl.Keeps.of_lkIns hk with hk | ⟨-, -, e⟩
      · exact hk
      · cases e
    · rw [tk_join hj', tk_join hj₁, tk_cell]
      exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨hp.mono_left (tk_subset_left hj), Finset.disjoint_singleton_left.2 hℓ⟩,
        hT.keep₂ ℓ cl.fml r (Or.inl ht) hℓ⟩
  | release ℓ cl pR hheld hj ht hR hj₁ hj' =>
    simp only [Lbl.made, Finset.union_empty]
    have hℓ : ℓ ∉ Nf := Finset.disjoint_left.1 hp (by
      rw [tk_join hj, tk_cell]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ))
    have hp₀ := hp.mono_left (tk_subset_left hj)
    refine ⟨⟨fun n φ hh h1 h2 => ?_, fun n φ r hk h1 => ?_, fun n φ r hk h2 => ?_⟩, ?_⟩
    · rcases Tbl.Has.of_lkIns hh with hh | ⟨rfl, rfl⟩
      · exact hT.old n φ hh h1 h2
      · exact hT.old _ _ (Or.inl ⟨_, ht⟩) h1 h2
    · rcases Tbl.Keeps.of_lkIns hk with hk | ⟨rfl, rfl, e⟩
      · exact hT.keep₁ n φ r hk h1
      · cases e
        exact hold (Or.inl ⟨_, ht⟩) h1 hℓ hR
    · rcases Tbl.Keeps.of_lkIns hk with hk | ⟨-, -, e⟩
      · exact hT.keep₂ n φ r hk h2
      · cases e
        exact hp₀.mono_left (tk_subset_left hj₁)
    · rw [tk_join hj', tk_cell]
      exact Finset.disjoint_union_left.2
        ⟨hp₀.mono_left (tk_subset_right hj₁), Finset.disjoint_singleton_left.2 hℓ⟩
  | destroy ℓ R r hj ht hj' =>
    simp only [Lbl.made, Finset.union_empty]
    have hℓ : ℓ ∉ Nf := Finset.disjoint_left.1 hp (by
      rw [tk_join hj, tk_cell]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ))
    refine ⟨TblSides.sub hT (fun n φ hh => Tbl.Has.of_lkDel hh) (fun n φ r hk => Tbl.Keeps.of_lkDel hk), ?_⟩
    rw [tk_join hj']
    exact Finset.disjoint_union_left.2
      ⟨hp.mono_left (tk_subset_left hj), hT.keep₂ ℓ R r (Or.inl ht) hℓ⟩

theorem EAct.sides (hF : TokNamed sem) {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h : EAct sem T g l T' g') (hT : TblSides D₀ No Nf T)
    (hg : Disjoint (tk g) Nf) (hNo : Disjoint No D₀) (hmade : Disjoint l.made Nf)
    (hkept : ∀ n φ r, T.Keeps n φ r → Disjoint (tk r) l.made) :
    TblSides D₀ (No ∪ l.made) Nf T' ∧ Disjoint (tk g') Nf := by
  cases h with
  | fork a Q hact hj =>
    obtain ⟨h1, h2⟩ := TAct.sides hF hact hT hg hNo hmade hkept (fun a' pq e => by cases e)
    refine ⟨h1, ?_⟩
    rw [tk_join hj, tk_runTok]
    exact Finset.disjoint_union_left.2 ⟨h2, hmade⟩
  | stop a Q pq hj ht hact =>
    have ha : a ∉ Nf := Finset.disjoint_left.1 hg (by
      rw [tk_join hj, tk_runTok]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self a))
    exact TAct.sides hF hact hT (hg.mono_left (tk_subset_left hj)) hNo hmade hkept
      (fun a' pq' e => by cases e; exact ha)
  | gone a Q pq hj ht hq =>
    refine ⟨?_, hg.mono_left (tk_subset_left hj)⟩
    simp only [Lbl.made, Finset.union_empty]
    exact hT
  | node hl hact =>
    exact TAct.sides hF hact hT hg hNo hmade hkept (fun a pq e => by subst e; exact False.elim hl)

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {A NA NB D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q}

theorem Known.tk_thr (hK : Known E D σ q) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) : tk p ⊆ D :=
  (tk_subset_supp_part p).trans (Cfg.supports_thr hK.pool ht).2.2

theorem Known.tk_keeps (hK : Known E D σ q) {n : 𝔸} {φ : Fml} {r : Part 𝔸 W Fml}
    (h : σ.toTbl.Keeps n φ r) : tk r ⊆ D := by
  rcases h with h | h
  · exact (tk_subset_supp_part r).trans
      (LockE.supp_of_free (Tbl.supports_lk (Cfg.supports_tbl hK.pool) h).2.2)
  · exact (tk_subset_supp_part r).trans
      (ThrE.supp_of_stopped (Tbl.supports_th (Cfg.supports_tbl hK.pool) h).2.2)

theorem Known.tk_out (hK : Known E D σ q) {t : 𝔸} {x : X} {r : Part 𝔸 W Fml}
    (h : σ.out.val t = some (x, r)) : tk r ⊆ D :=
  (tk_subset_supp_part r).trans (Cfg.supports_out hK.pool h).2.2

theorem Known.tk_env (hK : Known E D σ q) : tk (E.part q) ⊆ D :=
  (tk_subset_supp_part _).trans (hK.env.supp_part (Finset.Subset.refl _) hK.state)

theorem Sides.init (hK : Known E D σ q) (hA : A ⊆ D) : Sides E D A ∅ ∅ (D, σ, q) where
  known := hK
  d₀ := Finset.Subset.refl _
  a := hA
  na := Finset.empty_subset _
  nb := Finset.empty_subset _
  naD := Finset.disjoint_empty_left _
  nbD := Finset.disjoint_empty_left _
  aNB := Finset.disjoint_empty_right _
  poolNA t _ h := (Finset.notMem_empty t h).elim
  tbl := by
    refine ⟨fun n φ hh _ _ => ?_, fun _ _ _ _ _ => Finset.disjoint_empty_right _,
      fun _ _ _ _ _ => Finset.disjoint_empty_right _⟩
    rcases hh with ⟨e, h⟩ | ⟨e, h⟩
    · exact (Tbl.supports_lk (Cfg.supports_tbl hK.pool) h).2.1
    · exact (Tbl.supports_th (Cfg.supports_tbl hK.pool) h).2.1
  thrA _ _ _ _ _ := Finset.disjoint_empty_right _
  thrB _ _ _ _ _ := Finset.disjoint_empty_right _
  env := Finset.disjoint_empty_right _
  out t _ _ _ := ⟨Finset.notMem_empty t, Finset.disjoint_empty_right _⟩

theorem Sides.frame {FA FNA FNB : Finset 𝔸} (h : Sides E D₀ A NA NB (D, σ, q))
    (hK : Known E D' σ' q') (hD : D ⊆ D')
    (hFA : Disjoint FA D) (hFNA : Disjoint FNA D) (hFNB : Disjoint FNB D)
    (hFA' : FA ⊆ D') (hFNA' : FNA ⊆ D') (hFNB' : FNB ⊆ D') (hFF : Disjoint FA FNB)
    (htbl : TblSides D₀ (NA ∪ FNA) (NB ∪ FNB) σ'.toTbl)
    (hpool : ∀ t c' p', σ'.pool.val t = some (c', p') →
      (∃ c p, σ.pool.val t = some (c, p) ∧ tk p' ⊆ tk p) ∨
      ((t ∈ A ∪ FA → Disjoint (tk p') (NB ∪ FNB)) ∧ (t ∉ A ∪ FA → Disjoint (tk p') (NA ∪ FNA)) ∧
        (t ∈ NA ∪ FNA → t ∈ A ∪ FA)))
    (henv : q' = q ∨ Disjoint (tk (E.part q')) (NA ∪ FNA))
    (hout : ∀ t x r, σ'.out.val t = some (x, r) →
      σ.out.val t = some (x, r) ∨ (t ∉ NA ∪ FNA ∧ Disjoint (tk r) (NA ∪ FNA))) :
    Sides E D₀ (A ∪ FA) (NA ∪ FNA) (NB ∪ FNB) (D', σ', q') where
  known := hK
  d₀ := h.d₀.trans hD
  a := Finset.union_subset (h.a.trans hD) hFA'
  na := Finset.union_subset (h.na.trans hD) hFNA'
  nb := Finset.union_subset (h.nb.trans hD) hFNB'
  naD := Finset.disjoint_union_left.2 ⟨h.naD, hFNA.mono_right h.d₀⟩
  nbD := Finset.disjoint_union_left.2 ⟨h.nbD, hFNB.mono_right h.d₀⟩
  aNB := Finset.disjoint_union_left.2
    ⟨Finset.disjoint_union_right.2 ⟨h.aNB, (hFNB.mono_right h.a).symm⟩,
      Finset.disjoint_union_right.2 ⟨hFA.mono_right h.nb, hFF⟩⟩
  poolNA t ht htn := by
    obtain ⟨⟨c', p'⟩, e⟩ := FMap.mem_dom_iff.1 ht
    rcases hpool t c' p' e with ⟨c, p, e₀, -⟩ | ⟨-, -, h3⟩
    · rcases Finset.mem_union.1 htn with h1 | h1
      · exact Finset.mem_union_left _ (h.poolNA t (FMap.mem_dom_of_eq_some e₀) h1)
      · exact (Finset.disjoint_left.1 hFNA h1 (Cfg.supports_thr h.known.pool e₀).1).elim
    · exact h3 htn
  tbl := htbl
  thrA t c' p' e htA := by
    rcases hpool t c' p' e with ⟨c, p, e₀, hsub⟩ | ⟨h1, -, -⟩
    · have htA' : t ∈ A := by
        rcases Finset.mem_union.1 htA with h1 | h1
        · exact h1
        · exact (Finset.disjoint_left.1 hFA h1 (Cfg.supports_thr h.known.pool e₀).1).elim
      exact Finset.disjoint_union_right.2 ⟨(h.thrA t c p e₀ htA').mono_left hsub,
        (hFNB.mono_right (hsub.trans (Known.tk_thr h.known e₀))).symm⟩
    · exact h1 htA
  thrB t c' p' e htA := by
    rcases hpool t c' p' e with ⟨c, p, e₀, hsub⟩ | ⟨-, h2, -⟩
    · exact Finset.disjoint_union_right.2
        ⟨(h.thrB t c p e₀ fun h' => htA (Finset.mem_union_left _ h')).mono_left hsub,
          (hFNA.mono_right (hsub.trans (Known.tk_thr h.known e₀))).symm⟩
    · exact h2 htA
  env := by
    rcases henv with e | h1
    · rw [e]
      exact Finset.disjoint_union_right.2 ⟨h.env, (hFNA.mono_right (Known.tk_env h.known)).symm⟩
    · exact h1
  out t x r e := by
    rcases hout t x r e with e₀ | h1
    · obtain ⟨h1, h2⟩ := h.out t x r e₀
      refine ⟨fun h' => ?_, Finset.disjoint_union_right.2
        ⟨h2, (hFNA.mono_right (Known.tk_out h.known e₀)).symm⟩⟩
      rcases Finset.mem_union.1 h' with h3 | h3
      · exact h1 h3
      · exact Finset.disjoint_left.1 hFNA h3 (Cfg.supports_out h.known.pool e₀).1
    · exact h1

theorem Sides.keep (h : Sides E D₀ A NA NB (D, σ, q)) (hK : Known E D' σ' q') (hD : D ⊆ D')
    (htbl : σ'.toTbl = σ.toTbl)
    (hpool : ∀ t c' p', σ'.pool.val t = some (c', p') →
      ∃ c p, σ.pool.val t = some (c, p) ∧ tk p' ⊆ tk p)
    (henv : q' = q ∨ Disjoint (tk (E.part q')) NA)
    (hout : ∀ t x r, σ'.out.val t = some (x, r) →
      σ.out.val t = some (x, r) ∨ (t ∉ NA ∧ Disjoint (tk r) NA)) :
    Sides E D₀ A NA NB (D', σ', q') := by
  have := Sides.frame h (FA := ∅) (FNA := ∅) (FNB := ∅) hK hD (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.empty_subset _)
    (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    (by rw [htbl, Finset.union_empty, Finset.union_empty]; exact h.tbl)
    (fun t c' p' e => Or.inl (hpool t c' p' e))
    (by rw [Finset.union_empty]; exact henv)
    (fun t x r e => by rw [Finset.union_empty]; exact hout t x r e)
  rw [Finset.union_empty, Finset.union_empty, Finset.union_empty] at this
  exact this

theorem Sides.node (hF : TokNamed sem) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p₀ p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}
    (h : Sides E D₀ A NA NB (D, σ, q)) (ht : σ.pool.val t = some (c, p₀)) (hsub : tk p ⊆ tk p₀)
    (hact : TAct sem σ.toTbl p l T' p') (hl : Disjoint l.made D)
    (hstop : ∀ a pq, l = .stop a pq → a = t)
    (hK : Known E D' σ' q) (hD : D ⊆ D') (hmade : l.made ⊆ D')
    (htbl : σ'.toTbl = T') (hout : σ'.out = σ.out)
    (hpool : ∀ t' c' p'', σ'.pool.val t' = some (c', p'') →
      (∃ c₁, σ.pool.val t' = some (c₁, p'')) ∨ (t' = t ∧ p'' = p') ∨
        (t' ∈ l.new ∧ tk p'' ⊆ tk p₀)) :
    ∃ A' NA' NB', A ⊆ A' ∧ NA ⊆ NA' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ D) ∧
      Sides E D₀ A' NA' NB' (D', σ', q) := by
  have hnew : l.new ⊆ l.made := by cases l <;> simp [Lbl.new, Lbl.made]
  have hkept : ∀ n φ r, σ.toTbl.Keeps n φ r → Disjoint (tk r) l.made := fun n φ r hk =>
    (hl.mono_right (Known.tk_keeps h.known hk)).symm
  by_cases htA : t ∈ A
  · -- the thread is of the side `A`
    obtain ⟨hT, hp'⟩ := TAct.sides hF hact h.tbl ((h.thrA t c p₀ ht htA).mono_left hsub) h.naD
      (hl.mono_right h.nb) hkept (fun a pq e => by
        rw [hstop a pq e]
        exact Finset.disjoint_left.1 h.aNB htA)
    refine ⟨A ∪ l.new, NA ∪ l.made, NB ∪ ∅, Finset.subset_union_left, Finset.subset_union_left,
      Finset.subset_union_left, fun a ha => ?_,
      Sides.frame h hK hD (hl.mono_left hnew) hl (Finset.disjoint_empty_left _) (hnew.trans hmade)
        hmade (Finset.empty_subset _) (Finset.disjoint_empty_right _) ?_
        (fun t' c' p'' e => ?_) (Or.inl rfl) (fun t' x r e => Or.inl (hout ▸ e))⟩
    · rcases Finset.mem_union.1 ha with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Finset.disjoint_left.1 hl (hnew h1))
    · rw [htbl, Finset.union_empty]
      exact hT
    · rcases hpool t' c' p'' e with ⟨c₁, e₁⟩ | ⟨e1, e2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨c₁, p'', e₁, Finset.Subset.refl _⟩
      · rw [e1, e2, Finset.union_empty]
        exact Or.inr ⟨fun _ => hp', fun h1 => (h1 (Finset.mem_union_left _ htA)).elim,
          fun _ => Finset.mem_union_left _ htA⟩
      · rw [Finset.union_empty]
        exact Or.inr ⟨fun _ => (h.thrA t c p₀ ht htA).mono_left h2,
          fun h3 => (h3 (Finset.mem_union_right _ h1)).elim,
          fun _ => Finset.mem_union_right _ h1⟩
  · -- the thread is of the other side
    obtain ⟨hT, hp'⟩ := TAct.sides hF hact (TblSides.symm h.tbl) ((h.thrB t c p₀ ht htA).mono_left hsub) h.nbD
      (hl.mono_right h.na) hkept (fun a pq e => by
        rw [hstop a pq e]
        exact fun h1 => htA (h.poolNA t (FMap.mem_dom_of_eq_some ht) h1))
    refine ⟨A ∪ ∅, NA ∪ ∅, NB ∪ l.made, Finset.subset_union_left, Finset.subset_union_left,
      Finset.subset_union_left, fun a ha => Or.inl (by rwa [Finset.union_empty] at ha),
      Sides.frame h hK hD (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) hl
        (Finset.empty_subset _) (Finset.empty_subset _) hmade (Finset.disjoint_empty_left _) ?_
        (fun t' c' p'' e => ?_) (Or.inl rfl) (fun t' x r e => Or.inl (hout ▸ e))⟩
    · rw [htbl, Finset.union_empty]
      exact TblSides.symm hT
    · rw [Finset.union_empty, Finset.union_empty]
      rcases hpool t' c' p'' e with ⟨c₁, e₁⟩ | ⟨e1, e2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨c₁, p'', e₁, Finset.Subset.refl _⟩
      · rw [e1, e2]
        exact Or.inr ⟨fun h1 => (htA h1).elim, fun _ => hp',
          fun h1 => h.poolNA t (FMap.mem_dom_of_eq_some ht) h1⟩
      · have ht' : t' ∉ D := Finset.disjoint_left.1 hl (hnew h1)
        exact Or.inr ⟨fun h3 => (ht' (h.a h3)).elim,
          fun _ => (h.thrB t c p₀ ht htA).mono_left h2, fun h3 => (ht' (h.na h3)).elim⟩

theorem Sides.node_set (hF : TokNamed sem) {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}
    (h : Sides E D₀ A NA NB (D, σ, q)) (ht : σ.pool.val t = some (c, p))
    (hact : TAct sem σ.toTbl p l T' p') (hl : Disjoint l.made D) (hplain : l.plain)
    (hK : Known E D' ((σ.withTbl T').setThr t c' p') q) (hD : D ⊆ D') (hmade : l.made ⊆ D') :
    ∃ A' NA' NB', A ⊆ A' ∧ NA ⊆ NA' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ D) ∧
      Sides E D₀ A' NA' NB' (D', (σ.withTbl T').setThr t c' p', q) :=
  Sides.node hF h ht (Finset.Subset.refl _) hact hl (fun a pq e => by subst e; exact False.elim hplain)
    hK hD hmade rfl rfl (fun t' c'' p'' e' => by
      rcases FMap.Proofs.val_insert_eq_some e' with e₁ | ⟨e1, e2⟩
      · exact Or.inl ⟨c'', e₁⟩
      · exact Or.inr (Or.inl ⟨e1, (Prod.mk.inj e2).2⟩))

theorem Sides.step (hF : TokNamed sem) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : Sides E D₀ A NA NB s)
    (hs : (sys M sem E).step s s')
    (hret : ∀ t ∈ A, ∀ x p, s.2.1.pool.val t ≠ some (Tree.ret x, p)) :
    ∃ A' NA' NB', A ⊆ A' ∧ NA ⊆ NA' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧
      Sides E D₀ A' NA' NB' s' := by
  have hK' := h.known.step hW hs
  have hs' : EStep M sem E.part s s' := hs
  cases hs' with
  | @mk D σ σ' q t B N z₀ hFit hstep hd =>
    have hD : D ⊆ D ∪ N ∪ supp z₀.1 := Finset.subset_union_left.trans Finset.subset_union_left
    have hN : N ⊆ D ∪ N ∪ supp z₀.1 := Finset.subset_union_right.trans Finset.subset_union_left
    have hB : Disjoint B D := hd.mono_right Finset.subset_union_left
    cases hstep with
    | @base k v κ p e z B b w' h' ht hbj hj hact hj' =>
      refine ⟨A, NA, NB, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _,
        fun a ha => Or.inl ha, Sides.keep h hK' hD rfl (fun t' c' p' e' => ?_) (Or.inl rfl)
          (fun t' x r e' => Or.inl e')⟩
      rcases FMap.Proofs.val_insert_eq_some e' with e₁ | ⟨e1, e2⟩
      · exact ⟨c', p', e₁, Finset.Subset.refl _⟩
      · rw [e1, (Prod.mk.inj e2).2]
        exact ⟨_, p, ht, Finset.Subset.refl _⟩
    | @fork P Q κ p pc pp pp' z a T' ht hP hpc hsplit hap hao hact hz haz =>
      refine Sides.node hF h ht (tk_subset_right hsplit) hact hB (fun a' pq e => by cases e) hK' hD hN
        rfl rfl (fun t' c' p'' e' => ?_)
      rcases FMap.Proofs.val_insert_eq_some e' with e₁ | ⟨e1, e2⟩
      · rcases FMap.Proofs.val_insert_eq_some e₁ with e₀ | ⟨e1, e2⟩
        · exact Or.inl ⟨c', e₀⟩
        · rw [e1, (Prod.mk.inj e2).2]
          exact Or.inr (Or.inr ⟨Finset.mem_singleton_self a, tk_subset_left hsplit⟩)
      · exact Or.inr (Or.inl ⟨e1, (Prod.mk.inj e2).2⟩)
    | @stop κ p Q ht htok hth hpQ =>
      have hact : TAct sem σ.toTbl p (.stop t p) (σ.toTbl.thIns t (Q, .stopped p)) emp :=
        .stop t Q p hth hpQ (join_emp p)
      exact Sides.node hF h ht (Finset.Subset.refl _) hact (Finset.disjoint_empty_left _)
        (fun a' pq e => by cases e; rfl) hK' hD (Finset.empty_subset _) rfl rfl
        (fun t' c' p'' e' => Or.inl ⟨c', FMap.Proofs.val_erase_eq_some e'⟩)
    | @stopRest κ p r' Q ht htok hpQ hth hj =>
      exact ⟨A, NA, NB, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _,
        fun a ha => Or.inl ha, Sides.keep h hK' hD rfl
          (fun t' c' p' e' => ⟨c', p', FMap.Proofs.val_erase_eq_some e', Finset.Subset.refl _⟩)
          (Or.inl rfl) (fun t' x r e' => Or.inl e')⟩
    | @ret x p ht =>
      have htA : t ∉ A := fun h' => hret t h' x p ht
      refine ⟨A, NA, NB, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _,
        fun a ha => Or.inl ha, Sides.keep h hK' hD rfl
          (fun t' c' p' e' => ⟨c', p', FMap.Proofs.val_erase_eq_some e', Finset.Subset.refl _⟩)
          (Or.inl rfl) (fun t' x' r e' => ?_)⟩
      rcases FMap.Proofs.val_insert_eq_some e' with e₁ | ⟨e1, e2⟩
      · exact Or.inl e₁
      · rw [e1, (Prod.mk.inj e2).2]
        exact Or.inr ⟨fun h' => htA (h.poolNA t (FMap.mem_dom_of_eq_some ht) h'),
          h.thrB t _ p ht htA⟩
    | @join a κ p pq p' T' ht hact =>
      exact Sides.node_set hF h ht hact (Finset.disjoint_empty_left _) trivial hK' hD
        (Finset.empty_subset _)
    | @detach a κ p p' T' ht hact =>
      exact Sides.node_set hF h ht hact (Finset.disjoint_empty_left _) trivial hK' hD
        (Finset.empty_subset _)
    | @newlock R κ p r p' ℓ T' ht hact =>
      exact Sides.node_set hF h ht hact hB trivial hK' hD hN
    | @acquire ℓ κ p r p' T' ht hact =>
      exact Sides.node_set hF h ht hact (Finset.disjoint_empty_left _) trivial hK' hD
        (Finset.empty_subset _)
    | @release ℓ κ p r p' T' ht hact =>
      exact Sides.node_set hF h ht hact (Finset.disjoint_empty_left _) trivial hK' hD
        (Finset.empty_subset _)
    | @destroy ℓ κ p r p' T' ht hact =>
      exact Sides.node_set hF h ht hact (Finset.disjoint_empty_left _) trivial hK' hD
        (Finset.empty_subset _)

theorem Sides.move (hF : TokNamed sem) {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Sides E D₀ A NA NB s) {acc : Bool} (hm : (sys M sem E).move s acc s') :
    ∃ NB', NB ⊆ NB' ∧ Sides E D₀ A NA NB' s' := by
  have hK' := h.known.move hm
  have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') s s' := hm
  cases hm' with
  | @mk D σ σ' q q' B N l z hFit hmv hmove hfit hd =>
    have hD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
    have hB : Disjoint B D := hd.mono_right Finset.subset_union_left
    have hBN : B ⊆ D ∪ N ∪ supp z.1 := (h.known.env.known q B N l acc q' hmv).trans
      (Finset.subset_union_right.trans Finset.subset_union_left)
    have hlB : l.made ⊆ B := h.known.env.fresh q B N l acc q' hmv
    cases hmove with
    | quiet hg =>
      exact ⟨NB, Finset.Subset.refl _, Sides.keep h hK' hD rfl
        (fun t c p e => ⟨c, p, e, Finset.Subset.refl _⟩)
        (Or.inr (by rw [tk_eq_of_snd hg]; exact h.env)) (fun t x r e => Or.inl e)⟩
    | @node _ l₀ T' hact hn =>
      have hl : Disjoint l₀.made D := hB.mono_left hlB
      obtain ⟨hT, hg'⟩ := EAct.sides hF hact (TblSides.symm h.tbl) h.env h.nbD (hl.mono_right h.na)
        (fun n φ r hk => (hl.mono_right (Known.tk_keeps h.known hk)).symm)
      have := Sides.frame h (FA := ∅) (FNA := ∅) (FNB := l₀.made) hK' hD (Finset.disjoint_empty_left _)
        (Finset.disjoint_empty_left _) hl (Finset.empty_subset _) (Finset.empty_subset _)
        (hlB.trans hBN) (Finset.disjoint_empty_left _)
        (by rw [Finset.union_empty]; exact TblSides.symm hT)
        (fun t c p e => Or.inl ⟨c, p, e, Finset.Subset.refl _⟩)
        (Or.inr (by rw [Finset.union_empty]; exact hg')) (fun t x r e => Or.inl e)
      rw [Finset.union_empty, Finset.union_empty] at this
      exact ⟨NB ∪ l₀.made, Finset.subset_union_left, this⟩
    | @cont _ t x p p' ho hpp' hj =>
      obtain ⟨h1, h2⟩ := h.out t x p ho
      have htok : Disjoint (tk (σ.tokPart t)) NA := by
        cases e : σ.tok.val t with
        | none =>
          rw [Cfg.tokPart_none e, tk_emp]
          exact Finset.disjoint_empty_left _
        | some Q =>
          rw [Cfg.tokPart_of e, tk_runTok]
          exact Finset.disjoint_singleton_left.2 h1
      refine ⟨NB, Finset.Subset.refl _, Sides.keep h hK' hD rfl
        (fun t' c' p'' e => ⟨c', p'', e, Finset.Subset.refl _⟩) (Or.inr ?_)
        (fun t' x' r e => Or.inl (FMap.Proofs.val_erase_eq_some e))⟩
      rw [tk_join hj, tk_join hpp']
      exact Finset.disjoint_union_left.2 ⟨h.env, Finset.disjoint_union_left.2 ⟨h2, htok⟩⟩

theorem Sides.reach (hF : TokNamed sem) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : Sides E D₀ A NA NB s)
    (hr : (sys M sem E).Reach s s')
    (hret : ∀ s₁, (sys M sem E).Reach s s₁ → ∀ t x p,
      s₁.2.1.pool.val t = some (Tree.ret x, p) → t ∈ s.1 ∧ t ∉ A) :
    ∃ A' NA' NB', A ⊆ A' ∧ NA ⊆ NA' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧
      Sides E D₀ A' NA' NB' s' := by
  have key : s.1 ⊆ s'.1 ∧ ∃ A' NA' NB', A ⊆ A' ∧ NA ⊆ NA' ∧ NB ⊆ NB' ∧
      (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧ Sides E D₀ A' NA' NB' s' := by
    induction hr with
    | refl =>
      exact ⟨Finset.Subset.refl _, A, NA, NB, Finset.Subset.refl _, Finset.Subset.refl _,
        Finset.Subset.refl _, fun a ha => Or.inl ha, h⟩
    | @tail s₁ s₂ hr₁ ht ih =>
      obtain ⟨hsub, A₁, NA₁, NB₁, hA, hNA, hNB, hfr, h₁⟩ := ih
      rcases ht with hs | ⟨acc, hm⟩
      · obtain ⟨A₂, NA₂, NB₂, hA', hNA', hNB', hfr', h₂⟩ :=
          Sides.step hF hW h₁ hs (fun t htA x p e => by
            rcases hfr t htA with h1 | h1
            · exact (hret s₁ hr₁ t x p e).2 h1
            · exact h1 (hret s₁ hr₁ t x p e).1)
        refine ⟨hsub.trans ?_, A₂, NA₂, NB₂, hA.trans hA', hNA.trans hNA', hNB.trans hNB',
          fun a ha => ?_, h₂⟩
        · cases hs with
          | mk _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left
        · rcases hfr' a ha with h1 | h1
          · exact hfr a h1
          · exact Or.inr fun h2 => h1 (hsub h2)
      · obtain ⟨NB₂, hNB', h₂⟩ := Sides.move hF h₁ hm
        refine ⟨hsub.trans ?_, A₁, NA₁, NB₂, hA, hNA, hNB.trans hNB', hfr, h₂⟩
        cases hm with
        | mk _ _ _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left
  exact key.2

end SC.Pool.Proofs

end SSA
