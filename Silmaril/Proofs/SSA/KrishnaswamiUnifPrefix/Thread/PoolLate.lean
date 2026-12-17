module

public import Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLate.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLate.lean
   Revision dc3d317947fdbd82d63c40be66322a379f4c297c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA
open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem EAct.proof_supp_part (hW : NomSepAlg.W1 𝔸 W) {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h : EAct sem T g l T' g') : supp g' ⊆ supp g ∪ l.names := by
  have hW' := part_W1 (Fml := Fml) hW
  intro x hx
  cases h with
  | fork a Q ht hj =>
    rw [hW' _ _ _ hj, supp_runTok, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact TAct.supp_part hW ht hx
    · rw [Finset.insert_eq] at hx
      exact Finset.mem_union_right _ hx
  | stop a Q pq hj hth ht =>
    rcases Finset.mem_union.1 (TAct.supp_part hW ht hx) with hx | hx
    · rw [hW' _ _ _ hj]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_right _ hx
  | gone a Q pq hj hth hq =>
    rw [hW' _ _ _ hj]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  | node hl ht => exact TAct.supp_part hW ht hx

theorem MvOk.proof_supp_part [Nominal 𝔸 X] (hW : NomSepAlg.W1 𝔸 W) {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : MvOk sem g l g') (hl : l ≠ .quiet) :
    supp g' ⊆ supp g ∪ l.names := by
  have hW' := part_W1 (Fml := Fml) hW
  cases l with
  | quiet => exact absurd rfl hl
  | node l =>
    obtain ⟨T, T', h⟩ := h
    exact EAct.proof_supp_part hW h
  | cont t x p o =>
    obtain ⟨p', h1, h2⟩ := h
    have ho : supp (optTok W t o : Part 𝔸 W Fml) ⊆ {t} ∪ supp o := by
      cases o with
      | none =>
        rw [optTok_none, supp_emp]
        exact Finset.empty_subset _
      | some Q =>
        rw [optTok_some, supp_runTok, supp_some, Finset.insert_eq]
    intro a ha
    rw [hW' _ _ _ h2, hW' _ _ _ h1] at ha
    simp only [MvLbl.names, Finset.mem_union] at ha ⊢
    rcases ha with ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
    · have := ho ha
      simp only [Finset.mem_union] at this
      tauto

theorem MvOk.proof_supports [Nominal 𝔸 X] (hW : NomSepAlg.W1 𝔸 W) {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : MvOk sem g l g') (hl : l ≠ .quiet) {s : Finset 𝔸}
    (hg : Supports (↑s : Set 𝔸) g) (hs : Supports (↑s : Set 𝔸) l) : Supports (↑s : Set 𝔸) g' := by
  exact supports_iff_supp.2 ((MvOk.proof_supp_part hW h hl).trans
    (Finset.union_subset (supports_iff_supp.1 hg) (MvLbl.supports_iff.1 hs)))

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem supports_inl_iff {A B : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) B]
    {s : Set 𝔸} {x : A} : Supports s (Sum.inl x : A ⊕ B) ↔ Supports s x :=
  ⟨fun h π hπ => Sum.inl_injective (α := A) (β := B) (by rw [← Sum.smul_inl]; exact h π hπ),
    fun h π hπ => by rw [Sum.smul_inl, h π hπ]⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem supports_inr_iff {A B : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) B]
    {s : Set 𝔸} {y : B} : Supports s (Sum.inr y : A ⊕ B) ↔ Supports s y :=
  ⟨fun h π hπ => Sum.inr_injective (α := A) (β := B) (by rw [← Sum.smul_inr]; exact h π hπ),
    fun h π hπ => by rw [Sum.smul_inr, h π hπ]⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem supports_pair_iff {A B : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) B]
    {s : Set 𝔸} {x : A} {y : B} : Supports s (x, y) ↔ Supports s x ∧ Supports s y :=
  ⟨fun h => ⟨fun π hπ => congrArg Prod.fst (h π hπ), fun π hπ => congrArg Prod.snd (h π hπ)⟩,
    fun h π hπ => Prod.ext (h.1 π hπ) (h.2 π hπ)⟩

theorem Env.Named.proof_late [Nominal 𝔸 X] (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Bd : E.Q → MvLbl 𝔸 W Fml X → E.Q → Prop} (hN : E.Named G)
    (hBd : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ x l y, Bd x l y → Bd (π • x) (π • l) (π • y))
    (hBd' : ∀ x l y, Bd x l y → l ≠ .quiet ∧ ∀ s : Finset 𝔸, G ⊆ s →
      Supports (↑s : Set 𝔸) x → Supports (↑(s ∪ l.given) : Set 𝔸) y) :
    (Env.late sem E Bd).Named G := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro π hπ q
    rcases q with x | ⟨x, g⟩
    · show E.part (π • x) = π • E.part x
      exact hN.part π hπ x
    · rfl
  · intro π hπ q B N l acc q' hm
    rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
    · exact hN.move π hπ x B N l acc x' hm
    · obtain ⟨y₀, hb, hm, hok⟩ := hm
      refine ⟨π • y₀, hBd π hπ x l y₀ hb, hN.move π hπ y₀ B N l acc x' hm, ?_⟩
      show MvOk sem (E.part (π • x)) (π • l) (π • g')
      rw [hN.part π hπ x]
      exact hok.smul hsem π
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, Finset.map_empty _, Finset.map_empty _, MvLbl.smul_quiet π, rfl⟩
    · exact hm.elim
  · intro q B N l acc q' hm
    rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
    · exact hN.known x B N l acc x' hm
    · obtain ⟨y₀, -, hm, -⟩ := hm
      exact hN.known y₀ B N l acc x' hm
    · obtain ⟨-, rfl, -⟩ := hm
      exact Finset.empty_subset _
    · exact hm.elim
  · intro s q B N l acc q' hG hq hm
    rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
    · obtain ⟨h1, h2⟩ := hN.made s x B N l acc x' hG (supports_inl_iff.1 hq) hm
      exact ⟨supports_inl_iff.2 h1, h2⟩
    · obtain ⟨y₀, hb, hm, hok⟩ := hm
      obtain ⟨hl, hy⟩ := hBd' x l y₀ hb
      have hy₀ := hy s hG (supports_inl_iff.1 hq)
      obtain ⟨h1, h2⟩ := hN.made (s ∪ l.given) y₀ B N l acc x' (hG.trans Finset.subset_union_left)
        hy₀ hm
      have hsub : s ∪ l.given ∪ B ∪ l.given ⊆ s ∪ B ∪ l.given := by
        intro a ha
        simp only [Finset.mem_union] at ha ⊢
        tauto
      have h1' := h1.mono (Finset.coe_subset.2 hsub)
      have h2' := h2.mono (Finset.coe_subset.2 hsub)
      have hpx : Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) (E.part x) :=
        supports_iff_supp.2 ((hN.supp_part hG (supports_inl_iff.1 hq)).trans
          (Finset.subset_union_left.trans Finset.subset_union_left))
      exact ⟨supports_inr_iff.2 (supports_pair_iff.2 ⟨h1', MvOk.proof_supports hW hok hl hpx h2'⟩), h2'⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
      have hx := (supports_pair_iff.1 (supports_inr_iff.1 hq)).1
      refine ⟨supports_inl_iff.2 (hx.mono (Finset.coe_subset.2 ?_)), fun _ _ => rfl⟩
      exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact hm.elim
  · intro q B N l acc q' hm
    rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
    · exact hN.fresh x B N l acc x' hm
    · obtain ⟨y₀, -, hm, -⟩ := hm
      exact hN.fresh y₀ B N l acc x' hm
    · obtain ⟨-, -, -, rfl, -⟩ := hm
      exact Finset.empty_subset _
    · exact hm.elim

theorem Env.Conf.proof_late [Nominal 𝔸 X] {E : SSA.Pool.Env 𝔸 W Fml X} {wt : E.Q → Finset 𝔸}
    {Bd : E.Q → MvLbl 𝔸 W Fml X → E.Q → Prop} (hC : E.Conf wt)
    (hBd : ∀ x l y, Bd x l y → Disjoint l.names (wt x) ∧ wt y ⊆ wt x) :
    (Env.late sem E Bd).Conf (Sum.elim wt fun x => wt x.1) := by
  refine ⟨?_, ?_⟩
  · intro q B N l acc q' hm
    rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
    · exact hC.lbl x B N l acc x' hm
    · obtain ⟨y₀, hb, hm, -⟩ := hm
      exact ⟨(hBd x l y₀ hb).1, (hC.lbl y₀ B N l acc x' hm).2⟩
    · obtain ⟨-, -, -, rfl, -⟩ := hm
      exact ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
    · exact hm.elim
  · intro q B N l acc q' hm
    rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
    · exact hC.grow x B N l acc x' hm
    · obtain ⟨y₀, hb, hm, -⟩ := hm
      exact (hC.grow y₀ B N l acc x' hm).trans
        (Finset.union_subset_union (hBd x l y₀ hb).2 (Finset.Subset.refl _))
    · obtain ⟨rfl, rfl, -⟩ := hm
      exact Finset.subset_union_left
    · exact hm.elim

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_reach_conf (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {wt : E.Q → Finset 𝔸} (hC : E.Conf wt)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (hK : Known E u.1 u.2.1 u.2.2) (hS : Sound M sem E u) (hU : wt u.2.2 ⊆ u.1)
    {s : Finset 𝔸} (hsD : s ⊆ u.1) (hσ : Supports (↑s : Set 𝔸) u.2.1)
    (hs : Disjoint s (wt u.2.2)) :
    wt u'.2.2 ⊆ u'.1 ∧ ∃ s' : Finset 𝔸, s' ⊆ u'.1 ∧ Supports (↑s' : Set 𝔸) u'.2.1 ∧
      Disjoint s' (wt u'.2.2) := by
  induction hr with
  | refl => exact ⟨hU, s, hsD, hσ, hs⟩
  | @tail x y hux ht ih =>
    obtain ⟨hUx, s', hsD', hσ', hs'⟩ := ih
    have hSx : Sound M sem E x := hS.reach hux
    have hKx : Known E x.1 x.2.1 x.2.2 := Known.reach hW hux hK
    rcases ht with hst | ⟨acc, hm⟩
    · cases hst with
      | @mk D σ σ' q t B N z hF hst hd =>
        have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
        refine ⟨hUx.trans (Finset.subset_union_left.trans Finset.subset_union_left), s' ∪ B,
          Finset.union_subset (hsD'.trans (Finset.subset_union_left.trans
            Finset.subset_union_left))
            (hst.made_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)),
          ?_, Finset.disjoint_union_left.2 ⟨hs', hBD.mono_right hUx⟩⟩
        refine hst.supports_made hW hI hM hσ' fun k v κ p ht => ?_
        obtain ⟨hnf, hsup⟩ := hSx.thread ht
        exact ⟨not_thrFault_step hnf, (hd.mono_right Finset.subset_union_left).mono_right
          (supp_subset (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := Sum.inl k) hsup))⟩
    · cases hm with
      | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
        have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
        have hD : D ⊆ D ∪ N ∪ supp z.1 :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have hBN : B ⊆ N := hKx.env.known q B N l acc q' hm
        obtain ⟨-, hl⟩ := hKx.env.made D q B N l acc q' (Finset.Subset.refl _) hKx.state hm
        have hsub : D ∪ B ∪ l.given ⊆ D ∪ N ∪ supp z.1 :=
          Finset.union_subset (Finset.union_subset hD
            (hBN.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
            ((hmv.given_subset hKx.pool).trans hD)
        have hgrow := hC.grow q B N l acc q' hm
        refine ⟨hgrow.trans (Finset.union_subset (hUx.trans hD)
            (hBN.trans (Finset.subset_union_right.trans Finset.subset_union_left))),
          s' ∪ l.names,
          Finset.union_subset (hsD'.trans hD) ((MvLbl.supports_iff.1 hl).trans hsub),
          hmv.supports (hσ'.mono (Finset.coe_subset.2 Finset.subset_union_left))
            Finset.subset_union_right, ?_⟩
        refine Finset.disjoint_union_left.2 ⟨?_, (hC.lbl q B N l acc q' hm).2⟩
        refine Finset.disjoint_of_subset_right hgrow (Finset.disjoint_union_right.2 ⟨hs', ?_⟩)
        exact (hBD.mono_right hsD').symm

theorem proof_reach_conf_given (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {wt : E.Q → Finset 𝔸} (hC : E.Conf wt)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (hK : Known E u.1 u.2.1 u.2.2) (hS : Sound M sem E u) (hU : wt u.2.2 ⊆ u.1)
    {s : Finset 𝔸} (hsD : s ⊆ u.1) (hσ : Supports (↑s : Set 𝔸) u.2.1)
    (hs : Disjoint s (wt u.2.2)) {l : MvLbl 𝔸 W Fml X} {σ'' : Cfg 𝔸 S W Fml X}
    {g g' : Part 𝔸 W Fml} (hmv : Move sem u'.2.1 g l σ'' g') :
    Disjoint l.given (wt u'.2.2) := by
  obtain ⟨-, s', -, hσ', hs'⟩ := proof_reach_conf hW hI hM hC hr hK hS hU hsD hσ hs
  exact hs'.mono_left (hmv.given_subset hσ')

end SC.Pool

end SSA
