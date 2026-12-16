module

public import Silmaril.SSA.SafeTransfer.Defs

import Silmaril.Proofs.SSA.SafeTransfer.Rename

/-!
Exit names for both fixed points, followed by shrinking the initial name
set. The support calculations adapt Neel Krishnaswami's
`lean/SSA/Thread/SafeDTotNames.lean`. Tracking parts uses only (W1).
-/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ} {X : Type u} [Nominal 𝔸 X]

variable {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml}
  {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml}
  {m : WithTop ℕ} {O : Finset ℕ}

variable {R : SafeRel 𝔸 S W Fml X}

/-- Add the invariant to a relation and strengthen its exits by that invariant. -/
private def tracked (R : SafeRel 𝔸 S W Fml X) : SafeRel 𝔸 S W Fml X :=
  fun Q' Sp' D c p m O => ∃ Q Sp,
    (∀ O D y, y ∈ Q O D → supp y.2 ⊆ D → y ∈ Q' O D) ∧
    (∀ O D y, y ∈ Sp O D → supp y ⊆ D → y ∈ Sp' O D) ∧
    Supports (↑D : Set 𝔸) c ∧ supp p ⊆ D ∧ R Q Sp D c p m O

private theorem track_step (hW1 : NomSepAlg.W1 𝔸 W)
    (hs : tracked (M.SafeTF tot sem lvl R) Q' Sp' D c p m O) :
    M.SafeTF tot sem lvl (tracked R) Q' Sp' D c p m O := by
  obtain ⟨Q, Sp, hQ, hS, hc, hp, hF⟩ := hs
  have go : ∀ {E : Finset 𝔸} {t q m' O'}, Supports (↑E : Set 𝔸) t → supp q ⊆ E →
      R Q Sp E t q m' O' → tracked R Q' Sp' E t q m' O' :=
    fun ht hq hr => ⟨Q, Sp, hQ, hS, ht, hq, hr⟩
  have hW : NomSepAlg.W1 𝔸 (Part 𝔸 W Fml) := part_W1 hW1
  -- the names of the parts of a join
  have hl : ∀ {a b z : Part 𝔸 W Fml}, Join a b z → supp a ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_left
  have hr : ∀ {a b z : Part 𝔸 W Fml}, Join a b z → supp b ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_right
  have hz : ∀ {a b z : Part 𝔸 W Fml} {E : Finset 𝔸}, Join a b z → supp a ⊆ E → supp b ⊆ E →
      supp z ⊆ E := fun {a b z E} h ha hb => by
    rw [hW _ _ _ h]
    exact Finset.union_subset ha hb
  exact
    { sup := hc
      bot := hF.bot
      ret := fun x e => hQ _ _ _ (hF.ret x e) hp
      stop := fun κ e => hS _ _ _ (hF.stop κ e) hp
      base := fun k v κ e g w hj => by
        subst e
        obtain ⟨hnf, hne, hst⟩ := hF.base k v κ rfl g w hj
        refine ⟨hnf, hne, fun B b w' hstep hd => ?_⟩
        obtain ⟨h', hj', h⟩ := hst _ _ _ hstep hd
        have hsub : D ⊆ D ∪ supp w ∪ supp (b, w') :=
          Finset.subset_union_left.trans Finset.subset_union_left
        refine ⟨h', hj', go (Tree.supports_sub_of_supports hc hsub ?_) ?_ h⟩
        · change Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) (b : S.Ret k)
          refine supports_mono ?_ (supp_supports b)
          rw [supp_prod]
          exact Finset.subset_union_left.trans Finset.subset_union_right
        · rw [supp_prod, supp_prod b w', hW1 _ _ _ hj']
          rw [show p = (p.1, p.2) from rfl, supp_prod] at hp
          exact Finset.union_subset
            ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right)
            (Finset.subset_union_right.trans (hp.trans
              (Finset.subset_union_left.trans Finset.subset_union_left)))
      fork := fun κ e => by
        subst e
        obtain ⟨Qf, pc, pp, hf, hj, hn, h⟩ := hF.fork κ rfl
        refine ⟨Qf, pc, pp, hf, hj, hn, fun a ha => ?_⟩
        have hsub : D ⊆ insert a D := Finset.subset_insert a D
        obtain ⟨h1, h2⟩ := h a ha
        refine ⟨⟨_, _, fun _ _ _ hy _ => hy, fun _ _ _ hy _ => hy,
          Tree.supports_sub_of_supports hc hsub (fun _ _ => rfl),
          (hl hj).trans (hp.trans hsub), h1⟩, fun pp' hj' => go ?_ ?_ (h2 _ hj')⟩
        · exact Tree.supports_sub_of_supports hc hsub (fun σ hσ =>
            congrArg Sum.inl (hσ a (Finset.mem_insert_self a D)))
        · refine hz hj' ((hr hj).trans (hp.trans hsub)) ?_
          rw [supp_hdl]
          exact Finset.insert_subset_insert a hf
      join := fun a κ e => by
        subst e
        obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ rfl
        exact ⟨Qf, p₀, hj, hb, fun pq hpq p' hj' =>
          go (Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl))
            (hz hj' ((hl hj).trans (hp.trans Finset.subset_union_left)) Finset.subset_union_right)
            (h pq hpq p' hj')⟩
      detach := fun a κ e => by
        subst e
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ rfl
        exact ⟨Qf, p₀, hj, he, go (Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl))
          ((hl hj).trans hp) h⟩
      newlock := fun κ e => by
        subst e
        obtain ⟨Rf, pR, p₀, hf, hm, hj, hn, h⟩ := hF.newlock κ rfl
        refine ⟨Rf, pR, p₀, hf, hm, hj, hn, fun ℓ hℓ p' hj' => go ?_ ?_ (h ℓ hℓ p' hj')⟩
        · exact Tree.supports_sub_of_supports hc (Finset.subset_insert ℓ D)
            (fun σ hσ => hσ ℓ (Finset.mem_insert_self ℓ D))
        · refine hz hj' ((hr hj).trans (hp.trans (Finset.subset_insert ℓ D))) ?_
          rw [supp_cell]
          exact Finset.insert_subset_insert ℓ hf
      acquire := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ rfl
        have hcl : supp (cell W ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, hh, hj, hb, fun pR hpR p₁ p' h1 h2 =>
          go (Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl))
            ?_ (h pR hpR p₁ p' h1 h2)⟩
        refine hz h2 (hz h1 ((hl hj).trans (hp.trans Finset.subset_union_left)) ?_)
          Finset.subset_union_right
        rw [supp_cell] at hcl ⊢
        exact hcl.trans Finset.subset_union_left
      release := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, h⟩ := hF.release ℓ κ rfl
        have hcl : supp (cell W ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, fun p' hp' =>
          go (Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl)) ?_ (h p' hp')⟩
        refine hz hp' ((hr hj').trans ((hl hj).trans hp)) ?_
        rw [supp_cell] at hcl ⊢
        exact hcl
      destroy := fun ℓ κ e => by
        subst e
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ rfl
        exact ⟨Rf, p₀, hj, fun pR hpR p' hj' =>
          go (Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl))
            (hz hj' ((hl hj).trans (hp.trans Finset.subset_union_left)) Finset.subset_union_right)
            (h pR hpR p' hj')⟩ }

theorem SafeTransfer.namesT (hW1 : NomSepAlg.W1 𝔸 W)
    (hp : supp p ⊆ D) (hs : M.SafeT tot sem lvl Q Sp D c p m O) :
    M.SafeT tot sem lvl (fun O E => {y | y ∈ Q O E ∧ supp y.2 ⊆ E})
      (fun O E => {q | q ∈ Sp O E ∧ supp q ⊆ E}) D c p m O := by
  refine ⟨tracked (M.SafeT tot sem lvl), ⟨_, _, fun _ _ _ hy hp => ⟨hy, hp⟩,
    fun _ _ _ hy hp => ⟨hy, hp⟩, hs.supports, hp, hs⟩, ?_⟩
  rintro _ _ _ _ _ _ _ ⟨Q, Sp, hQ, hS, hc, hp, hs⟩
  exact track_step hW1 ⟨Q, Sp, hQ, hS, hc, hp, hs.unfold⟩

private theorem trackedTO (hW1 : NomSepAlg.W1 𝔸 W) {α : Ordinal.{u}}
    (ht : tracked (M.SafeTO tot sem lvl α) Q Sp D c p m O) :
    M.SafeTO tot sem lvl α Q Sp D c p m O := by
  induction α using WellFoundedLT.induction generalizing Q Sp D c p m O with
  | _ α ih =>
    obtain ⟨Q₀, S₀, hQ, hS, hc, hp, hs⟩ := ht
    obtain ⟨β, hβ, hF⟩ := safeTO_iff.1 hs
    exact safeTO_iff.2 ⟨β, hβ, (track_step hW1 ⟨Q₀, S₀, hQ, hS, hc, hp, hF⟩).mono
      fun _ _ _ _ _ _ _ h => ih β hβ h⟩

theorem SafeTransfer.namesTO {α : Ordinal.{u}} (hW1 : NomSepAlg.W1 𝔸 W)
    (hp : supp p ⊆ D) (hs : M.SafeTO tot sem lvl α Q Sp D c p m O) :
    M.SafeTO tot sem lvl α (fun O E => {y | y ∈ Q O E ∧ supp y.2 ⊆ E})
      (fun O E => {q | q ∈ Sp O E ∧ supp q ⊆ E}) D c p m O :=
  trackedTO hW1 ⟨_, _, fun _ _ _ hy hp => ⟨hy, hp⟩,
    fun _ _ _ hy hp => ⟨hy, hp⟩, hs.supports, hp, hs⟩


/-- A candidate for the smaller known set before tracking the part and tree. -/
private def shrunk (sem : Fml → Set (Part 𝔸 W Fml)) (R : SafeRel 𝔸 S W Fml X) :
    SafeRel 𝔸 S W Fml X :=
  fun Q Sp D c p m O => ∃ (Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml))
      (S₀ : Finset ℕ → Set (Part 𝔸 W Fml)) (E : Finset 𝔸),
    Q = (fun O _ => Q₀ O) ∧ Sp = (fun O _ => S₀ O) ∧
    (∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) ∧ (∀ O, Supports (↑D : Set 𝔸) (S₀ O)) ∧
    Acts (SupportedChoice sem) c ∧ D ⊆ E ∧ R Q Sp E c p m O

private theorem shrink_step
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    (hW1 : NomSepAlg.W1 𝔸 W) (hR : SafeTransfer.Renames R)
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : shrunk sem (M.SafeTF tot sem lvl R) Q Sp D c p m O) :
    M.SafeTF tot sem lvl (shrunk sem R) Q Sp D c p m O := by
  obtain ⟨Q₀, S₀, E, rfl, rfl, hQ, hS, ha, hDE, hF⟩ := hs
  have go : ∀ {D' E' t q m' O'}, D ⊆ D' → D' ⊆ E' → Acts (SupportedChoice sem) t →
      R (fun O _ => Q₀ O) (fun O _ => S₀ O) E' t q m' O' →
      shrunk sem R (fun O _ => Q₀ O) (fun O _ => S₀ O) D' t q m' O' :=
    fun hd he ha hr => ⟨Q₀, S₀, _, rfl, rfl, fun O => supports_mono hd (hQ O),
      fun O => supports_mono hd (hS O), ha, he, hr⟩
  have mq : ∀ (π : FinPerm 𝔸), (∀ a ∈ D, π a = a) →
      MovesPost π (fun O _ => Q₀ O) (fun O _ => Q₀ O) :=
    fun π hπ O _ _ hy => (hQ O).smul_mem hπ hy
  have ms : ∀ (π : FinPerm 𝔸), (∀ a ∈ D, π a = a) →
      MovesPost π (fun O _ => S₀ O) (fun O _ => S₀ O) :=
    fun π hπ O _ _ hy => (hS O).smul_mem hπ hy
  have split : ∀ {q r : Part 𝔸 W Fml}, Join q r p → supp q ⊆ D ∧ supp r ⊆ D := by
    intro q r h
    rw [part_W1 hW1 _ _ _ h] at hp
    exact ⟨Finset.subset_union_left.trans hp, Finset.subset_union_right.trans hp⟩
  -- Pick a single formula and split before quantifying over fresh ids.
  -- The swap used for a particular id fixes both the formula and the split.
  have swap : ∀ a ∉ D, ∃ (b : 𝔸) (π : FinPerm 𝔸), b ∉ E ∧ (∀ x ∈ D, π x = x) ∧
      π a = b ∧ π b = a ∧ π⁻¹ = π ∧ insert a D ⊆ (insert b E).map π.toEmbedding := by
    intro a ha
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset E
    have hπ : ∀ x ∈ D, FinPerm.swap a b x = x := fun x hx =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hx)) (fun e => hb (hDE (e ▸ hx)))
    refine ⟨b, FinPerm.swap a b, hb, hπ, FinPerm.swap_apply_left a b,
      FinPerm.swap_apply_right a b, FinPerm.swap_inv a b, ?_⟩
    have he : (insert b D).map (FinPerm.swap a b).toEmbedding = insert a D := by
      rw [Finset.map_insert, FinPerm.map_eq_of_fixes hπ]
      exact congrArg (fun x => insert x D) (FinPerm.swap_apply_right a b)
    rw [← he]
    exact Finset.map_subset_map.2 (Finset.insert_subset_insert b hDE)
  exact
    { sup := hc
      bot := hF.bot
      ret := hF.ret
      stop := hF.stop
      base := fun k v κ e g w hj => by
        obtain ⟨hnf, hne, _⟩ := hF.base k v κ e g w hj
        refine ⟨hnf, hne, fun B b w' hstep hd => ?_⟩
        -- Move the larger known set off B. The tree and part stay fixed and
        -- the base clause still quantifies over the original frame and step.
        obtain ⟨π, hπ, hB⟩ := exists_fresh_perm B D E hd
        have hi : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
        have hm := SafeTransfer.renamesTF hE hsem hlvl hR π⁻¹ (mq _ hi) (ms _ hi) hF
        rw [hc _ hi, smul_eq_of_fixes_supp fun a ha => hi a (hp ha)] at hm
        have hb : Disjoint B (E.map π⁻¹.toEmbedding) := by
          rw [← FinPerm.map_map_inv π B]
          exact (Finset.disjoint_map _).2 hB
        obtain ⟨h', hj', hs⟩ := (hm.base k v κ e g w hj).2.2 B b w' hstep hb
        have hde : D ⊆ E.map π⁻¹.toEmbedding := by
          rw [← FinPerm.map_eq_of_fixes hi]
          exact Finset.map_subset_map.2 hDE
        subst e
        exact ⟨h', hj', go (Finset.subset_union_left.trans Finset.subset_union_left)
          (Finset.union_subset_union (Finset.union_subset_union hde subset_rfl) subset_rfl)
          (ha.node.2 b) hs⟩
      fork := fun κ e => by
        subst e
        obtain ⟨φ, pc, pp, _, hj, hn, h⟩ := hF.fork κ rfl
        have hf : supp φ ⊆ D := by rw [ha.node.1 φ]; exact Finset.empty_subset _
        refine ⟨φ, pc, pp, hf, hj, hn, fun a haD => ?_⟩
        obtain ⟨b, π, hb, hπ, hab, hba, hinv, he⟩ := swap a haD
        have fixed : π • φ = φ := smul_eq_of_fixes_supp fun x hx => hπ x (hf hx)
        have hsub := Finset.subset_insert a D
        obtain ⟨h1, h2⟩ := h b hb
        refine ⟨?_, fun pp' hpp => ?_⟩
        · have sc : ∀ O, Supports (↑D : Set 𝔸) (stopPost tot sem φ O ∅) :=
            fun O => supports_set fun σ hσ y hy => ⟨by
              have hm := hsem σ φ y hy.1
              rwa [smul_eq_of_fixes_supp fun x hx => hσ x (hf hx)] at hm, hy.2⟩
          have ht := hR (Q := fun _ _ => ∅) (Sp := stopPost tot sem φ)
            (Q' := fun _ _ => ∅) (Sp' := stopPost tot sem φ) π
            (fun _ _ _ hy => hy.elim) (fun O _ _ hy => (sc O).smul_mem hπ hy) h1
          have hp' : π • pc = pc := smul_eq_of_fixes_supp fun x hx => hπ x ((split hj).1 hx)
          have hκ : π • κ (Sum.inr PUnit.unit) = κ (Sum.inr PUnit.unit) :=
            Tree.smul_sub_of_supports hc hπ _
          rw [hκ, hp'] at ht
          exact ⟨fun _ => ∅, fun O => stopPost tot sem φ O ∅, _, rfl, rfl,
            fun _ => supports_set fun _ _ _ hy => hy.elim, fun O => supports_mono hsub (sc O),
            ha.node.2 _, he, ht⟩
        · have hb' : Join pp (hdl W b φ) (π • pp') := by
            have hm := NomSepAlg.join_smul π hpp
            rwa [smul_eq_of_fixes_supp fun x hx => hπ x ((split hj).2 hx), smul_hdl, hab, fixed]
              at hm
          have ht := hR π (mq _ hπ) (ms _ hπ) (h2 _ hb')
          have hκ : π • κ (Sum.inl b) = κ (Sum.inl a) :=
            (Tree.smul_sub_of_supports hc hπ _).trans (congrArg κ (congrArg Sum.inl hba))
          have hp' : π • π • pp' = pp' := by simpa only [hinv] using smul_inv_smul π pp'
          rw [hκ, hp'] at ht
          exact go hsub he (ha.node.2 _) ht
      newlock := fun κ e => by
        subst e
        obtain ⟨φ, pR, p₀, _, hm, hj, hn, h⟩ := hF.newlock κ rfl
        have hf : supp φ ⊆ D := (ha.node.1 φ pR hm).trans (split hj).1
        refine ⟨φ, pR, p₀, hf, hm, hj, hn, fun a haD p' hj' => ?_⟩
        obtain ⟨b, π, hb, hπ, hab, hba, hinv, he⟩ := swap a haD
        have fixed : π • LCell.full false φ = LCell.full false φ :=
          LCell.ext rfl rfl (smul_eq_of_fixes_supp fun x hx => hπ x (hf hx))
        have hb' : Join p₀ (cell W b (LCell.full false φ)) (π • p') := by
          have hw := NomSepAlg.join_smul π hj'
          rwa [smul_eq_of_fixes_supp fun x hx => hπ x ((split hj).2 hx), smul_cell, hab, fixed]
            at hw
        have ht := hR π (mq _ hπ) (ms _ hπ) (h b hb _ hb')
        have hκ : π • κ b = κ a := (Tree.smul_sub_of_supports hc hπ _).trans (congrArg κ hba)
        have hp' : π • π • p' = p' := by simpa only [hinv] using smul_inv_smul π p'
        rw [hκ, hp'] at ht
        exact go (Finset.subset_insert a D) he (ha.node.2 _) ht
      join := fun a κ e => by
        subst e
        obtain ⟨φ, p₀, hj, hb, h⟩ := hF.join a κ rfl
        exact ⟨φ, p₀, hj, hb, fun pq hpq p' hj' =>
          go Finset.subset_union_left (Finset.union_subset_union hDE subset_rfl)
            (ha.node.2 _) (h pq hpq p' hj')⟩
      detach := fun a κ e => by
        subst e
        obtain ⟨φ, p₀, hj, he, h⟩ := hF.detach a κ rfl
        exact ⟨φ, p₀, hj, he, go subset_rfl hDE (ha.node.2 _) h⟩
      acquire := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ rfl
        exact ⟨cl, p₀, hh, hj, hb, fun pR hpR p₁ p' h1 h2 =>
          go Finset.subset_union_left (Finset.union_subset_union hDE subset_rfl)
            (ha.node.2 _) (h pR hpR p₁ p' h1 h2)⟩
      release := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, h⟩ := hF.release ℓ κ rfl
        exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn,
          fun p' hp' => go subset_rfl hDE (ha.node.2 _) (h p' hp')⟩
      destroy := fun ℓ κ e => by
        subst e
        obtain ⟨φ, p₀, hj, h⟩ := hF.destroy ℓ κ rfl
        exact ⟨φ, p₀, hj, fun pR hpR p' hj' =>
          go Finset.subset_union_left (Finset.union_subset_union hDE subset_rfl)
            (ha.node.2 _) (h pR hpR p' hj')⟩ }

theorem SafeTransfer.forgetT
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    (hW1 : NomSepAlg.W1 𝔸 W) (ha : Acts (SupportedChoice sem) c)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {E : Finset 𝔸} (hDE : D ⊆ E)
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeT tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) E c p m O) :
    M.SafeT tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O := by
  refine ⟨tracked (shrunk sem (M.SafeT tot sem lvl)),
    ⟨_, _, fun _ _ _ hy hp => ⟨hy, hp⟩, fun _ _ _ hy hp => ⟨hy, hp⟩, hc, hp,
      Q₀, S₀, E, rfl, rfl, hQ, hS, ha, hDE, hs⟩, ?_⟩
  rintro _ _ _ _ _ _ _ ⟨Q, Sp, hQ', hS', hc, hp, Q₀, S₀, E, eQ, eS, hQ, hS, ha, hDE, hs⟩
  refine track_step hW1 ⟨Q, Sp, hQ', hS', hc, hp, ?_⟩
  exact shrink_step hE hsem hlvl hW1 (fun π => SafeTransfer.smulT hE hsem π (hlvl π)) hc hp
    ⟨Q₀, S₀, E, eQ, eS, hQ, hS, ha, hDE, hs.unfold⟩

private theorem shrunkTO {α : Ordinal.{u}}
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    (hW1 : NomSepAlg.W1 𝔸 W)
    (ht : tracked (shrunk sem (M.SafeTO tot sem lvl α)) Q Sp D c p m O) :
    M.SafeTO tot sem lvl α Q Sp D c p m O := by
  induction α using WellFoundedLT.induction generalizing Q Sp D c p m O with
  | _ α ih =>
    obtain ⟨Q', Sp', hQ', hS', hc, hp, Q₀, S₀, E, eQ, eS, hQ, hS, ha, hDE, hs⟩ := ht
    obtain ⟨β, hβ, hF⟩ := safeTO_iff.1 hs
    have h := shrink_step hE hsem hlvl hW1 (fun π => SafeTransfer.smulTO hE hsem π (hlvl π)) hc hp
      ⟨Q₀, S₀, E, eQ, eS, hQ, hS, ha, hDE, hF⟩
    exact safeTO_iff.2 ⟨β, hβ, (track_step hW1 ⟨Q', Sp', hQ', hS', hc, hp, h⟩).mono
      fun _ _ _ _ _ _ _ h => ih β hβ h⟩

theorem SafeTransfer.forgetTO {α : Ordinal.{u}}
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    (hW1 : NomSepAlg.W1 𝔸 W) (ha : Acts (SupportedChoice sem) c)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {E : Finset 𝔸} (hDE : D ⊆ E)
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeTO tot sem lvl α (fun O _ => Q₀ O) (fun O _ => S₀ O) E c p m O) :
    M.SafeTO tot sem lvl α (namesPostT Q₀) (namesStopT S₀) D c p m O :=
  shrunkTO hE hsem hlvl hW1
    ⟨_, _, fun _ _ _ hy hp => ⟨hy, hp⟩, fun _ _ _ hy hp => ⟨hy, hp⟩, hc, hp,
      Q₀, S₀, E, rfl, rfl, hQ, hS, ha, hDE, hs⟩

end SSA.Machine
