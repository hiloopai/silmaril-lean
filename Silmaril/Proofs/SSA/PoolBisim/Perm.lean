module

public import Silmaril.Proofs.SSA.PoolBisim.Core
import Silmaril.Proofs.SSA.PoolBisim.Refine

/-!
# Changing reserved names by finite permutations

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7, P8 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {K G D B : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t : 𝔸} {q : E.Q} {n m : Nat}
  {c d : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem Laws.mono (law : Laws M sem E F K) (h : K ⊆ G) : Laws M sem E F G :=
  { law with
    env := law.env.mono h
    halt := fun π hπ => law.halt π (fun a ha => hπ a (h ha)) }

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Turn.mono (ht : Turn M sem E F K σ q n t B τ m) (h : K ⊆ G) :
    Turn M sem E F G σ q n t B τ m := by
  cases ht with
  | base he hb hs => exact .base he hb hs
  | head hv he hl hr hd hs =>
    exact .head hv he hl hr (fun J hJ => hd J (h.trans hJ)) hs

omit [Infinite 𝔸] in
private theorem atEnd_smul (π : FinPerm 𝔸) (h : σ.AtEnd t) : (π • σ).AtEnd (π t) := by
  obtain ⟨c, p, e, hv, he⟩ := h
  refine ⟨π • c, π • p, π • e, FMap.smul_val_of_some π hv, ?_⟩
  rw [← Tree.smul_cut, he, Tree.smul_ret]

omit [Infinite 𝔸] in
private theorem atBot_smul (π : FinPerm 𝔸) (h : σ.AtBot) : (π • σ).AtBot := by
  obtain ⟨t, p, hv⟩ := h
  refine ⟨π t, π • p, ?_⟩
  rw [← Tree.smul_bot π]
  exact FMap.smul_val_of_some π hv

private theorem baseOK_smul (hE : M.Equivariant) (π : FinPerm 𝔸) (h : BaseOK M σ t) :
    BaseOK M (π • σ) (π t) := by
  intro k v κ p ht hn
  have hv := Cfg.pool_smul_node π⁻¹ ht
  rw [inv_smul_smul, FinPerm.inv_apply_self] at hv
  have h0 := h _ _ _ _ hv
  apply h0
  have hs := hE π⁻¹ ⟨k, v⟩ p.1
  rw [hn] at hs
  exact hs

private theorem replaces_smul (law : Laws M sem E F K) (π : FinPerm 𝔸) (h : Replaces M sem p c d) :
    Replaces M sem (π • p) (π • c) (π • d) := by
  rcases h with ⟨G, hG⟩ | ⟨hall, hb⟩
  · exact Or.inl ⟨_, ref_smul law.equiv law.formula π (fun _ _ _ => trivial) (fun _ _ _ => trivial) hG⟩
  · refine Or.inr ⟨?_, hb.smul law.equiv π⟩
    rcases hall with hl | ⟨G, hc, hd⟩
    · exact Or.inl hl
    · exact Or.inr ⟨G.map π.toEmbedding,
        hc.smul law.equiv law.formula π (fun _ _ _ => trivial) (fun _ _ _ => trivial),
        hd.smul law.equiv law.formula π (fun _ _ _ => trivial) (fun _ _ _ => trivial)⟩

private theorem edit_smul (law : Laws M sem E F K) (π : FinPerm 𝔸) (h : Edit M sem p B c d) :
    Edit M sem (π • p) (B.map π.toEmbedding) (π • c) (π • d) := by
  obtain ⟨k, v, κ, κ', G, rfl, rfl, hd, hr⟩ := h
  refine ⟨k, π • v, fun r => π • κ (π⁻¹ • r), fun r => π • κ' (π⁻¹ • r), G.map π.toEmbedding,
    Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr k) v κ,
    Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr k) v κ',
    (Finset.disjoint_map _).2 hd, ?_⟩
  intro hl r mode G' p' hg
  have hL : LocksPrecise sem p := by
    intro ℓ cl hc
    have h := (hl (π ℓ) (π • cl) (FMap.smul_val_of_some π hc)).smul law.formula π⁻¹
    rwa [LCell.smul_fml, inv_smul_smul] at h
  have hg' := hg.smul law.formula π⁻¹
  rw [FinPerm.map_map_inv, inv_smul_smul, inv_smul_smul] at hg'
  have := replaces_smul law π (hr hL _ _ _ _ hg')
  rwa [smul_inv_smul] at this

private theorem bound_smul (π : FinPerm 𝔸) (h : Bound G B c d p) :
    Bound (G.map π.toEmbedding) (B.map π.toEmbedding) (π • c) (π • d) (π • p) := by
  intro D hD hc hp
  have hDG : G ⊆ D.map π⁻¹.toEmbedding := by
    rw [← FinPerm.map_map_inv π G]
    exact Finset.map_subset_map.2 hD
  have hc' := supports_map_smul π⁻¹ hc
  rw [inv_smul_smul] at hc'
  have hp' : supp p ⊆ D.map π⁻¹.toEmbedding := by
    rw [← FinPerm.map_map_inv π (supp p), map_supp]
    exact Finset.map_subset_map.2 hp
  have := supports_map_smul π (h _ hDG hc' hp')
  rwa [Finset.map_union, FinPerm.map_inv_map] at this

/-- Only the names of the external environment must remain fixed. Other reserved
names travel with the edited node. -/
private theorem turn_map (law : Laws M sem E F K) (π : FinPerm 𝔸) (hπ : ∀ a ∈ K, π a = a)
    (ht : Turn M sem E F G σ q n t B τ m) :
    Turn M sem E F (G.map π.toEmbedding) (π • σ) (π • q) n (π t) (B.map π.toEmbedding) (π • τ) m := by
  cases ht with
  | base he hb hs =>
    have hs' := hs.smul law.equiv law.formula π
    rw [← law.env.part π hπ] at hs'
    refine .base ?_ (baseOK_smul law.equiv π hb) hs'
    intro hend
    have := atEnd_smul π⁻¹ hend
    rw [inv_smul_smul, FinPerm.inv_apply_self] at this
    exact he this
  | head hv he hl hr hd hs =>
    have hs' := hs.smul law.equiv law.formula π
    rw [← law.env.part π hπ, Cfg.smul_setThr] at hs'
    rw [Finset.map_union]
    refine .head (FMap.smul_val_of_some π hv) (atEnd_smul π he)
      (hl.imp_left (law.halt π hπ _)) ?_ (bound_smul π hd) hs'
    exact hr.lift (fun c => π • c) (fun _ _ => edit_smul law π)

theorem Turn.smul (ht : Turn M sem E F K σ q n t B τ m) (law : Laws M sem E F K)
    (π : FinPerm 𝔸) (hπ : ∀ a ∈ K, π a = a) :
    Turn M sem E F K (π • σ) (π • q) n (π t) (B.map π.toEmbedding) (π • τ) m := by
  have := turn_map law π hπ ht
  rwa [FinPerm.map_eq_of_fixes hπ] at this

private theorem fresh_map (law : Laws M sem E F K) (π : FinPerm 𝔸) (hπ : ∀ a ∈ K, π a = a)
    (hG : K ⊆ G) (hf : Fresh E G σ q B) :
    Fresh E (G.map π.toEmbedding) (π • σ) (π • q) (B.map π.toEmbedding) := by
  obtain ⟨D, hD, hk, hd⟩ := hf
  have hK : K ⊆ D.map π.toEmbedding := by
    rw [← FinPerm.map_eq_of_fixes hπ]
    exact Finset.map_subset_map.2 (hG.trans hD)
  exact ⟨_, Finset.map_subset_map.2 hD,
    ⟨law.env.mono hK, supports_map_smul π hk.pool, supports_map_smul π hk.state⟩,
    (Finset.disjoint_map _).2 hd⟩

theorem game_map (law : Laws M sem E F K) (π : FinPerm 𝔸) (hπ : ∀ a ∈ K, π a = a)
    (hG : K ⊆ G) :
    Sys.Sim (game M sem E F G) (game M sem E F (G.map π.toEmbedding))
      (fun x y => y = (π • x.1, π • x.2.1, x.2.2)) where
  step x y x' hy hs := by
    obtain ⟨t, A, hF, hf, ht, hq⟩ := hs
    have hF' := hF.smul law.formula π
    rw [← law.env.part π hπ] at hF'
    subst y
    exact ⟨_, ⟨π t, _, hF', fresh_map law π hπ hG hf, turn_map law π hπ ht,
      congrArg (π • ·) hq⟩, rfl⟩
  move x y a x' hy hm := by
    obtain ⟨B, N, l, hF, hf, hm, hmv, hF', ha⟩ := hm
    have h1 := hF.smul law.formula π
    have h2 := hF'.smul law.formula π
    have h3 := hmv.smul law.formula π
    rw [← law.env.part π hπ] at h1 h2
    rw [← law.env.part π hπ, ← law.env.part π hπ] at h3
    subst y
    exact ⟨a, (π • x'.1, π • x'.2.1, x'.2.2), ⟨_, _, _, h1, fresh_map law π hπ hG hf,
      law.env.move π hπ _ _ _ _ _ _ hm, h3, h2, ha⟩, id, rfl⟩
  bot _ _ hy hb := hy.symm ▸ atBot_smul π hb

theorem Possible.smul {x : Pos S E} (h : Possible M sem E F K x)
    (law : Laws M sem E F K) (π : FinPerm 𝔸) (hπ : ∀ a ∈ K, π a = a) :
    Possible M sem E F K (π • x.1, π • x.2.1, x.2.2) := by
  obtain ⟨G, hG, hw⟩ := h
  have sim := game_map law π hπ hG
  refine ⟨G.map π.toEmbedding, ?_, ?_⟩
  · rw [← FinPerm.map_eq_of_fixes hπ]
    exact Finset.map_subset_map.2 hG
  · rcases hw with hi | ⟨y, hr, hF, hd⟩
    · exact Or.inl (sim.inf rfl hi)
    · obtain ⟨_, hr', rfl⟩ := sim.reach rfl hr
      exact Or.inr ⟨_, hr', law.halt π hπ _ hF, sim.div rfl hd⟩

/-- Extend a renaming without changing the current pool or environment state. -/
private theorem fresh_more (h : Fresh E K σ q B) (π : FinPerm 𝔸) (hπ : ∀ a ∈ K, π a = a)
    (D : Finset 𝔸) :
    ∃ π' : FinPerm 𝔸, (∀ a ∈ K, π' a = a) ∧ π' • σ = π • σ ∧ π' • q = π • q ∧
      Disjoint (B.map π'.toEmbedding) D := by
  obtain ⟨G, hG, hK, hd⟩ := h
  have hd' : Disjoint B (G ∪ supp (emp : W)) := by
    rwa [NomSepAlg.supp_emp, Finset.union_empty]
  obtain ⟨π', hπ', hs, hq, -, hd''⟩ :=
    exists_more (z := (emp : Part 𝔸 W Fml)) (s := D) hG hK hπ hd'
  exact ⟨π', hπ', hs, hq, hd''.mono_right
    (Finset.subset_union_right.trans Finset.subset_union_left)⟩

/-- Change the renaming at each step so that even forgotten names remain
reserved. The system with a growing history takes one step for each source step. -/
theorem rigid_sim (law : Laws M sem E F K) (hD : K ⊆ D) :
    Sys.Sim (game M sem E F K) (rigid M sem E F D)
      (fun x y => ∃ π : FinPerm 𝔸, (∀ a ∈ K, π a = a) ∧
        y.2 = (π • x.1, π • x.2.1, x.2.2)) where
  step x y x' hr hs := by
    obtain ⟨t, A, hF, hf, ht, hq⟩ := hs
    obtain ⟨π, hπ, he⟩ := hr
    obtain ⟨ρ, hρ, hσ, hq₀, hd⟩ := fresh_more hf π hπ y.1
    rw [← hσ, ← hq₀] at he
    have hF' := hF.smul law.formula ρ
    rw [← law.env.part ρ hρ] at hF'
    refine ⟨(y.1 ∪ A.map ρ.toEmbedding, ρ • x'.1, ρ • x'.2.1, x'.2.2), ?_, ρ, hρ, rfl⟩
    refine ⟨ρ t, A.map ρ.toEmbedding, ?_⟩
    rw [he]
    exact ⟨hF', hd, (ht.smul law ρ hρ).mono hD, congrArg (ρ • ·) hq, rfl⟩
  move x y a x' hr hm := by
    obtain ⟨B, N, l, hF, hf, hm, hmv, hF', ha⟩ := hm
    obtain ⟨π, hπ, he⟩ := hr
    obtain ⟨ρ, hρ, hσ, hq₀, hd⟩ := fresh_more hf π hπ y.1
    rw [← hσ, ← hq₀] at he
    have h1 := hF.smul law.formula ρ
    have h2 := hF'.smul law.formula ρ
    have h3 := hmv.smul law.formula ρ
    rw [← law.env.part ρ hρ] at h1 h2
    rw [← law.env.part ρ hρ, ← law.env.part ρ hρ] at h3
    refine ⟨a, (y.1 ∪ B.map ρ.toEmbedding, ρ • x'.1, ρ • x'.2.1, x'.2.2), ?_, id, ρ, hρ, rfl⟩
    refine ⟨B.map ρ.toEmbedding, N.map ρ.toEmbedding, ρ • l, ?_⟩
    rw [he]
    exact ⟨h1, hd, law.env.move ρ hρ _ _ _ _ _ _ hm, h3, h2, ha, rfl⟩
  bot x y hr hb := by
    obtain ⟨π, -, he⟩ := hr
    show y.2.1.AtBot
    rw [he]
    exact atBot_smul π hb

theorem Wins.rigid {x : Pos S E} (law : Laws M sem E F K) (h : Wins M sem E F K x)
    (hD : K ⊆ D) : RWins M sem E F D (D, x) := by
  have sim := rigid_sim law hD
  have hr : ∃ π : FinPerm 𝔸, (∀ a ∈ K, π a = a) ∧ x = (π • x.1, π • x.2.1, x.2.2) :=
    ⟨1, fun _ _ => rfl, by rw [one_smul, one_smul]⟩
  rcases h with hi | ⟨y, hreach, hF, hd⟩
  · exact Or.inl (sim.inf (v := (D, x)) hr hi)
  · obtain ⟨z, hz, hrel⟩ := sim.reach (v := (D, x)) hr hreach
    refine Or.inr ⟨z, hz, ?_, sim.div hrel hd⟩
    obtain ⟨π, hπ, he⟩ := hrel
    rw [he]
    exact law.halt π hπ _ hF

end SSA.PoolBisim.Proofs
