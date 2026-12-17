module

public import Silmaril.SSA.Refinement.UniformSwap.Footprint.Defs

/-!
# The finite set of critical source names

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

namespace Proofs

variable {u : CTm T Γ ξ l (.lab m)} {γ : I.env Γ} {x : I.lab m} {p : Part A W T.Fml} {a : A}

theorem mem_critical :
    a ∈ critical u γ x p ↔ a ∈ supp x ∧ a ∉ supp γ ∪ supp p ∧
      Pool.UniformSwap.Isolates I.Mt T.sem (u.den γ) (supp γ) x p a := by
  simp only [critical, Finset.mem_filter, Finset.mem_sdiff, and_assoc]

theorem retains_iff : Retains M u h ↔ ¬ IsolatedInput M u h := by
  constructor
  · rintro keep ⟨γ, x, q, y, a, hx, hy, h₁, h₂, iso⟩
    simp only [Finset.mem_union, not_or] at h₂
    exact h₂.1.2 (keep γ x q y hx hy (mem_critical.mpr ⟨h₁, by simp [h₂.1.1, h₂.2], iso⟩))
  · intro no γ x q y hx hy a ha
    obtain ⟨ha, hn, iso⟩ := mem_critical.mp ha
    simp only [Finset.mem_union, not_or] at hn
    by_contra notIn
    exact no ⟨γ, x, q, y, a, hx, hy, ha, by simp [hn.1, hn.2, notIn], iso⟩

include he hw in
theorem critical_subset (C : Finset A) (hC : Supports (↑C : Set A) (u.den γ x)) :
    critical u γ x p ⊆ C := by
  intro a ha
  by_contra hn
  obtain ⟨_, hv, z, E, act, q, k, D, σ, hd, known, _, ht, yes, no⟩ := mem_critical.mp ha
  let _ := act
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (C ∪ D)
  let π := FinPerm.swap a b
  have fixed : ∀ i ∈ supp γ ∪ C, π i = i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hg | hc
    · exact FinPerm.swap_apply_of_ne_of_ne (fun e => hv (Finset.mem_union_left _ (e ▸ hg)))
        (fun e => hb (Finset.mem_union_right _ (hd (by simp [← e, hg]))))
    · exact FinPerm.swap_apply_of_ne_of_ne (fun e => hn (e ▸ hc))
        (fun e => hb (Finset.mem_union_left _ (e ▸ hc)))
  have same : u.den γ (FinPerm.swap a b • x) = u.den γ x :=
    ((u.funSupports_den γ) π (fun i hi => fixed i (Finset.mem_union_left _ hi)) x).symm.trans
      (hC π (fun i hi => fixed i (Finset.mem_union_right _ hi)))
  apply no b (fun h => hb (Finset.mem_union_right _ h))
  rw [same, Cfg.setThr_self ht]
  exact Pool.UniformSwap.Signal.pad hw (Model.mt_equivariant he) T.sem_smul known yes b

theorem retains_of_keeps (keeps : h.KeepsNames M) : Retains M u h := by
  intro γ x q y hx hy a ha
  obtain ⟨hx', hn, _⟩ := mem_critical.mp ha
  have hv := keeps γ x y q hx hy hx'
  simp only [Finset.mem_union] at hv hn
  tauto

end Proofs

end SSA.Designated.Ref.UniformSwap
