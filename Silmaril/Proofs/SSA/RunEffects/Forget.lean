module

public import Silmaril.SSA.RunEffects.Return.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms

public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

namespace Proofs

open scoped Pointwise

variable {T : Tbl A W F} {t : A} {o : Option F} {s : Finset A} {x : X}

-- Keep the frame in the state, so the *same* stationary environment
-- can be used for all permutations of a fitting start.
private abbrev fixedFrame (A W F X : Type u) : Pool.Env A W F X :=
  ⟨Part A W F, id, fun _ _ _ _ _ _ => False⟩

private instance : MulAction (FinPerm A) (fixedFrame A W F X).Q :=
  inferInstanceAs (MulAction (FinPerm A) (Part A W F))

private theorem named (K : Finset A) : (fixedFrame A W F X).Named K :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩

private theorem one_perm (π : FinPerm A) :
    π • Cfg.one T t c p o = Cfg.one (π • T) (π t) (π • c) (π • p) (o.map (π • ·)) := by
  cases o <;> simp only [Cfg.one, Cfg.smul_mk, tokOne, Option.map_none, Option.map_some,
    FMap.smul_single, FMap.smul_empty, NomSepAlg.smul_emp, Prod.smul_mk]

private theorem start_perm {K : Finset A} {g : Part A W F} (π : FinPerm A)
    (st : Start (fixedFrame A W F X) K T t p o g) :
    Start (fixedFrame A W F X) (K.map π.toEmbedding) (π • T) (π t) (π • p)
      (o.map (π • ·)) (π • g) := by
  refine ⟨named _, Finset.mem_map_of_mem _ st.id, supports_map_smul π st.tbl,
    supp_subset (supports_map_smul π ((supp_supports p).mono (Finset.coe_subset.mpr st.part))),
    ?_, supports_map_smul π st.state⟩
  rintro Q eq
  cases o with
  | none => cases eq
  | some R =>
    cases eq
    exact supp_subset (supports_map_smul π ((supp_supports R).mono (Finset.coe_subset.mpr (st.tok R rfl))))

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
include hw he hs

/-- Run once at a reservation large enough that its permuted copy
still contains all names of the bound. Both results must be x. -/
theorem supports_result (a : Admits sem c p) (hc : Supports (↑D : Set A) c)
    (hp : supp p ⊆ D) (le : LeRet M sem s c (Tree.ret x) p) : Supports (↑D : Set A) x := by
  intro π hπ
  have pc := hc π hπ
  have pp : π • p = p := smul_eq_of_fixes_supp fun b hb => hπ b (hp hb)
  obtain ⟨B, g, t, T, o, st, fit⟩ := a
  let K := (s ∪ s.map π⁻¹.toEmbedding) ∪ (B ∪ supp g)
  have u : s ⊆ K := Finset.subset_union_left.trans Finset.subset_union_left
  have u' : s ⊆ K.map π.toEmbedding := by
    intro b hb
    exact Finset.mem_map.mpr ⟨π⁻¹ b, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ hb)), FinPerm.apply_inv_self π b⟩
  have init := st.mono (show B ⊆ K from Finset.subset_union_left.trans Finset.subset_union_right)
  have start : Start (fixedFrame A W F X) K T t p o g :=
    ⟨named _, init.id, init.tbl, init.part, init.tok,
      (supp_supports g).mono (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_right))⟩
  obtain ⟨K', done⟩ := exists_end le u start fit
  obtain ⟨_, run, rfl⟩ := (sys_smul he hs (named (X := X) ∅)
    (π := π) (by simp)).reach (R := fun v w => w = stSmul π v) rfl done.reach
  have fit' := fit.smul hs π
  have start' := start_perm π start
  change (sys M sem (fixedFrame A W F X)).Reach
    (K.map π.toEmbedding, π • Cfg.one T t c p o, π • g)
    (K'.map π.toEmbedding, π • Cfg.oneRet T t x p o, π • g) at run
  rw [one_perm, pc, pp] at fit' run
  rw [pp] at start'
  have v : ValidRuns M sem (fun _ => {(x,p)}) (fun _ => ∅) s c p :=
    le.validRuns hw (fun _ _ _ _ _ _ z => z) (.ret le.valid'.sup fun _ _ => rfl)
  have ok := v.runs _ _ _ _ _ _ u' start' (stopOk_empty _) fit' _ _ _ run
  have out : (π • Cfg.oneRet (S := S) T t x p o).out.val (π t) = some (π • x, π • p) :=
    FMap.smul_val_of_some π (FMap.val_single_self t (x,p))
  exact (Prod.mk.inj (ok.out _ _ _ out).2).1

theorem forget_ro (hc : Supports (↑D : Set A) c) (hp : supp p ⊆ D)
    (h : RoR M sem (D ∪ s) c p) : RoR M sem D c p := by
  rcases h with ⟨x, le⟩ | le
  · by_cases a : Admits sem c p
    · have hx := supports_result hw he hs a hc hp le
      exact .inl ⟨x, (RunOrder.forget_ret_iff hw hs he hc (Tree.supports_ret_iff.mpr hx)).mp le⟩
    · exact .inr (le_of_no_start a hc (fun π _ => Tree.smul_bot π))
  · exact .inr ((RunOrder.forget_ret_iff hw hs he hc (fun π _ => Tree.smul_bot π)).mp le)

end Proofs
end SSA.RunEffects.Reserved
