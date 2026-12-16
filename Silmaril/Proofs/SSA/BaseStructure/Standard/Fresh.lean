module

public import Silmaril.SSA.BaseStructure.Standard.Defs

/-!
# Fresh exits for substituted allocation blocks

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

variable {Δ : Ctx Std.sig} {A : Std.sig.Ty} {P : Assn (Std.model 𝔸) Γ}
  {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)} {c : RTm (Std.model 𝔸) Γ (.arr A) .reg}

theorem freshExit_iff (γ : (Std.model 𝔸).env Γ) (a : (Std.model 𝔸).ty A) (u : Heap 𝔸) :
    u ∈ (freshExit Q).sat (γ, a) ↔ ∃ y : 𝔸, y ∉ supp γ ∧ u ∈ Q.sat ((γ, y), a) := by
  constructor
  · rintro ⟨y, hu, hy⟩
    change Disjoint (supp (𝔸 := 𝔸) (show 𝔸 from y)) (supp γ) at hy
    change u ∈ Q.sat ((Std.model 𝔸).renEnv Ren.swap ((γ, a), y)) at hu
    rw [Model.renEnv_swap] at hu
    rw [supp_name, Finset.disjoint_singleton_left] at hy
    exact ⟨y, hy, hu⟩
  · rintro ⟨y, hy, hu⟩
    refine ⟨y, ?_, ?_⟩
    · change u ∈ Q.sat ((Std.model 𝔸).renEnv Ren.swap ((γ, a), y))
      rwa [Model.renEnv_swap]
    · change Disjoint (supp (𝔸 := 𝔸) y) (supp γ)
      rwa [supp_name, Finset.disjoint_singleton_left]

/-- A witness can be moved out of a larger context if no newly visible name
occurs in the result or heap. This adapts the swap in Ref.Replace. -/
theorem freshExit_move (σ : Subst Γ Δ) (δ : (Std.model 𝔸).env Δ)
    (a : (Std.model 𝔸).ty A) (u : Heap 𝔸)
    (hs : supp (a, u) ∩ supp δ ⊆ supp (𝔸 := 𝔸) ((Std.model 𝔸).substEnv σ δ))
    (hu : u ∈ (freshExit Q).sat ((Std.model 𝔸).substEnv σ δ, a)) :
    u ∈ (freshExit (Q.substS σ.lift.lift)).sat (δ, a) := by
  let γ := (Std.model 𝔸).substEnv σ δ
  obtain ⟨y, hy, hq⟩ := (freshExit_iff γ a u).mp hu
  suffices ∃ x : 𝔸, x ∉ supp δ ∧ u ∈ Q.sat ((γ, x), a) by
    obtain ⟨x, hx, h⟩ := this
    refine (freshExit_iff δ a u).mpr ⟨x, hx, ?_⟩
    change u ∈ Q.sat ((Std.model 𝔸).substEnv σ.lift.lift ((δ, x), a))
    rwa [Model.substEnv_lift, Model.substEnv_lift]
  by_cases hd : y ∈ supp δ
  · have ho : y ∉ supp (a, u) := fun h => hy (hs (Finset.mem_inter.mpr ⟨h, hd⟩))
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) δ ∪ supp (a, u))
    rw [Finset.mem_union, not_or] at hx
    let π := FinPerm.swap y x
    have he : π • γ = γ := smul_eq_of_fixes_supp fun b hb =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => hy (e ▸ hb))
        (fun e => hx.1 (supp_substEnv σ δ (e ▸ hb)))
    have hp : π • (a, u) = (a, u) := smul_eq_of_fixes_supp fun b hb =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => ho (e ▸ hb)) (fun e => hx.2 (e ▸ hb))
    have ha : π • a = a := congrArg Prod.fst hp
    have hw : π • u = u := congrArg Prod.snd hp
    have h := Q.smul_mem π _ _ hq
    change π • u ∈ Q.sat ((π • γ, FinPerm.swap y x y), π • a) at h
    rw [he, ha, hw, FinPerm.swap_apply_left] at h
    exact ⟨x, hx.1, h⟩
  · exact ⟨y, hd, hq⟩

/-- On any unframed run, exactness and the bound names justify the stronger fresh exit.
There is no restriction on the producer's syntax, run length or number of allocations. -/
theorem fresh_post {ε : Fx} {m : Mode} (σ : Subst Γ Δ) (hp : HeapTypicality.Exact P)
    (h : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m (.arr A (freshExit Q) .one) c P ε))
    (n : ℕ) :
    HeapTypicality.LocalPost n (c.subst σ) (P.substS σ) (freshExit (Q.substS σ.lift.lift)) := by
  have hv := Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ h => h.elim) (toMode_reg h (Mode.Below.part _))
  intro δ w hw
  let γ := (Std.model 𝔸).substEnv σ δ
  have ht := (hv γ).1
  have sw : supp (𝔸 := 𝔸) w ⊆ supp γ := by
    refine supp_subset fun π hπ => hp γ ?_ hw
    have he := P.smul_mem π γ w hw
    rwa [smul_eq_of_fixes_supp hπ] at he
  rw [RTm.den_subst]
  refine ⟨(ht w hw _ _ (join_emp w)).1, fun B a u hx hd _ => ?_⟩
  obtain ⟨q, hj, hq⟩ := ht.exits ((LTyR.arr A (freshExit Q) .one).supports_post γ) hw (join_emp w) hx
    (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hd.mono_right (supp_substEnv σ δ))
  obtain rfl := join_func hj (join_emp q)
  refine freshExit_move σ δ a _ ?_ hq
  have hi : (Std.model 𝔸).M.NoInvent := Machine.withGhost_noInvent Std.noInvent Heap.w1
  have hs := Machine.Exits.supp_subset_union hi hx (c.supports_den γ)
  rw [Finset.union_eq_left.mpr sw] at hs
  intro x hh
  obtain ⟨ho, he⟩ := Finset.mem_inter.mp hh
  exact (Finset.mem_union.mp (hs ho)).resolve_right (fun hb => Finset.disjoint_left.mp hd hb he)

private theorem block_subst {d n : ℕ} (hb : HeapTypicality.Block A d n c) (σ : Subst Γ Δ) :
    HeapTypicality.Block A d n (c.subst σ) := by
  induction hb generalizing Δ with
  | jump => exact .jump _
  | abort => exact .abort _
  | let_ _ _ ih => exact .let_ _ (ih _)
  | letpair _ _ ih => exact .letpair _ (ih _)
  | case _ _ _ ih ih' => exact .case _ (ih _) (ih' _)
  | op f _ hf _ ih => exact .op f _ hf (ih _)

/-- Retype a substituted heap block at the fresh exit required by replacement.
The original derivation can use all 123 rules and need only be partial. -/
theorem block_producer {m : Mode} {ε : Fx} {d n : ℕ} (σ : Subst Γ Δ)
    (hb : HeapTypicality.Block A d n c) (hp : HeapTypicality.Exact P)
    (h : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m (.arr A (freshExit Q) .one) c P ε)) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
      (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.detNb) :=
  HeapTypicality.block_total (block_subst hb σ)
    (HeapTypicality.Exact.named (fun _ => hp _)) (fresh_post σ hp h n)

end SSA.BaseStructure.Standard.Proofs
