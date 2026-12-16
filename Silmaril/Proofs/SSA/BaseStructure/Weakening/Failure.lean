module

public import Silmaril.SSA.BaseStructure.Weakening.Defs
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Terms
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Semantics
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Rules
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Code

/-!
# The limit of weakening for base equations

New proof for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md` §1.3.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Weakening.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

private abbrev V : Std.sig.Ty := .base .val
private abbrev N : Std.sig.Ty := .base .loc

private theorem unbound (a : 𝔸) {B : Finset 𝔸}
    (h : Avoids B ((LTyR.arr V (result 𝔸) Fx.one).post (PUnit.unit, a))) :
    a ∉ B := by
  have he : ((LTyR.arr V (result 𝔸) Fx.one).post (PUnit.unit, a)) =
      ({(Val.name a, emp)} : Set (Val 𝔸 × Heap 𝔸)) := by
    ext ⟨v, w⟩
    change w ∈ (result 𝔸).sat ((PUnit.unit, a), v) ↔ (v, w) = (Val.name a, emp)
    rw [result_iff, Prod.mk.injEq]
  rw [he] at h
  obtain ⟨s, hs, hd⟩ := h
  have sub : supp (𝔸 := 𝔸) (Val.name a, (emp : Heap 𝔸)) ⊆ s := by
    apply supp_subset
    intro π hπ
    apply Set.singleton_injective
    rw [← Set.smul_set_singleton]
    exact hs π hπ
  rw [supp_prod, Val.supp_name] at sub
  exact fun hb => Finset.disjoint_left.mp hd hb (sub (Finset.mem_union_left _ (Finset.mem_singleton_self a)))

/-- No weakening of a closed region agrees with the redirected implementation. -/
theorem separates (r : RTm (Std.model 𝔸) [] (.arr (.base .val)) .reg) :
    ¬ AgreeReg (aimed 𝔸) (r.wk (A := .base Std.SBase.loc)) .emp := by
  intro ha
  obtain ⟨a⟩ := Infinite.nonempty 𝔸
  let γ : (Std.model 𝔸).env [N] := (PUnit.unit, a)
  have hi : (Std.model 𝔸).M.NoInvent := Machine.withGhost_noInvent Std.noInvent Heap.w1
  obtain ⟨_, ht⟩ := exact_left 𝔸
  have hj := join_emp (emp : Heap 𝔸)
  obtain ⟨hnf, exits⟩ := (ht γ).1.1 emp rfl emp emp hj
  obtain ⟨hnd, hnb⟩ := (ht γ).1.2 emp rfl emp emp hj
  obtain ⟨B, v, w, hex⟩ := Machine.exists_exit hi ((aimed 𝔸).supports_den γ) hnf hnb hnd
  obtain ⟨C, x, p, u, he, _, hav, _, hx⟩ := exits B v w hex
  have hx' := ((result_iff a x p).mp hx).1
  have hm : a ∈ supp (Res.mk B (v, w)) := by
    rw [he, Res.supp_mk, supp_prod, hx', Val.supp_name]
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_singleton_self _), unbound a hav⟩
  have agree := ha γ emp rfl emp emp hj
  rw [show r.wk.den γ = r.den PUnit.unit from RTm.den_wk (A := N) r PUnit.unit a] at agree
  have ho := ((Machine.out_eq_iff.mp agree).2 hnf).1 (Res.mk B (v, w))
  obtain ⟨D, y, q, hy, he'⟩ := ho.mp ⟨B, v, w, hex, rfl⟩
  have hs := Machine.Exits.supp_subset hi hy (r.supports_den PUnit.unit)
  rw [empty_support, NomSepAlg.supp_emp, Finset.union_empty, ← he'] at hs
  exact Finset.notMem_empty a (hs hm)

/-- Weakening this equation by a single location fails even with all 123 rules. -/
theorem open_equation_underivable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ¬ Der (specs 𝔸) (HeapTypicality.effects 𝔸) (wk (.base Std.SBase.loc) (equation 𝔸)) := by
  intro d
  have h := sound (redirect_der d .z)
  exact separates (RTm.specTm .emp (result 𝔸)) h.2.2

/-- The weakened equation is true in the standard machine. -/
theorem open_equation_valid (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    (wk (.base Std.SBase.loc) (equation 𝔸)).Valid := by
  exact valid_wk (heapSubst 𝔸) (sound (closed_equation 𝔸)) N

/-- Every proof of this closed equation uses replacement. -/
theorem replace_needed (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ¬ On (specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace (equation 𝔸) := by
  intro h
  exact open_equation_underivable 𝔸 (toDer (weaken (heapSubst 𝔸) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) (fun hn => hn rfl) h N))

end SSA.BaseStructure.Weakening.Proofs
