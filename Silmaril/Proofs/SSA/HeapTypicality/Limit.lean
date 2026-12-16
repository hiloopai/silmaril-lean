module

public import Silmaril.SSA.HeapTypicality.Blocks.Defs

/-! A functional one-name specification cannot hide two live names. -/

public section

namespace SSA.HeapTypicality.Proofs

open Nom SepAlg Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
  {P : Assn (model N) Γ} {r : RTm (model N) Γ (.arr A) .reg}
  {Q : Assn (model N) (A :: .base .loc :: Γ)}

private theorem live_bound {X : Type} [Nominal N X] {x x' : X} {y : N} {B : Finset N}
    (h : Res.mk B x = Res.mk {y} x') : (B ∩ supp x).card ≤ 1 := by
  obtain ⟨π, _, he⟩ := Res.mk_eq_mk.mp h
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha, ha'⟩ := Finset.mem_inter.mp ha
  obtain ⟨hb, hb'⟩ := Finset.mem_inter.mp hb
  have ea := Finset.mem_singleton.mp ((he a ha').2.mp ha)
  have eb := Finset.mem_singleton.mp ((he b hb').2.mp hb)
  exact π.injective (ea.trans eb.symm)

theorem necessary (hp : Exact P) (hq : NoChoice Q) (ha : AgreeReg r (RTm.specTm P Q) P)
    {γ : (model N).env Γ} {w : Heap N} (hw : w ∈ P.sat γ)
    {B : Finset N} {a : (model N).ty A} {u : Heap N}
    (hx : (model N).M.Exits (r.den γ) w B a u) : (B ∩ supp (a, u)).card ≤ 1 := by
  have ho := outIs_specTm (Q := Q) equivariant noInvent Heap.w1 hp γ hw (join_emp w)
  have he := Machine.out_eq_iff.mp (ha γ w hw _ _ (join_emp w)).symm
  have hit := ((he.2 ho.1).1 (Res.mk B (a, u))).mpr ⟨B, a, u, hx, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := specOut_canon Heap.w1 hq ((ho.2.2 _).mp hit)
  exact live_bound h

end SSA.HeapTypicality.Proofs
