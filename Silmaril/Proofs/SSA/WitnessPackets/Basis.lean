module

public import Silmaril.SSA.WitnessPackets.Names.Defs
public import Silmaril.SSA.WitnessPackets.Thms
import Silmaril.Proofs.SSA.WitnessPackets.Names
import Silmaril.SSA.RecordBasis.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! Combine the packet and visibility tests on the basis of the hidden entry. -/

public section

namespace SSA.WitnessPackets.Proofs

open Ref Nom SSA.Std SepAlg HeapTypicality RecordSaturation RecordBasis BaseRuleRepair

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {A Y : sig.Ty} {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Y :: Γ)}
  {φ : Fx} {t u : RTm (model N) Γ l (.lab (.arr A))}

local notation "D" => Der (specs N) (effects N)
local notation "TE" => TypedEquation (specs N) (effects N)

private theorem extend {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}
    (h : ∀ p ∈ (basis (hidden P)).sat (γ, x), Supplies P γ x p)
    (hw : w ∈ (hidden P).sat (γ, x)) (K : Finset N) (size : K.card = missing γ x)
    (fresh : Disjoint K (supp (γ, x) ∪ w.dom)) :
    ∃ y : (model N).ty Y, K ⊆ supp y ∧ w ∈ (P.star .top).sat ((γ, y), x) := by
  obtain ⟨p, f, hp, _, j⟩ := basis_covers (hidden P) _ hw
  have inc : supp (γ, x) ∪ p.dom ⊆ supp (γ, x) ∪ w.dom :=
    Finset.union_subset_union (Finset.Subset.refl _) (by rw [Heap.join_dom j]; exact Finset.subset_union_left)
  obtain ⟨y, hy, py⟩ := h p hp K size (fresh.mono_right inc)
  exact ⟨y, hy, p, f, py, trivial, j⟩

theorem at_basis {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N} {y : (model N).ty Y}
    (hw : w ∈ (basis (hidden P)).sat (γ, x)) (hy : w ∈ (P.star .top).sat ((γ, y), x)) :
    w ∈ P.sat ((γ, y), x) := by
  obtain ⟨p, f, hp, _, j⟩ := hy
  have e : f = emp := by
    by_contra ne
    exact hw.2 ⟨p, f, ⟨y, hp⟩, ⟨trivial, ne⟩, j⟩
  subst f
  exact join_cancel j (join_emp w) ▸ hp

theorem spare_iff_basis :
    SpareNames P ↔ ∀ γ x w, w ∈ (basis (hidden P)).sat (γ, x) → Supplies P γ x w := by
  refine ⟨?_, fun h γ x _ hw => extend (h γ x) hw⟩
  intro h γ x w hw K size fresh
  obtain ⟨y, hy, py⟩ := h γ x w hw.1 K size fresh
  exact ⟨y, hy, at_basis hw py⟩

theorem ex_of_basis (c : InputCover P) (d : TE L.wk t.wk u.wk (.arr A P φ)) :
    TE L t u (.arr A (hidden P) φ) := by
  refine ⟨.exLab d.left, .exLab d.right, (residual_iff d.equation).mpr ?_⟩
  let R := P.and ((residual P).map (fun δ : (model N).env (A :: Y :: Γ) => (δ.1.1, δ.2))
    (fun _ _ => rfl))
  have sp : SpareNames R := by
    rintro γ x w ⟨y, hy, _, bad⟩ K size fresh
    rcases c γ x with h | h
    · exfalso
      apply bad
      intro v hv
      obtain ⟨p, f, hp, _, j⟩ := basis_covers (hidden P) _ hv
      exact ⟨p, f, h hp, trivial, j⟩
    · obtain ⟨z, hz, p, f, hp, _, j⟩ := extend h ⟨y, hy⟩ K size fresh
      exact ⟨z, hz, p, f, ⟨hp, ⟨z, hp⟩, bad⟩, trivial, j⟩
  have narrow : SubD (.arr A P .none) (.arr A R .none) :=
    .arr (fun _ _ h => h.1) (Fx.le_refl _)
  have sub : TE L.wk t.wk u.wk (.arr A R .none) :=
    ⟨.subLab d.left narrow, .subLab d.right narrow,
      .subEq d.equation (.arr (fun _ _ h => h.1) (Fx.le_none φ))⟩
  obtain ⟨_, hc⟩ := packet_of_spare sp
  refine .subEq (ex_arrow hc sub).equation (.arr ?_ (Fx.le_refl _))
  rintro ⟨γ, x⟩ w ⟨⟨y, hy⟩, bad⟩
  exact ⟨y, hy, ⟨y, hy⟩, bad⟩

theorem base_obstruction (h : ∃ Γ Y, ExFailure N Γ Y) :
    ∃ (Γ : Ctx sig) (b : SBase) (C A : sig.Ty)
      (t u : RTm (model N) Γ (.arr C) (.lab (.arr A))) (P : Assn (model N) (A :: .base b :: Γ)),
      let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
      let B := LTyR.arr A P .none
      Upward B ∧ D (.eqLab L.wk t.wk u.wk B) ∧ ¬ D (.eqLab L t u B.ex) ∧ ¬ InputCover P := by
  obtain ⟨Γ, b, C, A, t, u, P, up, d, bad⟩ := base_failure_iff.mp h
  obtain ⟨dt, du⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  exact ⟨Γ, b, C, A, t, u, P, up, d, bad, fun ok => bad (ex_of_basis ok ⟨dt, du, d⟩).equation⟩

end SSA.WitnessPackets.Proofs
