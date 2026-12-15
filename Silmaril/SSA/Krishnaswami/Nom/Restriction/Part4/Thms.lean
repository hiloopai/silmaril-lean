module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Part3.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Nom.Restriction.Part4

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Restriction.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

namespace Res

/-- Two representatives whose private names avoid a finite set `F` are related by a
permutation that fixes `F`. -/
theorem exists_perm_of_mk_eq {B B' : Finset 𝔸} {x x' : X} (h : mk B x = mk B' x')
    (F : Finset 𝔸) (hB : Disjoint B F) (hB' : Disjoint B' F) :
    ∃ π : FinPerm 𝔸, π • x = x' ∧ (∀ a ∈ F, π a = a) ∧ (∀ a ∈ supp x, a ∉ B → π a = a) ∧
      ∀ a ∈ supp x, (a ∈ B ↔ π a ∈ B') :=
  proof_exists_perm_of_mk_eq h F hB hB'

/-- Private names matter only where they occur. -/
theorem mk_congr {C C' : Finset 𝔸} {x : X} (h : ∀ a ∈ supp x, (a ∈ C ↔ a ∈ C')) :
    mk C x = mk C' x :=
  mk_eq_mk.2 ⟨1, one_smul _ _, fun a ha => ⟨fun _ => rfl, h a ha⟩⟩

/-- `supp x ∖ B` supports `νB. x`. -/
theorem supports_mk (B : Finset 𝔸) (x : X) :
    Supports ((supp x \ B : Finset 𝔸) : Set 𝔸) (mk B x) :=
  proof_supports_mk B x

instance : Nominal 𝔸 (Res 𝔸 X) where
  exists_supports o := by
    induction o using Res.ind with
    | h B x => exact ⟨_, supports_mk B x⟩

/-- A name of `B` is not in the support of `νB. x`, and neither is a name outside `supp x`. -/
theorem supp_mk_subset (B : Finset 𝔸) (x : X) : supp (mk B x) ⊆ supp x \ B :=
  supp_subset (supports_mk B x)

/-- Private names that do not occur can be dropped: `νB. x = ν(B ∩ supp x). x`. -/
theorem mk_inter_supp (B : Finset 𝔸) (x : X) : mk (B ∩ supp x) x = mk B x := by
  rw [mk_eq_mk]
  exact ⟨1, one_smul _ _, fun a ha => ⟨fun _ => rfl, by simp [ha]⟩⟩

end Res

end SSA.Nom
