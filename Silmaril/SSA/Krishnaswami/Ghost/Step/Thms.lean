module

public import Silmaril.SSA.Krishnaswami.Ghost.Step.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ghost.Step

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Step.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

theorem inhaleSet_smul (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)}
    (h : o ∈ inhaleSet 𝓟 w) : π • o ∈ inhaleSet (π • 𝓟) (π • w) :=
  proof_inhaleSet_smul π h

theorem exhaleSet_smul (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)}
    (h : o ∈ exhaleSet 𝓟 w) : π • o ∈ exhaleSet (π • 𝓟) (π • w) :=
  proof_exhaleSet_smul π h

theorem observeSet_smul (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)}
    (h : o ∈ observeSet 𝓟 w) : π • o ∈ observeSet (π • 𝓟) (π • w) :=
  proof_observeSet_smul π h

theorem newSet_smul (π : FinPerm 𝔸) {w : W} {o : Res 𝔸 (𝔸 × W)} (h : o ∈ newSet w) :
    π • o ∈ newSet (π • w) :=
  proof_newSet_smul π h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A family of sets that the permutations carry into itself is equivariant. -/
theorem image_smul_eq {α β : Type*} [MulAction (FinPerm 𝔸) α] [MulAction (FinPerm 𝔸) β]
    (F : α → Set β) (h : ∀ (π : FinPerm 𝔸) x o, o ∈ F x → π • o ∈ F (π • x)) (π : FinPerm 𝔸)
    (x : α) : (π • ·) '' F x = F (π • x) :=
  proof_image_smul_eq F h π x

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem orFault_image {β γ : Type*} (f : β → γ) (O : Set β) :
    orFault (f '' O) = (orFault O).map fun O => f '' O :=
  proof_orFault_image f O

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem orFault_eq_some {β : Type*} {O O' : Set β} (h : orFault O = some O') : O = O' :=
  proof_orFault_eq_some h

/-! ### The names of the outcomes -/

theorem inhaleSet_supp {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)} (h : o ∈ inhaleSet 𝓟 w) :
    supp (𝔸 := 𝔸) o ⊆ supp 𝓟 ∪ supp w :=
  proof_inhaleSet_supp h

theorem exhaleSet_supp (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)}
    (h : o ∈ exhaleSet 𝓟 w) : supp (𝔸 := 𝔸) o ⊆ supp 𝓟 ∪ supp w :=
  proof_exhaleSet_supp hW1 h

theorem observeSet_supp {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)} (h : o ∈ observeSet 𝓟 w) :
    supp (𝔸 := 𝔸) o ⊆ supp 𝓟 ∪ supp w :=
  proof_observeSet_supp h

theorem newSet_supp {w : W} {o : Res 𝔸 (𝔸 × W)} (h : o ∈ newSet w) :
    supp (𝔸 := 𝔸) o ⊆ supp w :=
  proof_newSet_supp h

/-! ### The steps are equivariant -/

theorem inhaleSet_equivariant (π : FinPerm 𝔸) (𝓟 : Fam 𝔸 A W) (w : W) :
    (π • ·) '' inhaleSet 𝓟 w = inhaleSet (π • 𝓟) (π • w) :=
  image_smul_eq (𝔸 := 𝔸) (fun x : Fam 𝔸 A W × W => inhaleSet x.1 x.2)
    (fun π _ _ h => inhaleSet_smul π h) π (𝓟, w)

theorem exhaleSet_equivariant (π : FinPerm 𝔸) (𝓟 : Fam 𝔸 A W) (w : W) :
    (π • ·) '' exhaleSet 𝓟 w = exhaleSet (π • 𝓟) (π • w) :=
  image_smul_eq (𝔸 := 𝔸) (fun x : Fam 𝔸 A W × W => exhaleSet x.1 x.2)
    (fun π _ _ h => exhaleSet_smul π h) π (𝓟, w)

theorem observeSet_equivariant (π : FinPerm 𝔸) (𝓟 : Fam 𝔸 A W) (w : W) :
    (π • ·) '' observeSet 𝓟 w = observeSet (π • 𝓟) (π • w) :=
  image_smul_eq (𝔸 := 𝔸) (fun x : Fam 𝔸 A W × W => observeSet x.1 x.2)
    (fun π _ _ h => observeSet_smul π h) π (𝓟, w)

theorem newSet_equivariant (π : FinPerm 𝔸) (w : W) :
    (π • ·) '' newSet (𝔸 := 𝔸) w = newSet (π • w) :=
  image_smul_eq (𝔸 := 𝔸) (fun x : W => newSet (𝔸 := 𝔸) x) (fun π _ _ h => newSet_smul π h) π w

end Sets

/-- The names of an action instance are those of its argument. -/
theorem ActSig.supp_act {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    [∀ k, Nominal 𝔸 (S.Arg k)] (a : S.Act) : supp (𝔸 := 𝔸) a = supp a.arg :=
  ActSig.proof_supp_act a

end SSA
