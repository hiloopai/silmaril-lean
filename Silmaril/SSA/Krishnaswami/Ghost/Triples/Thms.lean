module

public import Silmaril.SSA.Krishnaswami.Ghost.Triples.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ghost.Triples

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Triples.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

/-- The witness of a functional family has no name beyond those of the family and of the part. -/
theorem Fam.Functional.supp_witness {𝓟 : Fam 𝔸 A W} (hf : 𝓟.Functional) {p : W} {a : A}
    (hp : p ∈ 𝓟.sat a) : supp (𝔸 := 𝔸) a ⊆ supp 𝓟 ∪ supp p :=
  Fam.Functional.proof_supp_witness hf hp

theorem supports_inhalePost (𝓟 : Fam 𝔸 A W) {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F) :
    Supports (↑(supp (𝔸 := 𝔸) 𝓟 ∪ sF) : Set 𝔸) (inhalePost 𝓟 F) :=
  proof_supports_inhalePost 𝓟 hF

theorem inhaleSet_rep (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F) {h g w : W} (hh : h ∈ F) (hj : Join h g w)
    {o : Res 𝔸 (A × W)} (ho : o ∈ inhaleSet 𝓟 w) :
    ∃ B₁ x₁ h' w₁, o = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧
      Avoids B₁ (inhalePost 𝓟 F) ∧ Join h' g w₁ ∧ (x₁, h') ∈ inhalePost 𝓟 F :=
  proof_inhaleSet_rep hW1 hF hh hj ho

theorem exhaleSet_eq {𝓟 : Fam 𝔸 A W} (hd : 𝓟.Determinate) {w w₀ p : W} {e : A}
    (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) (hW1 : NomSepAlg.W1 𝔸 W) :
    exhaleSet 𝓟 w = {Res.mk ∅ (e, w₀)} :=
  proof_exhaleSet_eq hd hj hp hW1

theorem observeSet_eq {𝓟 : Fam 𝔸 A W} (hd : 𝓟.Functional) {w w₀ p : W} {e : A}
    (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) (hW1 : NomSepAlg.W1 𝔸 W) :
    observeSet 𝓟 w = {Res.mk ∅ (e, w)} :=
  proof_observeSet_eq hd hj hp hW1

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem orFault_singleton {β : Type*} (o : β) : orFault ({o} : Set β) = some {o} :=
  proof_orFault_singleton o

/-- The outcome of `new` has a representative whose name avoids `D`. -/
theorem newSet_rep {w : W} {o : Res 𝔸 (𝔸 × W)} (ho : o ∈ newSet w) (D : Finset 𝔸) :
    ∃ l : 𝔸, l ∉ D ∧ l ∉ supp w ∧ o = Res.mk {l} (l, w) :=
  proof_newSet_rep ho D

theorem newSet_eq {w : W} {l : 𝔸} (hl : l ∉ supp w) :
    newSet (𝔸 := 𝔸) w = {Res.mk {l} (l, w)} :=
  proof_newSet_eq hl

theorem newSet_nonempty (w : W) : (newSet (𝔸 := 𝔸) w).Nonempty :=
  proof_newSet_nonempty w

end Sets

section Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

theorem triple_inhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) {F : Set W}
    {sF : Finset 𝔸} (hF : Supports (↑sF : Set 𝔸) F) :
    (M₀.withGhost El).Triple (inhaleT S₀ s 𝓟) F (inhalePost 𝓟 F) :=
  Machine.Triple.op fun _ hh _ w hj =>
    ⟨inhaleSet (A := El s) 𝓟 w, rfl, fun _ ho => inhaleSet_rep hW1 hF hh hj ho⟩

theorem triple_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) (e : El s) {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F) :
    (M₀.withGhost El).TripleTotal (exhaleT S₀ s 𝓟) (star (𝓟.sat e) F)
      {q | q.2 ∈ F ∧ q.1 = e} :=
  proof_triple_exhale hW1 hd e hF

theorem triple_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Functional) (e : El s) {P : Set W} {sP : Finset 𝔸}
    (hP : Supports (↑sP : Set 𝔸) P) (hPe : P ⊆ star (𝓟.sat e) Set.univ) :
    (M₀.withGhost El).TripleTotal (observeT S₀ s 𝓟) P {q | q.2 ∈ P ∧ q.1 = e} :=
  proof_triple_observe hW1 hd e hP hPe

omit [Infinite 𝔸] in
theorem supports_newPost {P : Set W} {sP : Finset 𝔸} (hP : Supports (↑sP : Set 𝔸) P)
    (D : Finset 𝔸) : Supports (↑(sP ∪ D) : Set 𝔸) {q : 𝔸 × W | q.2 ∈ P ∧ q.1 ∉ D} :=
  proof_supports_newPost hP D

theorem triple_new {P : Set W} {sP : Finset 𝔸} (hP : Supports (↑sP : Set 𝔸) P) (D : Finset 𝔸) :
    (M₀.withGhost El).TripleTotal (newT 𝔸 S₀ El W) P {q | q.2 ∈ P ∧ q.1 ∉ D} :=
  proof_triple_new hP D

/-! ### Behavioural properties (4.5 (b)) -/

theorem det_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) (e : El s) (F : Set W) :
    (M₀.withGhost El).Det (exhaleT S₀ s 𝓟) (star (𝓟.sat e) F) :=
  proof_det_exhale hW1 hd e F

theorem ro_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Functional) (e : El s) {P : Set W} (hPe : P ⊆ star (𝓟.sat e) Set.univ) :
    (M₀.withGhost El).Ro (observeT S₀ s 𝓟) P :=
  proof_ro_observe hW1 hd e hPe

theorem det_new (P : Set W) : (M₀.withGhost El).Det (newT 𝔸 S₀ El W) P :=
  proof_det_new P

theorem nb_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) (e : El s) (F : Set W) {D₀ : Finset 𝔸} (hD : supp 𝓟 ⊆ D₀) :
    (M₀.withGhost El).Nb D₀ (exhaleT S₀ s 𝓟) (star (𝓟.sat e) F) :=
  proof_nb_exhale hW1 hd e F hD

theorem nb_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Functional) (e : El s) {P : Set W} (hPe : P ⊆ star (𝓟.sat e) Set.univ)
    {D₀ : Finset 𝔸} (hD : supp 𝓟 ⊆ D₀) :
    (M₀.withGhost El).Nb D₀ (observeT S₀ s 𝓟) P :=
  proof_nb_observe hW1 hd e hPe hD

theorem nb_new (hW1 : NomSepAlg.W1 𝔸 W) (P : Set W) (D₀ : Finset 𝔸) :
    (M₀.withGhost El).Nb D₀ (newT 𝔸 S₀ El W) P :=
  proof_nb_new hW1 P D₀

end Machine

end SSA
