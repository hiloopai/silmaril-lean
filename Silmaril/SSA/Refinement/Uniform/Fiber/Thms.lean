module

public import Silmaril.SSA.Refinement.Uniform.Fiber.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolUnifEq.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Thread.PoolUnifEq.Thms
import Silmaril.Proofs.SSA.Refinement.Uniform.Fiber

/-!
# Uniformity for maps with finite fibers on the invariant

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W F X Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 F] [Nominal 𝔸 X] [Nominal 𝔸 Z]

variable {D : Finset 𝔸} {J : Set (X × Part 𝔸 W F)} {τ : X → Z}

omit [NomSepAlg 𝔸 W] [Nominal 𝔸 F] [Nominal 𝔸 Z] in
theorem FiniteFibers.bounded (h : FiniteFibers J τ) : BoundedNames J τ :=
  Proofs.finite_bounded h

/-- Under the standing nominal hypotheses, a finite bound on the
union of names over each fiber is equivalent to Krishnaswami's guard. -/
theorem bounded_iff (hJ : Supports (↑D : Set 𝔸) J) (hτ : FunSupports (↑D : Set 𝔸) τ) :
    BoundedNames J τ ↔ KeepsNames D J τ :=
  Proofs.bounded_iff hJ hτ

theorem FiniteFibers.keepsNames (h : FiniteFibers J τ)
    (hJ : Supports (↑D : Set 𝔸) J) (hτ : FunSupports (↑D : Set 𝔸) τ) :
    KeepsNames D J τ :=
  (bounded_iff hJ hτ).mp h.bounded

section Designated

open _root_.SSA.Ref

variable {A S' : Type} [DecidableEq A] [Infinite A] [NomSepAlg A S']
  {L : Sig} {B : L.BaseDes} {N : L.ThrDes} {I : Designated.Ref.Model A B S'}
  {T : Designated.Ref.ThrModel I.toInterpretation N} {E : Designated.SC.EqSem T}

/-- A form of the designated outer law that can be used with `CEqLab.fixUnifOn`. -/
theorem designated_bounded (h : E.UnifN) : E.UnifOn (fun _ J τ => BoundedNames J τ) :=
  fun q j j' c c' m map bound =>
    h q j j' c c' m map ((bounded_iff j m).mp bound)

theorem designated_finite (h : E.UnifN) : E.UnifOn (fun _ J τ => FiniteFibers J τ) :=
  Designated.SC.EqSem.UnifOn.mono (fun _ _ _ hf => FiniteFibers.bounded hf) (designated_bounded h)

end Designated

section Interpreted

open _root_.SSA.Ref

variable {A S' : Type} [DecidableEq A] [Infinite A] [NomSepAlg A S']
  {L : Sig} {I : Interpreted.Ref.Model A L S'}
  {T : Interpreted.Ref.ThrModel I.toInterpretation} {E : Interpreted.SC.EqSem T}

/-- A form of the interpreted outer law that can be used with `CEqLab.fixUnifOn`. -/
theorem interpreted_bounded (h : E.UnifN) : E.UnifOn (fun _ J τ => BoundedNames J τ) :=
  fun q j j' c c' m map bound =>
    h q j j' c c' m map ((bounded_iff j m).mp bound)

theorem interpreted_finite (h : E.UnifN) : E.UnifOn (fun _ J τ => FiniteFibers J τ) :=
  Interpreted.SC.EqSem.UnifOn.mono (fun _ _ _ hf => FiniteFibers.bounded hf) (interpreted_bounded h)

end Interpreted

end SSA.Refinement.Uniform
