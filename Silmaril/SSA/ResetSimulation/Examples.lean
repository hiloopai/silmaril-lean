module

public import Silmaril.SSA.ResetSimulation.Spin.Thms
public import Silmaril.SSA.ResetSimulation.Boundary.Thms

/-! Public clients for Neel Krishnaswami's §4.9 and the limit of the abstract argument. -/

public section

namespace SSA.ResetSimulation.Examples

open Nom Ref BaseStructure Silmaril.SSA.FixIgnores

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type} [NomSepAlg N W]
  {I : Model N S W} {Γ : Ctx S} {A : S.Ty} {k l : S.LTy} {P Q : Assn I (A :: Γ)}
  {E : EffAlg I} {sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}

-- No signature equation for cancellation is needed under global availability.
example (a : Structural E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (hA : ∀ x : I.ty A, supp (𝔸 := N) x = ∅) (av : (Q.wk (A := .unit)).Avail)
    (det : (E.fx (Γ := A :: Γ) (E.seq E.exhale E.one)).det)
    (hs : Der sg E (.lab .part L s K))
    (ht : Scoped sg E True (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (eq : Der sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der sg E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) :=
  fix_scoped hq hA (available_cancel a.values hq hA av) a det hs ht eq

open HeapExample Spin

-- From the registered source schemas to a derived equation to nominal validity.
example : EqLab (invariant (𝔸 := ℕ)) (.fix .stoup repeatRound)
    (hv owns (.fix .stoup repeatRound)) invariant :=
  Cell.sound Spin.equation

example {φ : Fx} (d : Der (Cell.signature ℕ) (HeapTypicality.effects ℕ)
    (.lab .tot (invariant.set Fx.one) (entry owns) (invariant.set φ))) : ¬ φ.det :=
  Spin.no_det_entry (Cell.sound d)

open Boundary ExecutionComparison.Choice

-- Even a total idempotent change of state can lose divergence.
example (w : ExecutionComparison.Choice.W) :
    (∀ x, (reset x).bind reset = reset x) ∧
    M.SimHyp step modified reset (emptyPart Unit) (emptyPart State) (emptyPart State) w (supp w) ∧
    M.out (Tree.dagger step (.inl ())) w ≠ M.out ((reset (.inl ())).bind (Tree.dagger step)) w :=
  ⟨idempotent, simHyp w _ Finset.Subset.rfl, Boundary.lost_divergence w⟩

end SSA.ResetSimulation.Examples
