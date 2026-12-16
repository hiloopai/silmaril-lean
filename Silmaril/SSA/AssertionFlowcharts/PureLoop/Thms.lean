module

public import Silmaril.SSA.AssertionFlowcharts.PureLoop.Defs
import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Complete
import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Subdivide

/-!
# C3 completeness for flowcharts expressed by a pure transition

See the [source and proof guide](../README.md). The theorem uses the
pinned control rules, including guarded uniqueness and simulation.
-/

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop

open _root_.SSA Ref AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B C : S.Ty} {v : Transition Γ A B} {u : Transition Γ C B}
    {x : Tm S .pure Γ A} {z : Tm S .pure Γ C} {P : Assn I Γ} {F : Assn I (B :: Γ)}
    {φ : Fx} {sg : Specs I} {e : EffAlg I} {γ : I.env Γ} {y : I.ty B}

/-- There are no effectful instructions in either branch or the label body. -/
theorem unitActions_run : unitActions (run v x) := ⟨trivial, trivial, trivial, trivial⟩

theorem den_ret (h : Ends I v γ y (I.val x γ)) :
    (realize I (run v x)).den γ = Tree.ret y :=
  Proofs.den_ret h

theorem den_bot (h : ¬ ∃ y, Ends I v γ y (I.val x γ)) :
    (realize I (run v x)).den γ = ⊥ :=
  Proofs.den_bot h

/-- Exactly the path conditions imposed by safety and agreement
in every frame. No soundness or effect assumptions are needed. -/
theorem valid_iff :
    EqReg (.arr B F φ) (realize I (run v x)) (realize I (run u z)) P ↔
      (∀ γ y w, w ∈ P.sat γ → Ends I v γ y (I.val x γ) → w ∈ F.sat (γ, y)) ∧
      (∀ γ, (P.sat γ).Nonempty → ∀ y, Ends I v γ y (I.val x γ) ↔ Ends I u γ y (I.val z γ)) :=
  Proofs.valid_iff

/-- All diverging inputs can be mapped to a single silent back edge. -/
theorem divergent (hj : PureJoin I e)
    (hp : ∀ γ w, w ∈ P.sat γ → ¬ ∃ y, Ends I v γ y (I.val x γ)) :
    Control sg e (.arr B F .one) (realize I (run v x)) (realize I (forever Γ B)) P :=
  Proofs.divergent hj v F x P hp

/-- Relative completeness across different state types and iteration
counts. No derivation, loop invariant or variant is assumed. -/
theorem complete (hj : PureJoin I e) {L : LTyR I Γ (.arr B)}
    (h : EqReg L (realize I (run v x)) (realize I (run u z)) P) :
    Control sg e L (realize I (run v x)) (realize I (run u z)) P :=
  Proofs.complete hj h

/-- Adding the port's soundness hypotheses gives both directions. -/
theorem control_iff (hj : PureJoin I e) {L : LTyR I Γ (.arr B)}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 N W) (hW2 : NomSepAlg.W2 N W)
    (hsp : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (hax : ∀ {Δ : Ctx S} {l : S.LTy} (K : LTyR I Δ l) (r s : RTm I Δ l .reg) (Q : Assn I Δ),
      sg.ax K r s Q → EqReg K r s Q) :
    Control sg e L (realize I (run v x)) (realize I (run u z)) P ↔
      EqReg L (realize I (run v x)) (realize I (run u z)) P :=
  ⟨fun ⟨d, _⟩ => Der.sound hE hI hW1 hW2 hsp hax d, complete hj⟩

/-- The C3 conclusion for any common assertion language and class.
The derivation at the chosen model has region axioms switched off. -/
theorem schematic {K : Type*} {M : K → Interpretation S} (lang : Language M)
    (i : K) (sg : Specs (M i).model) (e : EffAlg (M i).model) (hj : PureJoin (M i).model e)
    (L : lang.Post Γ (.arr B)) (P : lang.Pre Γ)
    (h : ∀ j, lang.Valid j L (run v x) (run u z) P) :
    Control { sg with ax := fun _ _ _ _ => False } e (lang.post i L)
      (realize (M i).model (run v x)) (realize (M i).model (run u z)) (lang.pre i P) :=
  complete hj (h i)

/-- Inserting a silent transition at every round preserves exactly
the finite exit paths, including their values. -/
theorem subdivide_iff {a : I.ty A} : Ends I (subdivide v) γ y (.inl a) ↔ Ends I v γ y a :=
  Proofs.subdivide_iff

/-- Justify a transformation changing both the recursive label type
and the number of iterations. Only the original exit contract is needed. -/
theorem subdivide_control (hj : PureJoin I e)
    (post : ∀ γ y w, w ∈ P.sat γ → Ends I v γ y (I.val x γ) → w ∈ F.sat (γ, y)) :
    Control sg e (.arr B F φ) (realize I (run v x)) (realize I (run (subdivide v) (.inl x))) P :=
  Proofs.derive hj post (fun _ _ _ => by rw [Model.val.eq_7]; exact subdivide_iff.symm)

end Silmaril.SSA.AssertionFlowcharts.PureLoop
