module

public import Silmaril.Logic.ATP.Defs
public import Silmaril.Logic.Institution.Solving.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ATP

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.ATP

universe u v w m₁ m₂

variable {Sign : Type u} [Category.{v} Sign] {I : Sign ⥤ Room.{w, m₁, m₂}}
  {P : Presentation I} {neg : (I.obj P.sig).Sen → (I.obj P.sig).Sen}

theorem valid_of_refutation (p : Problem P) (complete : p.NegationComplete neg)
    (refutes : (I.obj P.sig).Unsatisfiable (p.refutation neg)) : p.Valid := by
  rcases p with ⟨assumptions, goal⟩
  cases goal with
  | satisfiability => exact refutes
  | theoremhood φ =>
    intro M hM
    by_contra hφ
    apply refutes
    refine ⟨M, fun ψ hψ => ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · exact complete M hφ
    · exact hM ψ hψ

theorem valid_iff_refutation (p : Problem P) (sound : p.NegationSound neg)
    (complete : p.NegationComplete neg) :
    p.Valid ↔ (I.obj P.sig).Unsatisfiable (p.refutation neg) := by
  rcases p with ⟨assumptions, goal⟩
  cases goal with
  | satisfiability => rfl
  | theoremhood φ =>
    exact Room.entails_iff_unsatisfiable_insert fun M => ⟨sound M, complete M⟩

end Silmaril.Proofs.Logic.ATP
