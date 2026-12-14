module

public import Silmaril.Calculi.Forth.TypedInstitution.Premonoidal.Thms
public import Silmaril.Calculi.Forth.TypedInstitution.Machine.Thms

/-! A prefix implementation of the reference machine gives a coherent
premonoidal interpretation without a separate coherence hypothesis. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Categorical

open Typed Premonoidal.Concrete

variable {T : Type} {X : Signature T} {i o : Shape T}

/-- The graph of the identity-monad interpretation, expressed in raw stack coordinates. -/
def graph (d : Target T Id) (i o : Shape T) (f : Stack d.sig.spec i → Id (Stack d.sig.spec o)) :
    Set (List d.sig.alphabet.Atom × Outcome d.sig.alphabet.Atom) :=
  {io | ∃ h : Fits d.sig.spec i io.1, io.2 = .ok (f ⟨io.1, h⟩).val}

/-- On total pure interpretations, refinement of full graphs already forces equality. -/
theorem graph_le {d : Model X (Target.sig (m := Id))} {a b : Arrow .finite X i o}
    (h : d.Sat (Target.categorical graph) ⟨i, o, .le a b⟩) : Target.eval d a = Target.eval d b := by
  apply CategoryTheory.Kleisli.hom_ext; apply CategoryTheory.ConcreteCategory.coe_ext; funext x
  obtain ⟨_, eq⟩ := h (a := (x.val, .ok ((Target.eval d a).of x).val)) ⟨x.property, rfl⟩
  exact Subtype.ext (Except.ok.inj eq)

theorem graph_frame {d : Model X (Target.sig (m := Id))} {a b : Arrow .finite X i o}
    (h : d.Sat (Target.categorical graph) ⟨i, o, .eq a b⟩) (s : Shape T) :
    d.Sat (Target.categorical graph) ⟨_, _, .eq (a.frame s) (b.frame s)⟩ := by
  have eq : Target.eval d a = Target.eval d b := graph_le (le_of_eq h)
  change graph d.target _ _ (fun x => (Target.eval d (a.frame s)).of x) =
    graph d.target _ _ (fun x => (Target.eval d (b.frame s)).of x)
  rw [Target.eval_frame, Target.eval_frame, eq]

variable (d : Model X Dialect.sig) (h : Prefix d.target.spec Id)
  (hm : Models d.target.impl.machine (handler h))

/-- Keep the same public realization. Primitive agreement at every profile
yields coherence by determinism and adequacy of the reference machine. -/
noncomputable def ofDialect : Model X (Target.sig (T := T) (m := Id)) :=
  ⟨⟨d.target.sig, d.target.impl.machine.test, h,
    Dialect.coherent { d.target with handler := handler h, implements := hm }⟩, d.names⟩

theorem graph_adequate (a : Arrow .finite X i o) :
    (ofDialect d h hm).behavior (Target.categorical graph) a =
      d.behavior (Dialect.operational T).finite a := by
  rw [Target.behavior_eq]
  exact (Dialect.adequate (⟨{ d.target with handler := handler h, implements := hm }, d.names⟩ :
    Model X Dialect.sig) a).symm

theorem machine_iff (s : Sentence .finite X) :
    (ofDialect d h hm).Sat (Target.categorical graph) s ↔ d.Sat (Dialect.operational T) s.include := by
  rw [Model.include_sat]
  rcases s with ⟨_, _, a | a⟩ <;>
    simp only [Model.Sat, Silmaril.Logic.Institution.Observational.Sentence.Holds, graph_adequate] <;> rfl

end Silmaril.Calculi.Forth.TypedInstitution.Categorical
