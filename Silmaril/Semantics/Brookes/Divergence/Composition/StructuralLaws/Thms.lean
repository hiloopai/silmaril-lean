module

public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Defs
public import Mathlib.Logic.Equiv.Prod
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
import Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Administrative
import Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Scheduler
import Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Return

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x y z r

variable {Store : Type u} {A : Type v} {B : Type w} {C : Type r}
  {X : Type x} {Y : Type y} {Z : Type z}

theorem Machine.ControlIso.refl (p : Machine Store X A) : p.ControlIso p (Equiv.refl X) id where
  steps _ _ _ := Iff.rfl
  returns _ b := ⟨fun h => ⟨b, h, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h⟩

theorem Machine.parallel_swap_iso (p : Machine Store X A) (q : Machine Store Y B) :
    ControlIso (p.parallel q) (q.parallel p) (Equiv.prodComm X Y) Prod.swap :=
  Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.parallel_swap_iso p q

theorem Machine.parallel_assoc_iso (p : Machine Store X A) (q : Machine Store Y B)
    (r : Machine Store Z C) :
    ControlIso ((p.parallel q).parallel r) (p.parallel (q.parallel r))
      (Equiv.prodAssoc X Y Z) (fun ab_c => (ab_c.1.1, ab_c.1.2, ab_c.2)) :=
  Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.parallel_assoc_iso p q r

theorem Machine.parallel_unit_left_iso (p : Machine Store X A) :
    ControlIso ((Machine.returning ()).parallel p) p (Equiv.punitProd X) Prod.snd :=
  Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.parallel_unit_left_iso p

theorem Machine.parallel_unit_right_iso (p : Machine Store X A) :
    ControlIso (p.parallel (Machine.returning ())) p (Equiv.prodPUnit X) Prod.fst :=
  Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.parallel_unit_right_iso p

theorem Machine.SilentReturn.returning (a : A) :
    (Machine.returning (Store := Store) a).SilentReturn () 0 a :=
  .done rfl

/-- A deterministic return through sequencing takes both tail lengths and
one silent dispatch. -/
theorem Machine.SilentReturn.bind {V : A → Type y} {p : Machine Store X A}
    {next : (a : A) → Machine Store (V a) B} {entry : (a : A) → V a}
    {x : X} {a : A} {b : B} {n m : Nat}
    (hp : p.SilentReturn x n a) (hq : (next a).SilentReturn (entry a) m b) :
    (p.bind (Machine.indexed next) (fun a => ⟨a, entry a⟩)).SilentReturn (.inl x)
      (m + 1 + n) b :=
  Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.bind_silentReturn hp hq

/-- Extend a scheduler with deterministic silent return code implementing
the result map. The two entry controls admit weak simulations in both directions. -/
theorem Machine.compare_return_extension {V : A → Type z}
    {p : Machine Store X A} {q : Machine Store Y B} {control : X ≃ Y} {result : A → B}
    (iso : p.ControlIso q control result) {tail : (a : A) → Machine Store (V a) B}
    {entry : (a : A) → V a} {n : Nat}
    (total : ∀ a, (tail a).SilentReturn (entry a) n (result a)) (x : X) :
    let p' := p.bind (Machine.indexed tail) (fun a => ⟨a, entry a⟩)
    (∃ sim : Machine.WeakSimulation.{u, w, _, _, 0} p' q, ∃ k, sim.relates k (.inl x) (control x)) ∧
      (∃ sim : Machine.WeakSimulation.{u, w, _, _, 0} q p', ∃ k, sim.relates k (control x) (.inl x)) :=
  Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.compare_return_extension iso total x

end Silmaril.Semantics.Brookes.Divergence
