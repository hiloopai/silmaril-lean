module

public import Silmaril.Logic.Hoare.Implementation.Defs
import Silmaril.Proofs.Logic.Hoare.Implementation.Simulation

/-! # Fault, nonprogress and return coverage for heterogeneous code -/

public section

namespace Silmaril.Logic.Hoare.Implementation

open Typed Fragment Silmaril.Logic.Hoare.Function
open Function.Representation (exits)

variable {A B X Y U V : Type*} {R : Representation A B X Y} {S : Representation X Y U V}
  {s : A → Behavior B} {t : X → Behavior Y} {r : U → Behavior V}

/-- Preserve every universal test of the three boundary observations. -/
theorem Simulation.map_all (h : Simulation R s t) (f n : Prop) (p : A → Prop) (q : A → B → Prop)
    (v : ∀ a, p a → (s a).all f n (q a)) :
    ∀ x, R.lowerPre p x → (t x).all f n (R.lowerPost p q x) :=
  Proofs.map_all h f n p q v

/-- Conversely, singleton inputs and the set of source observations
detect every violation of coverage. Encoding inputs is a separate requirement. -/
theorem simulation_iff :
    Simulation R s t ↔ (∀ a, R.encodable a) ∧
      ∀ (f n : Prop) (p : A → Prop) (q : A → B → Prop),
        (∀ a, p a → (s a).all f n (q a)) →
        ∀ x, R.lowerPre p x → (t x).all f n (R.lowerPost p q x) :=
  Proofs.simulation_iff

/-- Compose through an arbitrary intermediate representation. -/
theorem Simulation.comp (h : Simulation R s t) (k : Simulation S t r) : Simulation (chain R S) s r :=
  Proofs.comp h k

/-- On reachable returns, even ambiguous intermediate decodings
yield the same postcondition whether translated in stages or together. -/
theorem Simulation.chain_post (h : Simulation R s t) (k : Simulation S t r)
    (p : A → Prop) (q : A → B → Prop) {u : U} {v : V} (hv : exits r u v) :
    (chain R S).lowerPost p q u v ↔ S.lowerPost (R.lowerPre p) (R.lowerPost p q) u v :=
  Proofs.chain_post h k p q hv

theorem chain_assoc {Z W : Type*} (R : Representation A B X Y) (S : Representation X Y U V)
    (T : Representation U V Z W) : chain (chain R S) T = chain R (chain S T) :=
  Proofs.chain_assoc R S T

theorem chain_pre (p : A → Prop) :
    (chain R S).lowerPre p = S.lowerPre (R.lowerPre p) :=
  funext fun _ => propext
    ⟨fun ⟨a, ⟨x, e, e'⟩, ha⟩ => ⟨x, e', a, e, ha⟩,
      fun ⟨x, e', a, e, ha⟩ => ⟨a, ⟨x, e, e'⟩, ha⟩⟩

theorem PreservesFrame.comp {f : A → B → Prop} {g : X → Y → Prop} {k : U → V → Prop}
    (h : PreservesFrame R f g) (j : PreservesFrame S g k) : PreservesFrame (chain R S) f k :=
  fun _ ⟨_, _, e, e', dy, db⟩ hf => j e' dy (h e db hf)

/-- On admitted entries the lowered post carries the concrete frame. -/
theorem PreservesFrame.lowerPost {f : A → B → Prop} {g : X → Y → Prop}
    (h : PreservesFrame R f g) {p : A → Prop} {q : A → B → Prop} {x : X} {y : Y}
    (hx : R.lowerPre p x) (hy : R.lowerPost p (fun a b => q a b ∧ f a b) x y) :
    R.lowerPost p q x y ∧ g x y := by
  obtain ⟨a, e, ha⟩ := hx
  obtain ⟨⟨b, db⟩, test⟩ := hy a e ha
  exact ⟨R.lowerPost_conseq le_rfl (fun _ _ z => z.1) x y hy, h e db (test b db).2⟩

end Silmaril.Logic.Hoare.Implementation
