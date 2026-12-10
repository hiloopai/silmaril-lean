module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Adapter.Witness

/-! # Checked realization of an entire indexed witness family -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core Generation

variable (ls : Layouts) (base : TypeModel)

theorem types_agree : Datatype.Agrees ls.heads (ls.types base) (ls.extend base) :=
  Proofs.types_agree ls base

theorem Layouts.extend_agrees (old : List TypeCtor) (h : ∀ c ∈ old, ls.lookup c = none) :
    Datatype.Agrees old (ls.extend base) base := by
  intro c hc; funext sizes args
  unfold Layouts.extend; simp only [h c hc]

variable {D : TypeModel} (agree : Datatype.Agrees ls.heads D (ls.extend base))
  (path : Elaboration.Key) (x : String) {m : Nat} {s : Shape 0 m} {i : Fin m} {r : Registered}

include agree in
theorem layout_value (hl : ls.lookup (nullary path x) = some r)
    (hs : r.layout = ⟨m, s, i⟩) (hu : nullary path x ≠ unitHead)
    (hf : ∀ k j, uniform ((s.ctor k).locals.types j)) (δ : TyEnv 0) :
    s.value D δ i = @Val 0 D δ (named path x) :=
  Proofs.layout_value ls base agree path x hl hs hu hf δ

def Layouts.carrier (i : Fin m) : {n : Nat} → (s : Shape n m) →
    Option (∀ δ, s.value D δ i ≃ @Val n D δ (named path x))
  | 0, s =>
    match hl : ls.lookup (nullary path x) with
    | none => none
    | some r =>
      if h : r.layout = ⟨m, s, i⟩ ∧ nullary path x ≠ unitHead ∧
          ∀ k j, uniform ((s.ctor k).locals.types j) then
        some fun δ => Equiv.cast (layout_value ls base agree path x hl h.1 h.2.1 h.2.2 δ)
      else none
  | _+1, _ => none

def Layouts.carriers {E w scope rs rules} (results : Results D)
    (b : Linked E w scope rs rules) : Option (Carriers b D) :=
  let pick i := ls.carrier base agree scope.path (witnessName rs i) i (shape b.block)
  if h : ∀ i, HasW rs i → (pick i).isSome then
    some ⟨results, fun δ i hw => (pick i).get (h i hw) δ⟩
  else none

end Silmaril.Logic.Lem.Indreln.Source.Adapter
