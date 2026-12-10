module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Adapter.Witness

/-! # Checked realization of an entire indexed witness family -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core Generation

variable (ls : Layouts) (base : TypeModel) (path : Elaboration.Key) (x : String)
  {m : Nat} {s : Shape 0 m} {i : Fin m} {r : Registered}

theorem layout_value (hl : ls.lookup (nullary path x) = some r)
    (hs : r.layout = ⟨m, s, i⟩) (hu : nullary path x ≠ unitHead)
    (hf : ∀ k j, uniform ((s.ctor k).locals.types j)) (δ : TyEnv 0) :
    s.value (ls.types base) δ i = @Val 0 (ls.types base) δ (named path x) :=
  Proofs.layout_value ls base path x hl hs hu hf δ

def Layouts.carrier (ls : Layouts) (base : TypeModel) (path : Elaboration.Key) (x : String)
    {m : Nat} (i : Fin m) : {n : Nat} → (s : Shape n m) →
    Option (∀ δ, s.value (ls.types base) δ i ≃ @Val n (ls.types base) δ (named path x))
  | 0, s =>
    match hl : ls.lookup (nullary path x) with
    | none => none
    | some r =>
      if h : r.layout = ⟨m, s, i⟩ ∧ nullary path x ≠ unitHead ∧
          ∀ k j, uniform ((s.ctor k).locals.types j) then
        some fun δ => Equiv.cast (layout_value ls base path x hl h.1 h.2.1 h.2.2 δ)
      else none
  | _+1, _ => none

def Layouts.carriers {E w scope rs rules} (ls : Layouts) (base : TypeModel)
    (b : Linked E w scope rs rules) : Option (Carriers b (ls.types base)) :=
  let pick (i : Fin rs.length) := ls.carrier base scope.path (((rs.get i).witness.map Surface.Located.val).getD "") i (shape b.block)
  if h : ∀ i, HasW rs i → (pick i).isSome then
    some ⟨ls.results base, fun δ i hw => (pick i).get (h i hw) δ⟩
  else none

end Silmaril.Logic.Lem.Indreln.Source.Adapter
