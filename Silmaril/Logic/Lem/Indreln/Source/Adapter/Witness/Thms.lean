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

theorem Layouts.over_agrees (old : List TypeCtor) (h : ∀ c ∈ old, ls.lookup c = none) :
    Datatype.Agrees old (ls.over base) base := by
  intro c hc; funext sizes args
  unfold Layouts.over; simp only [h c hc]

theorem Layouts.over_realizes (old : List TypeCtor) (h : Datatype.Agrees old (ls.over base) base) :
    ls.Realizes old (ls.over base) :=
  Proofs.over_realizes ls base old h

variable {D : TypeModel} (agree : Datatype.Agrees ls.heads D (ls.extend base))
  (path : Elaboration.Key) (x : String) {m : Nat} {s : Shape 0 m} {i : Fin m} {r : Registered}

include agree in
theorem layout_value (hl : ls.lookup (nullary path x) = some r)
    (hs : r.layout = ⟨m, s, i⟩) (hu : nullary path x ≠ unitHead)
    (hf : ∀ k j, uniform ((s.ctor k).locals.types j)) (δ : TyEnv 0) :
    s.value D δ i = @Val 0 D δ (named path x) :=
  Proofs.layout_value ls base agree path x hl hs hu hf δ

theorem Layouts.uniform_realizes (agree : Datatype.Agrees ls.heads D (ls.extend base)) :
    ls.Realizes [] D :=
  fun p y _ _ _ _ => layout_value ls base agree p y

variable {old : List TypeCtor}

local instance (cs : List TypeCtor) (a : Ty 0) : Decidable (Datatype.Supported cs a) :=
  Datatype.Template.decUses cs (Datatype.Template.closed a)

def Layouts.carrierOver (ok : ls.Realizes old D) (i : Fin m) : {n : Nat} → (s : Shape n m) →
    Option (∀ δ, s.value D δ i ≃ @Val n D δ (named path x))
  | 0, s =>
    match hl : ls.lookup (nullary path x) with
    | none => none
    | some r =>
      if h : r.layout = ⟨m, s, i⟩ ∧ nullary path x ≠ unitHead ∧
          ∀ k j, Datatype.Supported old ((s.ctor k).locals.types j) then
        some fun δ => Equiv.cast (ok path x hl h.1 h.2.1 h.2.2 δ)
      else none
  | _+1, _ => none

def Layouts.carrier (i : Fin m) {n : Nat} (s : Shape n m) :
    Option (∀ δ, s.value D δ i ≃ @Val n D δ (named path x)) :=
  ls.carrierOver path x (ls.uniform_realizes base agree) i s

def Layouts.carriersOver (ok : ls.Realizes old D) {E w scope rs rules} (results : Results D)
    (b : Linked E w scope rs rules) : Option (Carriers b D) :=
  let pick i := ls.carrierOver scope.path (witnessName rs i) ok i (shape b.block)
  if h : ∀ i, HasW rs i → (pick i).isSome then
    some ⟨results, fun δ i hw => (pick i).get (h i hw) δ⟩
  else none

def Layouts.carriers {E w scope rs rules} (results : Results D)
    (b : Linked E w scope rs rules) : Option (Carriers b D) :=
  ls.carriersOver (ls.uniform_realizes base agree) results b

end Silmaril.Logic.Lem.Indreln.Source.Adapter
