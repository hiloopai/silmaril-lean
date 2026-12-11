module

public import Silmaril.Logic.Lem.Datatype.Operators.Thms
public import Silmaril.Logic.Lem.Core.Datatype

/-! # The earlier parameter-and-children declaration as a singleton group -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype.Simple
open Core
open Core.Datatype (Decl)

variable (D : Decl)

abbrev header : Header := ⟨D.modulePath, [D.name], D.params, 0, []⟩
abbrev root : (header D).Index := ⟨0, Nat.zero_lt_one⟩

/-- Prefix the recursive slots with the parameter slots of the simple declaration. -/
def fields (m : Nat) : {k : Nat} → (Fin k → Fin D.params) → Fin (m+k) → Field (header D)
  | 0, _ => fun _ => .member (root D)
  | _+1, ps => Fin.cases (.atom ⟨.param (ps 0), trivial⟩) (fields m (fun j => ps j.succ))

def layout (i : D.Index) : Layout (header D) :=
  ⟨_, fields D (D.ctor i).children (D.ctor i).fields.get⟩

abbrev group : Group (header D) :=
  ⟨fun _ => .variant (D.ctors.map (·.name)) (fun c => layout D (c.cast (List.length_map _)))⟩

def tag (i : D.Index) : (group D).Tag (root D) := i.cast (List.length_map _).symm

def slots {m : Nat} (zero : m = 0) :
    {k : Nat} → (ps : Fin k → Fin D.params) → (j : Fin (m+k)) → (group D).Seed (fields D m ps j)
  | 0, _, j => (j.cast zero).elim0
  | _+1, ps, j => Fin.cases (.atom _ ()) (slots zero (fun i => ps i.succ)) j

def checked (i : D.Base) : (group D).Checked where
  distinct j k _ := (Fin.eq_zero j).trans (Fin.eq_zero k).symm
  fresh _ := by simp [header]
  seed j := .node j (tag D i) (slots D i.property _)

variable {I : TypeModel} (δ : TyEnv D.params)
abbrev Value := Val δ (D.self Ty.param)
abbrev Values {k : Nat} (ps : Fin k → Fin D.params) := (j : Fin k) → (δ (ps j)).carrier

def join {m : Nat} (xs : Fin m → @Value D I δ) :
    {k : Nat} → (ps : Fin k → Fin D.params) → Values D δ ps →
    Curried.Args δ (fun j => (fields D m ps j).type Fin.elim0)
  | 0, _, _ => xs
  | _+1, ps, p => Fin.cases (p 0) (join xs (fun j => ps j.succ) (fun j => p j.succ))

/-- The original fold interprets each constructor by the actual group constructor. -/
def encode (h : (group D).Realizes I) : D.Tree δ → @Value D I δ :=
  D.fold fun i p xs => h.make Fin.elim0 δ (root D) (tag D i) (join D δ xs _ p)

end Silmaril.Logic.Lem.Datatype.Simple
