module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Thms

@[expose] public section

/-! # Primitive recursion over HOL4 datatype groups

A branch receives the original fields alongside the recursive results
inside products and lists. Derive both by folding into pairs.
-/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Recursion

open Lem
open Lem.Datatype (Field Group Header Sizes)

section Fold

variable {H : Header} {G : Group H} {I : Core.TypeModel} {R : H.Index → Type}
  (ν : Sizes H.lengths) (δ : Core.TyEnv H.params)

abbrev Member (i : H.Index) := @Core.Val _ I δ (H.self ν i)
abbrev Step (G : Group H) (R : H.Index → Type) :=
  (i : H.Index) → (c : G.Tag i) → Core.Curried.Args δ (G.args ν i c) →
    ((j : G.Slot i c) → (G.field i c j).Result (H.values I ν δ) R) → R i

abbrev WithInput (R : H.Index → Type) (i : H.Index) := Member (I := I) ν δ i × R i

def original : (s : Field H) → s.Result (H.values I ν δ) (WithInput (I := I) ν δ R) → Core.Val δ (s.type ν)
  | .atom _, x => x
  | .member _, p => p.1
  | .prod a b, p => (original a p.1, original b p.2)
  | .list a, xs => List.map (original a) xs

def results : (s : Field H) → s.Result (H.values I ν δ) (WithInput (I := I) ν δ R) → s.Result (H.values I ν δ) R
  | .atom _, x => x
  | .member _, p => p.2
  | .prod a b, p => (results a p.1, results b p.2)
  | .list a, xs => List.map (results a) xs

variable (h : G.Realizes I) (step : Step (I := I) ν δ G R)

def combined : G.Algebra (H.values I ν δ) (WithInput (I := I) ν δ R) := fun i c fields =>
  let xs := fun j => original ν δ (G.field i c j) (fields j)
  (h.make ν δ i c xs, step i c xs fun j => results ν δ (G.field i c j) (fields j))

def recursor (i : H.Index) (x : Member (I := I) ν δ i) : R i :=
  (h.fold ν δ (combined ν δ h step) i x).2

end Fold

variable {H : Header} {G : Group H} {ν : Sizes H.lengths} {I : Core.TypeModel}
  {O : TypeOps} {p : Mapping.Plan} {B : Library O} {S : Signature O}
  (b : Bindings G ν p B S) (N : Model S) (std : Standard B N.families)
  (σ : Fin H.params → Ty O 0) (h : G.Realizes I)
  {R : H.Index → Type} (step : Step (I := I) ν (params N.families σ) G R)

/-- Each clause is about the qualified constant at the given instance. -/
def Clauses (f : (i : H.Index) → Member (I := I) ν (params N.families σ) i → R i) : Prop :=
  ∀ i c xs, f i (make b N std σ i c xs) =
    step i c xs (fun j => Field.mapChildren ν _ f (G.field i c j) (xs j))

variable (i : H.Index) {Y : Type}

abbrev Branches (ν : Sizes H.lengths) (δ : Core.TyEnv H.params) (G : Group H) (i : H.Index) (Y : Type) :=
  (c : G.Tag i) → Core.Curried.Args δ (G.args ν i c) → Y

/-- HOL4 takes the scrutinee first. Each branch consumes its own ordered fields. -/
def cases (δ : Core.TyEnv H.params) (x : Member (I := I) ν δ i) (fs : Branches (I := I) ν δ G i Y) : Y :=
  let v := h.out ν δ i x
  fs v.1 v.2

/-- Interface of the HOL4 scrutinee-first case operation. -/
abbrev Case (Y : Type) := Member (I := I) ν (params N.families σ) i →
  Branches (I := I) ν (params N.families σ) G i Y → Y

variable (op : (Y : Type) → Case (ν := ν) (G := G) (I := I) N σ i Y)

def CaseLaw : Prop :=
  ∀ Y c xs fs, op Y (make b N std σ i c xs) fs = fs c xs

/-- Build the anonymous pattern operations from named injections and
cases. The mismatched selector uses the Core point. -/
noncomputable def method (c : G.Tag i) {a : Core.Ty H.params} (o : G.Op ν i c a) :
    Core.Val (params N.families σ) a :=
  let δ := params N.families σ
  o.eval δ (make b N std σ i c)
    (fun x => op Bool x (fun d _ => decide (d = c)))
    (fun x => op _ x (fun d xs => if e : d = c then e ▸ xs else fun j => ((G.args ν i c j).denote δ).point))

end Silmaril.Logic.HOL4.FromLem.Datatype.Recursion
