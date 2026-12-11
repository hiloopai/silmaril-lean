module

public import Silmaril.Logic.Lem.Datatype.Defs
public import Silmaril.Logic.Lem.Core.Curried.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.List

/-! # Simultaneous installation and one-step decomposition of Lem datatypes -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype
open Core

variable {H : Header}

abbrev Header.values (I : TypeModel) (ν : Sizes H.lengths) (δ : TyEnv H.params)
    (a : H.Atom) := @Val _ I δ (a.val.erase ν)

/-- Install a finite family of meanings computed over the same base. -/
@[instance_reducible] def bindHeads {k} (I : TypeModel) (cs : Fin k → TypeCtor)
    (meaning : ∀ i, (cs i).Meaning) : TypeModel :=
  (List.finRange k).foldr (fun i J => J.bind (cs i) (meaning i)) I

namespace Group
variable {G : Group H}

def Checked.meaning (ok : G.Checked) (I : TypeModel) (i : H.Index) : (H.head i).Meaning :=
  fun ν δ => ⟨G.Tree (H.values I ν δ) (.member i),
    (ok.seed i).map fun a _ => (@Ty.denote _ I δ (a.val.erase ν)).point⟩

/-- All carriers are built over the same input table, independently of installation order. -/
@[instance_reducible] def Checked.install (ok : G.Checked) (I : TypeModel) : TypeModel :=
  bindHeads I H.head (ok.meaning I)

def Realizes (G : Group H) (I : TypeModel) : Prop :=
  ∀ ν δ i, @Val _ I δ (H.self ν i) = G.Tree (H.values I ν δ) (.member i)

namespace Tree
variable {V : H.Atom → Type}

def atomEquiv (a : H.Atom) : G.Tree V (.atom a) ≃ V a where
  toFun | .atom _ x => x
  invFun := .atom a
  left_inv := by intro t; cases t; rfl
  right_inv _ := rfl

def pairEquiv (a b : Field H) : G.Tree V (.prod a b) ≃ G.Tree V a × G.Tree V b where
  toFun | .pair x y => (x, y)
  invFun p := .pair p.1 p.2
  left_inv := by intro t; cases t; rfl
  right_inv _ := rfl

def manyEquiv (a : Field H) : G.Tree V (.list a) ≃ Σ n, Fin n → G.Tree V a where
  toFun | .many n xs => ⟨n, xs⟩
  invFun p := .many p.1 p.2
  left_inv := by intro t; cases t; rfl
  right_inv _ := rfl

def nodeEquiv (i : H.Index) :
    G.Tree V (.member i) ≃ Σ c : G.Tag i, (j : G.Slot i c) → G.Tree V (G.field i c j) where
  toFun | .node _ c xs => ⟨c, xs⟩
  invFun p := .node i p.1 p.2
  left_inv := by intro t; cases t; rfl
  right_inv _ := rfl

end Tree

abbrev args (G : Group H) (ν : Sizes H.lengths) (i : H.Index) (c : G.Tag i) :=
  fun j => (G.field i c j).type ν

namespace Realizes
variable {I : TypeModel} (h : G.Realizes I) (ν : Sizes H.lengths) (δ : TyEnv H.params)

/-- A nested list or product exposes the ordinary Core value of precisely that type. -/
def fieldEquiv : (a : Field H) → G.Tree (H.values I ν δ) a ≃ Val δ (a.type ν)
  | .atom a => Tree.atomEquiv a
  | .member i => Equiv.cast (h ν δ i).symm
  | .prod a b => (Tree.pairEquiv a b).trans ((fieldEquiv a).prodCongr (fieldEquiv b))
  | .list a => ((Tree.manyEquiv a).trans List.equivSigmaTuple.symm).trans
      (fieldEquiv a).listEquivOfEquiv

variable (i : H.Index)

/-- Exhaustive, disjoint alternatives with source-ordered, typed payloads. -/
def out : Val δ (H.self ν i) ≃ Σ c : G.Tag i, Curried.Args δ (G.args ν i c) :=
  ((Equiv.cast (h ν δ i)).trans (Tree.nodeEquiv i)).trans
    (Equiv.sigmaCongrRight fun c => Equiv.piCongrRight fun j => h.fieldEquiv ν δ (G.field i c j))

variable (c : G.Tag i)

def make (xs : Curried.Args δ (G.args ν i c)) : Val δ (H.self ν i) :=
  (h.out ν δ i).symm ⟨c, xs⟩

def test (x : Val δ (H.self ν i)) : Bool := decide ((h.out ν δ i x).1 = c)

/-- Total for HOL. On a miss the result is unconstrained by the pattern law. -/
def select (x : Val δ (H.self ν i)) : Curried.Args δ (G.args ν i c) :=
  let p := h.out ν δ i x
  if e : p.1 = c then e ▸ p.2 else fun j => ((G.args ν i c j).denote δ).point

def update (j : G.Slot i c) (x : Val δ (H.self ν i)) (v : Val δ (G.args ν i c j)) :
    Val δ (H.self ν i) :=
  h.make ν δ i c (Function.update (h.select ν δ i c x) j v)

end Realizes
end Group
end Silmaril.Logic.Lem.Datatype
