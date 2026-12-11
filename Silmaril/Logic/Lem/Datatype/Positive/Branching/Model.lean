module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Defs

/-! # Observing all positions through the original Core types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching
open Core
variable {H : Header} {G : Group H} {L : Labels G} {V : H.Atom → Type}
  {s t : Field H} {a : Code s} {b : Code t}

namespace Tree
def atomEquiv (d : H.Atom) : Tree L V (.atom d) ≃ V d where
  toFun | .atom _ x => x
  invFun := .atom d
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

def pairEquiv : Tree L V (.prod a b) ≃ Tree L V a × Tree L V b where
  toFun | .pair x y => (x, y)
  invFun p := .pair p.1 p.2
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

def manyEquiv : Tree L V (.list a) ≃ Σ n, Fin n → Tree L V a where
  toFun | .many n xs => ⟨n, xs⟩
  invFun p := .many p.1 p.2
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

def powerEquiv (d : H.Atom) : Tree L V (.power d a) ≃ (V d → Tree L V a) where
  toFun | .power _ xs => xs
  invFun := .power d
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

def nodeEquiv (i : H.Index) :
    Tree L V (.member i) ≃ Σ c : G.Tag i, (j : G.Slot i c) → Tree L V (L.slot i c j) where
  toFun | .node _ c xs => ⟨c, xs⟩
  invFun p := .node i p.1 p.2
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl
end Tree

namespace Labels
/-- Unfold at the actual instance into a tag and the original Core fields. -/
class View {P} (F : Description P) [Carriers F] where
  unfold : {H : Header} → {G : Group H} → {L : Labels G F} → {I : TypeModel} →
    L.Realizes I → (i : H.Index) → (ν : Sizes (P.site H i).lengths) → (δ : TyEnv (P.site H i).params) →
      Val δ ((P.site H i).self ν i) ≃ Σ c : G.Tag i, Curried.Args δ (L.argsAt i ν c)

namespace Realizes
variable {I : TypeModel} (h : L.Realizes I) (ν : Sizes H.lengths) (δ : TyEnv H.params)

def fieldEquiv : {s : Field H} → (x : Code s) → Tree L (H.values I ν δ) x ≃ Val δ (x.type ν)
  | _, .atom d => Tree.atomEquiv d
  | _, .member i => Equiv.cast (h i ν δ).symm
  | _, .prod x y => Tree.pairEquiv.trans ((fieldEquiv x).prodCongr (fieldEquiv y))
  | _, .list x => (Tree.manyEquiv.trans List.equivSigmaTuple.symm).trans (fieldEquiv x).listEquivOfEquiv
  | _, .power d x => (Tree.powerEquiv d).trans (Equiv.piCongrRight fun _ => fieldEquiv x)

theorem apply_field (d : H.Atom) (x : Tree L (H.values I ν δ) (.power d a)) (v : H.values I ν δ d) :
    h.fieldEquiv ν δ (.power d a) x v = h.fieldEquiv ν δ a (Tree.powerEquiv d x v) := rfl

instance : View regular where
  unfold {_ _ L _} h i ν δ :=
    ((Equiv.cast (h i ν δ)).trans (Tree.nodeEquiv i)).trans
      (Equiv.sigmaCongrRight fun c => Equiv.piCongrRight fun j => h.fieldEquiv ν δ (L.slot i c j))

section
variable {P : Profiles} {F : Description P} [Carriers F] [View F] {L : Labels G F}
  (h : L.Realizes I) (i : H.Index) (ν : Sizes (P.site H i).lengths) (δ : TyEnv (P.site H i).params)

def outAt : Val δ ((P.site H i).self ν i) ≃ Σ c : G.Tag i, Curried.Args δ (L.argsAt i ν c) :=
  View.unfold h i ν δ

variable (c : G.Tag i) (xs : Curried.Args δ (L.argsAt i ν c)) (x : Val δ ((P.site H i).self ν i))

def makeAt : Val δ ((P.site H i).self ν i) := (h.outAt i ν δ).symm ⟨c, xs⟩
def testAt : Bool := decide ((h.outAt i ν δ x).1 = c)
def selectAt : Curried.Args δ (L.argsAt i ν c) :=
  let p := h.outAt i ν δ x
  if e : p.1 = c then e ▸ p.2 else fun j => ((L.argsAt i ν c j).denote δ).point

@[simp] theorem out_makeAt : h.outAt i ν δ (h.makeAt i ν δ c xs) = ⟨c, xs⟩ :=
  (h.outAt i ν δ).apply_symm_apply _

@[simp] theorem test_makeAt (k : G.Tag i) : h.testAt i ν δ k (h.makeAt i ν δ c xs) = decide (c = k) := by
  rw [testAt, out_makeAt]

@[simp] theorem select_makeAt : h.selectAt i ν δ c (h.makeAt i ν δ c xs) = xs := by
  unfold selectAt; rw [out_makeAt]; simp

theorem exhaustiveAt (y : Val δ ((P.site H i).self ν i)) : ∃ k ys, y = h.makeAt i ν δ k ys :=
  ⟨_, _, ((h.outAt i ν δ).symm_apply_apply y).symm⟩

theorem make_selectAt (hit : h.testAt i ν δ c x = true) : h.makeAt i ν δ c (h.selectAt i ν δ c x) = x := by
  have e : (h.outAt i ν δ x).1 = c := of_decide_eq_true hit
  subst c; simp [selectAt, makeAt]

theorem match_iffAt : x = h.makeAt i ν δ c xs ↔ h.testAt i ν δ c x = true ∧ h.selectAt i ν δ c x = xs :=
  ⟨fun e => by simp [e], fun ⟨ht, hs⟩ => hs ▸ (h.make_selectAt i ν δ c x ht).symm⟩

end

section
variable {F : Description} [Carriers F] [View F] {L : Labels G F}
  (h : L.Realizes I) (ν : Sizes H.lengths) (δ : TyEnv H.params) (i : H.Index)

abbrev out := h.outAt i ν δ
abbrev make := h.makeAt i ν δ
abbrev test := h.testAt i ν δ
abbrev select := h.selectAt i ν δ

variable (c : G.Tag i) (xs : Curried.Args δ (L.args ν i c)) (x : Val δ (H.self ν i))

@[simp] theorem out_make : h.out ν δ i (h.make ν δ i c xs) = ⟨c, xs⟩ :=
  h.out_makeAt i ν δ c xs

@[simp] theorem test_make (k : G.Tag i) : h.test ν δ i k (h.make ν δ i c xs) = decide (c = k) :=
  h.test_makeAt i ν δ c xs k

@[simp] theorem select_make : h.select ν δ i c (h.make ν δ i c xs) = xs :=
  h.select_makeAt i ν δ c xs

theorem exhaustive (y : Val δ (H.self ν i)) : ∃ k ys, y = h.make ν δ i k ys :=
  h.exhaustiveAt i ν δ y

theorem make_select (hit : h.test ν δ i c x = true) : h.make ν δ i c (h.select ν δ i c x) = x :=
  h.make_selectAt i ν δ c x hit

theorem match_iff : x = h.make ν δ i c xs ↔ h.test ν δ i c x = true ∧ h.select ν δ i c x = xs :=
  h.match_iffAt i ν δ c xs x

end

variable (i : H.Index) (c : G.Tag i) (xs : Curried.Args δ (L.args ν i c))

theorem tree_make : (h.fieldEquiv ν δ (.member i)).symm (h.make ν δ i c xs) =
    .node i c (fun j => (h.fieldEquiv ν δ (L.slot i c j)).symm (xs j)) :=
  (h.fieldEquiv ν δ (.member i)).symm_apply_apply _

end Realizes
end Labels
end Silmaril.Logic.Lem.Datatype.Positive.Branching
