module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Defs
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Traversal.Tree

/-! # Descent and the unique interpretation of a predicate tree -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal
open Core

section
variable {H : Datatype.Header} {I : TypeModel} (ν : Datatype.Sizes H.lengths) (δ : TyEnv H.params)

/-- Combine with `child_make` or `child_select` at any slot of a mutual group. -/
theorem member (i : H.Index) (xs : List (Val δ (H.self ν i))) {x} (hx : x ∈ xs) :
    Occurs ν δ ⟨i, x⟩ (.list (.member i)) xs := ⟨x, hx, rfl⟩

theorem member_snd (s : Datatype.Field H) (i : H.Index)
    (xs : List (Val δ (s.type ν) × Val δ (H.self ν i))) {x} (hx : x ∈ xs) :
    Occurs ν δ ⟨i, x.2⟩ (.list (.prod s (.member i))) xs := ⟨x, hx, .inr rfl⟩

/-- Move a certified traversal from the original field to the fold
results. Includes lists of children and lists of labeled children. -/
theorem All.mapChildren {w : Elaboration.World} (g : All.Resolved w) {R : H.Index → Type}
    (f : (i : H.Index) → Val δ (H.self ν i) → R i) (s : Datatype.Field H)
    (p : s.Result (H.values I ν δ) R → Bool) (xs : List (Val δ (s.type ν))) :
    List.all (Datatype.Field.mapChildren ν δ f (.list s) xs) p =
      g.val.value (fun _ => (s.type ν).denote δ) (p ∘ Datatype.Field.mapChildren ν δ f s) xs :=
  List.all_map.trans (g.property (fun _ => (s.type ν).denote δ) _ xs).symm
end

namespace Tree
variable (a : Tree) {I : TypeModel} (h : a.group.Realizes I) (δ : TyEnv 0)

theorem descent (xs : List (Val δ a.edge)) {y} (hy : y ∈ xs) :
    Child h Fin.elim0 δ ⟨root, y.2⟩ ⟨root, a.ofNode h δ xs⟩ :=
  (child_make h Fin.elim0 δ _ root fork (fun _ => xs)).2
    ⟨(0 : Fin 1), member_snd (H := a.header) (I := I) Fin.elim0 δ (.atom a.token) root xs hy⟩

theorem run_leaf (p : Val δ a.result) : a.run h δ (a.ofLeaf h δ p) = p :=
  Proofs.ofLeaf a h δ p

theorem run_node (xs : List (Val δ a.edge)) (x : Val δ a.arg) :
    a.run h δ (a.ofNode h δ xs) x = xs.all (fun y => a.run h δ y.2 x) :=
  Proofs.ofNode a h δ xs x

variable (all : Val δ (All.ty a.edge)) (law : ∀ p xs, all p xs = List.all xs p)
include law

theorem equations : a.Equations h δ all (a.run h δ) :=
  ⟨fun p x => congrFun (a.run_leaf h δ p) x, fun xs x => (a.run_node h δ xs x).trans (law _ _).symm⟩

theorem unique (f : Val δ a.type) (eqn : a.Equations h δ all f) : f = a.run h δ :=
  Proofs.unique a h δ all law f eqn

end Tree
end Silmaril.Logic.Lem.Recursion.Nominal.Traversal
