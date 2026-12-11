module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Terms

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Methods.Proofs
open Core Elaboration
variable {w : World} {info : Classes.Adapter.Inventory} {s : Scope} {c : Clause} {a : Tree}
  (m : Methods w info s a c) (h : a.group.Realizes w.types)
  (i : @Pattern.Includes w.types _ _ w.runtime h.model) (f : w.frag.Const ⟨1, m.type⟩)

theorem targets (eq : m.Correct h (w.runtime _ f)) :
    letI := w.types; ClosedTargets (m.sides i.hom f) w.runtime := by
  let _ := w.types
  refine (closedTargets_iff _ _).2 ?_
  intro j δ
  cases j
  · have hLeaf (x : Val δ Tree.param) : w.runtime _ (leafSym i.hom) δ x = a.ofLeaf h δ x :=
      (congrFun (congrFun (congrFun (congrFun i.agrees _)
        (Datatype.Group.Sym.op (G := a.group) Fin.elim0 Tree.root Tree.tip .ctor)) δ) x).trans
        (h.ctor_eq (ν := Fin.elim0) (δ := δ) (i := Tree.root) (c := Tree.tip) (fun _ => x))
    simp only [sides, Term.value, Term.eval, read_global]
    funext dm x
    change w.runtime _ f δ dm (w.runtime _ (leafSym i.hom) δ x) = _
    rw [hLeaf]
    exact (eq δ dm).1 x
  · have hNode (l r : Val δ a.self) : w.runtime _ (nodeSym i.hom) δ l r = a.ofNode h δ l r := by
      let z := Datatype.Group.Sym.op (G := a.group) Fin.elim0 Tree.root Tree.fork .ctor
      let xs : Fin 2 → Val δ a.self := Fin.cases l (fun _ => r)
      have hz := h.ctor_eq (ν := Fin.elim0) (δ := δ) (i := Tree.root) (c := Tree.fork) xs
      have he : h.model _ z δ l r = a.ofNode h δ l r := hz
      exact (congrFun (congrFun (congrFun (congrFun (congrFun i.agrees _) z) δ) l) r).trans he
    simp only [sides, Term.value, Term.eval, read_global]
    funext dm l r
    change w.runtime _ f δ dm (w.runtime _ (nodeSym i.hom) δ l r) = _
    rw [hNode]
    exact (eq δ dm).2 l r

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Methods.Proofs
