module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Proofs
open Core Elaboration Reconstruction.Expression
variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {w : World} {s : Scope}
  {ts : Surface.Targets} {b : Source.Binding} {info : Classes.Adapter.Inventory}
  {x : LayoutAt P t s ts b} {I : TypeModel} (h : x.tree.group.Realizes I) (δ : TyEnv 1)
  (p : Profile) (l : Val δ (Binary.Tree.method p.result)) (n : Val δ (Binary.Tree.join p.result))
  (f : Val δ (oracle x p))

theorem step_iff :
    (∀ z, f z = step x p h δ l n f z) ↔ x.tree.Equations h δ p.result l n f := by
  have tip v : step x p h δ l n f (x.tree.ofLeaf h δ v) = l v := by
    unfold step Binary.Tree.ofLeaf
    erw [h.out_make]; rfl
  have fork a b : step x p h δ l n f (x.tree.ofNode h δ a b) = n (f a) (f b) := by
    unfold step Binary.Tree.ofNode
    erw [h.out_make]; rfl
  constructor
  · exact fun eq => ⟨fun v => (eq _).trans (tip v), fun a b => (eq _).trans (fork a b)⟩
  · intro eq z
    obtain ⟨⟨c, xs⟩, rfl⟩ := (h.out Fin.elim0 δ Binary.Tree.root).symm.surjective z
    rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) c with rfl | rfl
    · have hv : xs = fun _ => xs (0 : Fin 1) := funext fun j => by rw [Fin.eq_zero j]
      rw [hv]; exact (eq.1 _).trans (tip _).symm
    · let a := xs (0 : Fin 2)
      let b := xs (1 : Fin 2)
      have hv : xs = Fin.cases a (fun _ => b) := funext fun j => by
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl <;> rfl
      rw [hv]; exact (eq.2 a b).trans (fork a b).symm

variable (m : Methods w info s x.tree x.clause) (u : Heads m) (M : @Model I w.frag)
  (hd : M.reduct w.data = Data.model) (hl : M.reduct w.lists = Lists.model)

include hd hl in
theorem equation_iff (dm : Val δ m.profile.dict) (f : Val δ (oracle x m.profile)) :
    Equation h δ m u M dm f ↔
      x.tree.Equations h δ m.profile.result (m.leaf.val.eval M δ ((emptyEnv δ).push dm))
        (m.node.val.eval M δ ((emptyEnv δ).push dm)) f := by
  let K : Handler (Forms.sum (Match x m.profile) (profile m)) (Reconstruction.Expression.Site.Value δ) := Handler.sum (dispatch x m.profile h δ)
    (Classes.Reconstruction.meaning (ctx := info.context) (ns := s.visible) (ps := [m.profile.param]) M δ)
  have left := (u.leaf.tree.denote_mapForms M δ Forms.right K).trans (u.leaf.eval hd hl (Classes.Reconstruction.realizes M _ hd)).symm
  have right := (u.node.tree.denote_mapForms M δ Forms.right K).trans (u.node.eval hd hl (Classes.Reconstruction.realizes M _ hd)).symm
  rw [← step_iff h δ m.profile]
  let ρ := (emptyEnv δ).push (a := m.profile.dict) dm
  exact forall_congr' fun z => Iff.of_eq (congrArg (f z = ·)
    (congrArg₂ (fun l n => step x m.profile h δ l n f z) (congrFun left ρ) (congrFun right ρ)))

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Proofs
