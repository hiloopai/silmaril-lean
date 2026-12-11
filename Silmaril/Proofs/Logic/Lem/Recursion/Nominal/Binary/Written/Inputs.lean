module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Contract

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Proofs
open Core Elaboration Development
variable {t P w v s ts b pub} {e : Extension w v} (g : Reading P t e s ts b pub)

theorem solves {A C N} (ok : N ∈ (follow A e C).admitted) : g.Solves N := by
  let _ := N.types
  let M := N.terms.reduct e.hom
  have saved := g.fn.equation ok
  refine ⟨saved, fun h hd hl atFold δ dm f => ?_⟩
  let ρ := (emptyEnv δ).push (a := g.ops.profile.dict) dm
  let l := g.ops.leaf.val.eval M δ ρ
  let n := g.ops.node.val.eval M δ ρ
  have run : N.terms _ g.fn.symbol δ dm = g.layout.tree.run h δ g.ops.profile.result l n :=
    (congrFun (congrFun saved δ) dm).trans
      (congrFun (congrFun ((read_global (M := M) g.foldSymbol ρ).trans (atFold δ)) l) n)
  rw [Written.equation_iff h δ g.ops g.heads M hd hl, run]
  exact ⟨g.layout.tree.unique _ _ _ _ _ _, fun r => r.symm ▸ g.layout.tree.equations _ _ _ _ _⟩

theorem runtime (δ : TyEnv 1) (dm : @Val 1 w.types δ g.ops.profile.dict)
    (f : @Val 1 w.types δ (oracle g.layout g.ops.profile)) :
    Equation (g.types.symm ▸ g.layout.realizes P) δ g.ops g.heads w.runtime dm f ↔
      f = v.runtimeAt e.types_eq _ g.fn.symbol δ dm := by
  let _ := w.types
  have on : w.rules.isSome := by simp [g.on]
  let h := g.types.symm ▸ g.layout.realizes P
  have same := g.fn.designated
  have hit := g.ops.correct (g.part.includes g.on g.types) (g.layout.realizes P) δ dm
  rw [Written.equation_iff h δ g.ops g.heads _ (w.dataLaw on) (w.listsLaw on), same]
  exact ⟨fun a => (g.layout.tree.unique _ _ _ _ _ _ a).trans (g.layout.tree.unique _ _ _ _ _ _ hit).symm,
    fun r => r.symm ▸ hit⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Proofs
