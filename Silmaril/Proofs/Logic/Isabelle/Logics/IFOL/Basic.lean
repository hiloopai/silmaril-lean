module

public import Silmaril.Logic.Isabelle.Logics.IFOL.Defs
public import Silmaril.Logic.Isabelle.Logics.FOL.Thms

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.IFOL

open Silmaril.Logic.Isabelle.Logics

theorem all_ex_eq : IFOL.system.derives [] ⟨0, [], .all (.ex (.eq (.var 1) (.var 0)))⟩ := by
  let P : FOL.Formula 2 := .eq (.var 1) (.var 0)
  let x : FOL.Term 1 := .var 0
  let t : IFOL.system.Proof := .infer .refl ⟨1, [], .eq x x⟩ []
  let u : IFOL.system.Proof := .infer .exI ⟨1, [], .ex P⟩ [t]
  refine ⟨.infer .allI ⟨0, [], .all (.ex P)⟩ [u], .infer ⟨by decide, .allI (k := 0) (Γ := []) (P := .ex P)⟩ ?_, rfl⟩
  simp only [List.forall_mem_singleton]
  refine .infer ⟨by decide, .exI (P := P) (Γ := []) x⟩ ?_
  simp only [List.forall_mem_singleton]
  exact .infer ⟨by decide, .refl⟩ (by simp)

theorem not_ex_all_eq : ¬ FOL.system.derives [] ⟨0, [], .ex (.all (.eq (.var 1) (.var 0)))⟩ := by
  intro d
  let M : FOL.Model := ⟨Bool, ⟨true⟩, fun _ _ => false, fun _ _ => False⟩
  have h := FOL.sound d M (by simp) Fin.elim0 (by simp)
  obtain ⟨y, hy⟩ : ∃ y : Bool, ∀ x : Bool, y = x := h
  exact Bool.noConfusion ((hy true).symm.trans (hy false))

end Silmaril.Proofs.Logic.Isabelle.Logics.IFOL
