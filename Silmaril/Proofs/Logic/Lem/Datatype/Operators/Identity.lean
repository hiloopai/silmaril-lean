module

public import Silmaril.Logic.Lem.Datatype.Operators.Identity.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Group.Proofs
open Core
variable {H : Header} {G : Group H}

theorem code_inj {s : Scheme} {x y : G.Sym s} (h : x.code = y.code) : x = y := by
  cases x with | op ν i c o =>
    cases y with | op μ k d p =>
      simp only [Sym.code, Prod.mk.injEq] at h
      obtain ⟨eq, ei, ec, eo⟩ := h
      cases List.ofFn_injective eq
      cases Fin.ext ei
      cases Fin.ext ec
      cases eq_of_heq (Op.action_inj eo)
      rfl

end Silmaril.Logic.Lem.Datatype.Group.Proofs
