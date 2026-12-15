module

public import Silmaril.SSA.Krishnaswami.Ghost.Fam.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Fam.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Fam

variable {𝔸 : Type*} {A W : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) W]

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_funSupports (𝓟 : Fam 𝔸 A W) : FunSupports (↑(supp (𝔸 := 𝔸) 𝓟) : Set 𝔸) 𝓟.sat := by
  intro π hπ a
  have h : π • 𝓟 = 𝓟 := smul_eq_of_fixes_supp hπ
  have := congrArg (fun 𝓠 : Fam 𝔸 A W => 𝓠.sat (π • a)) h
  simp only [smul_sat, inv_smul_smul] at this
  exact this

end Fam

section Supp

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

theorem proof_supp_join_subset {W : Type*} [NomSepAlg 𝔸 W] {h g w : W} (hj : SepAlg.Join h g w) :
    supp (𝔸 := 𝔸) w ⊆ supp h ∪ supp g := by
  refine supp_subset fun π hπ => ?_
  have := NomSepAlg.join_smul π hj
  rw [smul_eq_of_fixes_supp (x := h) fun a ha => hπ a (by simp [ha]),
    smul_eq_of_fixes_supp (x := g) fun a ha => hπ a (by simp [ha])] at this
  exact SepAlg.join_func this hj

end Supp

end SSA
