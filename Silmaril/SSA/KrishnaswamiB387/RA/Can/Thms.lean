module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Can.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Can.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

section Sub

variable {σ : Cfg 𝔸 S W Fml X} {g z e : Part 𝔸 W Fml} {t : 𝔸}

/-- The part of the environment is a part of the product of the other parts. -/
theorem sub_env_of_others (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) : Sub g.1 e.1 := by
  obtain ⟨E, -, hpE⟩ := he.take (Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩)
  exact (Sub.of_join_left hpE).fst

end Sub

end Pool

end SSA
