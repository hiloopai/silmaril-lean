module

public import Silmaril.SSA.ExecutionComparison.Defs

public section

namespace SSA.ExecutionComparison.Names.Proofs

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {F B C : Finset 𝔸} {x y : X}

private theorem transport {f : X → Set (Res 𝔸 Y)}
    (hf : FunSupports (↑F : Set 𝔸) f) (hn : ∀ u o, o ∈ f u → supp o ⊆ supp u ∪ F)
    (e : Res.mk B x = Res.mk C y) (b : Disjoint B F) (c : Disjoint C F) :
    Res.nu B '' f x ⊆ Res.nu C '' f y := by
  obtain ⟨π, rfl, fixF, out, iff⟩ := Res.exists_perm_of_mk_eq e F b c
  rintro _ ⟨o, ho, rfl⟩
  rw [← hf π fixF x]
  exact ⟨π • o, Set.smul_mem_smul_set ho, Res.nu_transport fixF out iff b c o (hn x o ho)⟩

theorem sets {f : X → Set (Res 𝔸 Y)}
    (hf : FunSupports (↑F : Set 𝔸) f) (hn : ∀ u o, o ∈ f u → supp o ⊆ supp u ∪ F)
    (e : Res.mk B x = Res.mk C y) (b : Disjoint B F) (c : Disjoint C F) :
    Res.nu B '' f x = Res.nu C '' f y :=
  Set.Subset.antisymm (transport hf hn e b c) (transport hf hn e.symm c b)

private theorem single {f : X → Y} (hf : FunSupports (↑F : Set 𝔸) f)
    (e : Res.mk B x = Res.mk C y) (b : Disjoint B F) (c : Disjoint C F) :
    Res.mk B (f x) = Res.mk C (f y) := by
  obtain ⟨π, rfl, fixF, out, iff⟩ := Res.exists_perm_of_mk_eq e F b c
  refine Res.mk_eq_mk.mpr ⟨π, hf π fixF x, fun a ha => ?_⟩
  rcases Finset.mem_union.mp (supp_subset (hf.apply x) ha) with h | h
  · have h₁ := Finset.disjoint_right.mp b h
    have h₂ := Finset.disjoint_right.mp c h
    simp [h₁, h₂, fixF a h]
  · exact ⟨out a h, iff a h⟩

theorem lift {f : X → Y} (hf : FunSupports (↑F : Set 𝔸) f) :
    ∃! g : Res 𝔸 X → Res 𝔸 Y, FunSupports (↑F : Set 𝔸) g ∧
      ∀ B x, Disjoint B F → g (Res.mk B x) = Res.mk B (f x) := by
  choose C y he hd using fun o : Res 𝔸 X => Res.exists_rep_disjoint o F
  let g o := Res.mk (C o) (f (y o))
  have eval B x (b : Disjoint B F) : g (Res.mk B x) = Res.mk B (f x) :=
    single hf (he _).symm (hd _) b
  refine ⟨g, ⟨?_, eval⟩, ?_⟩
  · intro π hp o
    obtain ⟨B, x, rfl, hb⟩ := Res.exists_rep_disjoint o F
    rw [eval B x hb, Res.smul_mk, Res.smul_mk, hf π hp x,
      eval _ _ (disjoint_map_of_fixes hp hb)]
  · intro g' h
    funext o
    obtain ⟨B, x, rfl, hb⟩ := Res.exists_rep_disjoint o F
    exact (h.2 B x hb).trans (eval B x hb).symm

theorem frame_rep {Q : Set (X × W)} {g h w v : W}
    (e : Res.mk B (x,w) = Res.mk C (y,v)) (hb : Avoids B Q) (hc : Avoids C Q)
    (bg : Disjoint B (supp g)) (cg : Disjoint C (supp g))
    (j : Join h g w) (hq : (x,h) ∈ Q) : ∃ t, Join t g v ∧ (y,t) ∈ Q := by
  obtain ⟨U,hu,bu⟩ := hb
  obtain ⟨V,hv,cv⟩ := hc
  obtain ⟨π,eq,fixT,_,_⟩ := Res.exists_perm_of_mk_eq e (supp g ∪ (U ∩ V))
    (Finset.disjoint_union_right.mpr ⟨bg, bu.mono_right Finset.inter_subset_left⟩)
    (Finset.disjoint_union_right.mpr ⟨cg, cv.mono_right Finset.inter_subset_right⟩)
  have fg : π • g = g := smul_eq_of_fixes_supp fun a ha => fixT a (Finset.mem_union_left _ ha)
  have fq : π • Q = Q := (Supports.inter hu hv) π fun a ha => fixT a (Finset.mem_union_right _ ha)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨π • h, fg ▸ NomSepAlg.join_smul π j, fq ▸ Set.smul_mem_smul_set (a := π) hq⟩

end SSA.ExecutionComparison.Names.Proofs
