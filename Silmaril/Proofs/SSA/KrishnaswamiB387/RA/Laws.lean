module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Laws.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Laws.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Code

variable {D : Finset 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {l : 𝔸} {h : Hist 𝔸}

theorem proof_commute_alloc_names (V : RA.View 𝔸) {m : Mem 𝔸} {l : 𝔸} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l) (w : Val 𝔸) {a : 𝔸}
    (hm : a ∉ supp (𝔸 := 𝔸) m) (hw : a ∉ supp (𝔸 := 𝔸) w) (hVa : a ∉ supp (𝔸 := 𝔸) V) :
    ((alloc w).bind fun x => (write l (Val.name a)).map fun y => (x, y)).erased ∅ V m ≠
      ((write l (Val.name a)).bind fun y => (alloc w).map fun x => (x, y)).erased ∅ V m := by
  intro heq
  have hlm : l ∈ supp (𝔸 := 𝔸) m := FMap.dom_subset_supp m (FMap.mem_dom_of_eq_some e)
  have hla : l ≠ a := fun h' => hm (h' ▸ hlm)
  have e₁ : (wr m a 1 Nat.one_pos w V).val l = some ⟨h⟩ := by
    rw [wr_val_of_ne _ hla]
    exact e
  have ht : 0 < max (V.ts l) h.lastTs + 1 := Nat.succ_pos _
  have hmem : Res.mk {a} ((a, PUnit.unit), erase (wr (wr m a 1 Nat.one_pos w V) l
        (max (V.ts l) h.lastTs + 1) ht (Val.name a) (V.set a 1))) ∈
      ((alloc w).bind fun x => (write l (Val.name a)).map fun y => (x, y)).erased ∅ V m :=
    ⟨{a}, (a, PUnit.unit), _, _, ⟨{a}, ∅, a, V.set a 1, _,
      alloc_ends.2 ⟨rfl, hm, hw, hVa, Finset.notMem_empty a, 1, Nat.one_pos, rfl, rfl⟩,
      ⟨PUnit.unit, (write_ends e₁).2 ⟨by rw [RA.View.set_ts_ne _ _ hla]; exact hV, rfl, _, ht,
        by rw [RA.View.set_ts_ne _ _ hla]; omega, by omega, rfl, rfl⟩, rfl⟩,
      (Finset.union_empty _).symm⟩, rfl⟩
  rw [heq] at hmem
  obtain ⟨B, xy, V', m', ⟨B₁, B₂, y, V₂, m₂, he₁, ⟨x, he₂, rfl⟩, rfl⟩, e'⟩ := hmem
  obtain ⟨-, rfl, t₂, ht₂, -, -, rfl, rfl⟩ := (write_ends e).1 he₁
  obtain ⟨rfl, hxm, -, -, -, t₃, ht₃, rfl, rfl⟩ := alloc_ends.1 he₂
  -- the name `x` is not `a`, and not `l`: the memory has them after the `write`
  have hxa : x ≠ a := fun h' => by
    have h1 := supp_subset_wr m l t₂ ht₂ (Val.name a) V
      (Finset.mem_union_left _ (by rw [Val.supp_name]; exact Finset.mem_singleton_self a))
    rcases Finset.mem_insert.1 h1 with h1 | h1
    · exact hla h1.symm
    · exact hxm (h' ▸ h1)
  have hxl : l ≠ x := fun h' => hxm (h' ▸ FMap.dom_subset_supp _
    (FMap.mem_dom_of_eq_some (wr_val_self m l t₂ ht₂ (Val.name a) V)))
  rw [erase_wr, erase_wr, erase_wr, erase_wr] at e'
  obtain ⟨π, hπ, hfix⟩ := Res.mk_eq_mk.1 e'
  have h1 : π a = x := congrArg (fun z => z.1.1) hπ
  have h2 : π • ((erase m).set a w).set l (Val.name a) =
      ((erase m).set l (Val.name a)).set x w := congrArg Prod.snd hπ
  have hl : π l = l := by
    have hd : l ∈ (((erase m).set a w).set l (Val.name a)).dom := by
      refine (Heap.hdom _ l).2 ?_
      rw [Heap.set_val, RA.ifp rfl]
      exact Option.some_ne_none _
    refine (hfix l ?_).1 fun h' => hla (Finset.mem_singleton.1 h')
    show l ∈ supp (𝔸 := 𝔸) (((a, PUnit.unit), ((erase m).set a w).set l (Val.name a)) :
      (𝔸 × PUnit) × Heap 𝔸)
    rw [supp_prod]
    exact Finset.mem_union_right _ (Heap.dom_subset_supp _ hd)
  rw [Heap.smul_set, Heap.smul_set, hl, h1] at h2
  have h3 : (((π • erase m).set x (π • w)).set l (π • Val.name a)).val l =
      (((erase m).set l (Val.name a)).set x w).val l := by rw [h2]
  rw [Heap.set_val, RA.ifp rfl, Heap.set_val, RA.ifn hxl, Heap.set_val, RA.ifp rfl] at h3
  have h4 : Val.name (π a) = Val.name a := Option.some.inj h3
  rw [h1] at h4
  exact hxa (Val.name.inj h4)

end RAV

end SSA
