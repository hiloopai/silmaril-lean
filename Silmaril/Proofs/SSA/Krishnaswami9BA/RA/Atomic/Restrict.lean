module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Restrict.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Restrict.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom

universe u

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] [NomSepAlg 𝔸 W]

theorem proof_restrict_equivariant {M : Machine 𝔸 S' W} (hM : M.Equivariant) (f : ActSig.Hom 𝔸 S S') :
    (M.restrict f).Equivariant := by
  rintro π ⟨k, arg⟩ w
  have e : M.step ⟨f.kind k, π • f.arg k arg⟩ (π • w) =
      (M.step ⟨f.kind k, f.arg k arg⟩ w).map fun O => (fun x => π • x) '' O :=
    hM π ⟨f.kind k, f.arg k arg⟩ w
  show (M.step ⟨f.kind k, f.arg k (π • arg)⟩ (π • w)).map (fun O =>
      Res.map (backOut f k) (backOut_smul f k) '' O) =
    ((M.step ⟨f.kind k, f.arg k arg⟩ w).map fun O =>
      Res.map (backOut f k) (backOut_smul f k) '' O).map fun O => (fun x => π • x) '' O
  rw [f.arg_smul, e, Option.map_map, Option.map_map]
  congr 1
  funext O
  show Res.map (backOut f k) (backOut_smul f k) '' ((fun x => π • x) '' O) =
    (fun x => π • x) '' (Res.map (backOut f k) (backOut_smul f k) '' O)
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun o _ => Res.map_smul _ _ π o

theorem proof_restrict_noInvent {M : Machine 𝔸 S' W} (hM : M.NoInvent) (f : ActSig.Hom 𝔸 S S') :
    (M.restrict f).NoInvent := by
  intro a w O hstep o ho
  rw [restrict_step] at hstep
  obtain ⟨O', hstep', rfl⟩ := Option.map_eq_some_iff.1 hstep
  obtain ⟨o', ho', rfl⟩ := ho
  exact (Res.supp_map_subset _ _ o').trans ((hM _ w O' hstep' o' ho').trans
    (Finset.union_subset_union_left (f.supp_act_subset a)))

theorem proof_restrict_not_blocked {M : Machine 𝔸 S' W} (hM : ∀ a w, M.step a w ≠ some ∅)
    (f : ActSig.Hom 𝔸 S S') (a : S.Act) (w : W) : (M.restrict f).step a w ≠ some ∅ := by
  intro hb
  rw [restrict_step] at hb
  obtain ⟨O', hstep', e⟩ := Option.map_eq_some_iff.1 hb
  exact hM _ w (hstep'.trans (congrArg some (Set.image_eq_empty.1 e)))

end Machine

end SSA
