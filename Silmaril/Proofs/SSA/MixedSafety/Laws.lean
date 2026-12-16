module

public import Silmaril.SSA.MixedSafety.Machine.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety
open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg SSA.RAV
open scoped Pointwise ProdAlg

variable {𝔸 M W I : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {S A : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (A.Ret k)]
  [NomSepAlg 𝔸 M] [NomSepAlg 𝔸 W] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem read_perm {Y : Type} [Nominal 𝔸 Y] {P : Fam 𝔸 Y W} {w : W} {b : Y}
    (π : FinPerm 𝔸) (hr : read P w = some b) : read (π • P) (π • w) = some (π • b) := by
  obtain ⟨hf, r, p, hj, hp⟩ := read_some.mp hr
  exact read_some.mpr ⟨hf.smul π, _, _, NomSepAlg.join_smul π hj, Fam.mem_smul_sat.mpr hp⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem reply_smul (π : FinPerm 𝔸) (g : GKind I) (a : GKind.Arg 𝔸 El W g) (w : W) :
    reply El g (π • a) (π • w) = (reply El g a w).map (π • ·) := by
  cases g with
  | inhale _ | exhale _ | new => rfl
  | observe i =>
    change Fam 𝔸 (El i) W at a
    change read (π • a) (π • w) = (read a w).map (π • ·)
    apply Option.ext
    intro b
    rw [Option.map_eq_some_iff]
    constructor
    · intro hb
      refine ⟨π⁻¹ • b, ?_, smul_inv_smul π b⟩
      simpa only [inv_smul_smul] using read_perm π⁻¹ hb
    · rintro ⟨x, hx, rfl⟩
      exact read_perm π hx

variable [∀ k, Nominal 𝔸 (S.Arg k)] {N : Machine 𝔸 (S.withView 𝔸) M}
  {see : M → W} (M₀ : Machine 𝔸 A W)

/-- No equivariance assumption on the auxiliary machine. Only the
observation of the projected state depends on the ghost argument. -/
theorem equivariant (hW : NomSepAlg.W1 𝔸 W) (hn : N.Equivariant)
    (he : ∀ (π : FinPerm 𝔸) m, see (π • m) = π • see m) :
    (ghostMach El N see M₀).Equivariant := by
  rintro π ⟨k | g, x⟩ m
  · exact hn π ⟨k, x⟩ m
  · obtain ⟨a, V⟩ : GKind.Arg 𝔸 El W g × RA.View 𝔸 := x
    change (ghostMach El N see M₀).step ⟨.inr g, (π • a, π • V)⟩ (π • m) =
      ((ghostMach El N see M₀).step ⟨.inr g, (a, V)⟩ m).map (fun O => (π • ·) '' O)
    rw [ghost_reply El N see M₀ hW, ghost_reply El N see M₀ hW, he, reply_smul]
    cases reply El g a (see m) with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      erw [Set.image_singleton, Res.smul_mk, Finset.map_empty]
      rfl

/-- A successful ghost outcome is unique. Equivariance therefore
bounds its support by the argument, the incoming view and the memory. -/
theorem noInvent (hW : NomSepAlg.W1 𝔸 W) (hn : N.NoInvent)
    (he : ∀ (π : FinPerm 𝔸) m, see (π • m) = π • see m) :
    (ghostMach El N see M₀).NoInvent := by
  rintro ⟨k | g, x⟩ m O hO o ho
  · have h := hn ⟨k, x⟩ m O hO o ho
    rw [ActSig.supp_act] at h ⊢
    exact h
  · obtain ⟨a, V⟩ : GKind.Arg 𝔸 El W g × RA.View 𝔸 := x
    erw [ghost_reply El N see M₀ hW g a V m] at hO
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hO
    cases Set.mem_singleton_iff.mp ho
    erw [supp_actV (S := ghostSig 𝔸 S El W) (.inr g) a V]
    apply supp_subset
    intro π hπ
    have ha := supp_supports a π (fun i hi => hπ i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
    have hv := supp_supports V π (fun i hi => hπ i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
    have hm := supp_supports m π (fun i hi => hπ i (Finset.mem_union_right _ hi))
    have eq := reply_smul El π g a (see m)
    rw [ha, ← he, hm, hb] at eq
    have hfix : π • b = b := Option.some.inj eq.symm
    erw [Res.smul_mk, Finset.map_empty, Prod.smul_mk, Prod.smul_mk, hfix, hv, hm]

end Silmaril.Proofs.SSA.MixedSafety
