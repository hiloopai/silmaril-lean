module

public import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Thms
public import Silmaril.SSA.Krishnaswami.Par.Spawn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SpawnSeq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Y : Type u} [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

namespace Sched

variable (𝒮 : M.Sched)

theorem proof_exitsD_close_spawn_seq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R Y → W → Prop} {L : Tree S.R PUnit.{u + 1} → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}} {d : Tree S.R Y}
    {w w' : W} {B : Finset 𝔸} {y : Y} {h₁ h₂ u r₁ : W} (hd : J d h₁) (ht : L t h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (g : Known D t d w) :
    M.ExitsD D (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w B y w' ↔
      M.ExitsD D (t.bind fun _ => d) w B y w' := by
  have hD : D ∪ D ∪ supp w ⊆ D := by
    rw [Finset.union_self]
    exact Finset.union_subset subset_rfl g.sw
  have hk : FunSupports (↑D : Set 𝔸) fun _ : PUnit.{u + 1} => d := fun π hπ _ => g.s₂ π hπ
  rw [𝒮.exitsD_close_spawn hI g]
  constructor
  · intro h
    obtain ⟨B₂, B₁, w₂, e₂, e₁, rfl⟩ :=
      (pExits_iff_seq hI hW hJ hL hd ht hu hw g.s₂ g.s₁ hD).1 h.swap
    exact e₂.bind hk e₁
  · intro h
    obtain ⟨B₂, u', w₂, B₁, e₂, hin, rfl⟩ := h.of_bind hI t rfl g.s₁ g.sw
    exact (PExits.of_seq e₂ hin).swap

theorem proof_diverges_close_spawn_seq (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R Y → W → Prop}
    {L : Tree S.R PUnit.{u + 1} → W → Prop} (hJ : M.PersInv J) (hL : M.LocalInv L)
    (hnb : M.Unblocked L) {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}} {d : Tree S.R Y}
    {w h₁ h₂ u r₁ : W} (hd : J d h₁) (ht : L t h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (g : Known D t d w) :
    M.Diverges (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w ↔
      M.Diverges (t.bind fun _ => d) w := by
  have hk : FunSupports (↑D : Set 𝔸) fun _ : PUnit.{u + 1} => d := fun π hπ _ => g.s₂ π hπ
  have hss : Supports (↑D : Set 𝔸) (t.bind fun _ => d) := fun π hπ => by
    rw [Tree.smul_bind, g.s₁ π hπ]
    congr 1
    funext _
    exact g.s₂ π hπ
  rw [𝒮.diverges_close_spawn hE hI g]
  constructor
  · intro h
    exact h.swap.seq_of hE hI hW hJ hL hnb hk (fun _ _ h => h) hd ht hu hw g.s₂ g.s₁ g.sw
  · intro h
    exact ((h.divD hE hI hss D).pDiv_of_seq_of hI (fun _ _ _ _ _ h => h) g.s₂ g.s₁ g.sw).swap

theorem proof_out_close_spawn_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R Y → W → Prop} {L : Tree S.R PUnit.{u + 1} → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}}
    {d : Tree S.R Y} {w h₁ h₂ u r₁ : W} (hd : J d h₁) (ht : L t h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (g : Known D t d w) :
    M.out (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w = M.out (t.bind fun _ => d) w := by
  obtain ⟨g', hg', hgw⟩ := join_swap hu hw
  have hf₁ : ¬ M.Faults (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w :=
    𝒮.not_faults_close_spawn hE hI g fun e₁ e₂ w' hr =>
      hr.safe hL.persInv hJ ht hd hg' hgw
  have hf₂ : ¬ M.Faults (t.bind fun _ => d) w := by
    intro hf
    rcases Halts.of_bind hE (fun π a w h => hE.fault π a w h) g.s₁
        ((faults_iff_halts M _ _).1 hf) ∅ with h | ⟨B₂, y, w₂, e₂, -, hin⟩
    · exact hL.persInv.not_faults ht hgw ((faults_iff_halts M _ _).2 h)
    · obtain ⟨h₂', hj₂⟩ := hL.exits_frame e₂ ht hgw
      obtain ⟨r, -, hjr⟩ := join_swap hg' hj₂
      exact hJ.not_faults hd hjr ((faults_iff_halts M _ _).2 hin)
  rw [out_eq_iff]
  refine ⟨⟨fun h => (hf₁ h).elim, fun h => (hf₂ h).elim⟩, fun _ => ⟨fun o => ⟨?_, ?_⟩,
    𝒮.proof_diverges_close_spawn_seq hE hI hW hJ hL hnb hd ht hu hw g⟩⟩
  · rintro ⟨B, z, w', hex, rfl⟩
    obtain ⟨B₁, y, w₁, hD, heq⟩ := hex.exitsD hE D
    exact ⟨B₁, y, w₁, ((𝒮.proof_exitsD_close_spawn_seq hI hW hJ hL hd ht hu hw g).1 hD).exits, heq⟩
  · rintro ⟨B, z, w', hex, rfl⟩
    obtain ⟨B₁, y, w₁, hD, heq⟩ := hex.exitsD hE D
    exact ⟨B₁, y, w₁, ((𝒮.proof_exitsD_close_spawn_seq hI hW hJ hL hd ht hu hw g).2 hD).exits, heq⟩

end Sched

end Machine

end SSA
