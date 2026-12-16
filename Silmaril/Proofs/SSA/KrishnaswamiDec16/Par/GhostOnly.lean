module

public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostOnly.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostOnly.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S₀.Ret k)] in
theorem TStepD16.proof_smul {a : (ghostSig 𝔸 S₀ El W).Act} (h : TStepD16 𝔸 S₀ El W a) (π : FinPerm 𝔸) :
    TStepD16 𝔸 S₀ El W (π • a) := by
  obtain ⟨k, v⟩ := a
  rcases k with k | (s | s | s | _)
  · trivial
  · exact h.elim
  · exact h.elim
  · exact Fam.Functional.smul (𝓟 := (v : Fam 𝔸 (El s) W)) h π
  · exact h.elim

theorem TStepD16.proof_gLocal (hL : ∀ a, M₀.LocalAct a) {a : (ghostSig 𝔸 S₀ El W).Act}
    (h : TStepD16 𝔸 S₀ El W a) : GLocal El M₀ a := by
  obtain ⟨k, v⟩ := a
  rcases k with k | (s | s | s | _)
  · exact GLocal.base ⟨k, v⟩ (hL ⟨k, v⟩)
  · exact h.elim
  · exact h.elim
  · exact GLocal.observe v h
  · exact h.elim

theorem TStepD16.proof_localAct (hL : ∀ a, M₀.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W)
    {a : (ghostSig 𝔸 S₀ El W).Act} (h : TStepD16 𝔸 S₀ El W a) : (M₀.withGhost El).LocalAct a :=
  (h.proof_gLocal hL).localAct hW1

theorem proof_withGhostT_localAct (hL : ∀ a, M₀.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W)
    (a : (ghostSig 𝔸 S₀ El W).Act) : (M₀.withGhostTD16 El).LocalAct a :=
  only_localAct (fun _ h => h.proof_localAct hL hW1) a

variable {X : Type u} [Nominal 𝔸 X] in
theorem proof_withGhostT_localInv (hL : ∀ a, M₀.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhostTD16 El).LocalInv (fun (c : Tree (ghostSig 𝔸 S₀ El W).R X) (h : W) =>
      ¬ (M₀.withGhostTD16 El).Faults c h) := by
  have acts : ∀ c : Tree (ghostSig 𝔸 S₀ El W).R X,
      Acts (fun _ : (ghostSig 𝔸 S₀ El W).Act => True) c := fun _ =>
    ⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩
  have h := localInv_acts (M := M₀.withGhostTD16 El) (X := X) hW1
    (𝒜 := fun _ => True) fun a _ => proof_withGhostT_localAct hL hW1 a
  exact
    { frame := fun hc hj hs => by
        obtain ⟨h', hj', -, hnf⟩ := h.frame ⟨acts _, hc⟩ hj hs
        exact ⟨h', hj', hnf⟩
      move := fun hc => h.move ⟨acts _, hc⟩
      safe := fun hc => h.safe ⟨acts _, hc⟩ }

end Machine

end SSA
