module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostMach.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.RelabelSound.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolWeak.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostMach.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

section GhostMach

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ S₁ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Ret k)] [∀ k, Nominal 𝔸 (S₁.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]

section Map

variable {S₂ : ActSig.{0}} [∀ k, Nominal 𝔸 (S₁.Arg k)] [∀ k, Nominal 𝔸 (S₂.Arg k)]
  [∀ k, Nominal 𝔸 (S₂.Ret k)]

/-- A set of outcomes read through a map that is the identity. -/
private theorem map_image_eq {α : Type} {F : α → α} {T T' : Option (Set α)} (hT : T = T')
    (hF : ∀ o, F o = o) : T.map (fun O => F '' O) = T' := by
  subst hT
  cases T with
  | none => rfl
  | some O =>
    refine congrArg some (Set.ext fun o => ⟨?_, fun ho => ⟨o, ho, hF o⟩⟩)
    rintro ⟨o', ho', rfl⟩
    rw [hF]
    exact ho'

end Map

section AnyErase

theorem proof_ghostMach_viewGrows (hW1 : NomSepAlg.W1 𝔸 W) {MR : Machine 𝔸 (S₁.withView 𝔸) Mem}
    (hMR : ViewGrows MR) (erase : Mem → W) (M₀ : Machine 𝔸 S₀ W) :
    ViewGrows (ghostMach El MR erase M₀) := fun k v V m B b V' m' h => by
  rcases k with k | γ
  · exact hMR k v V m B b V' m' h
  · exact ((ghostMach_actStep_ghost hW1 MR erase M₀).1 h).2.1.ge

end AnyErase

end GhostMach

end RAV

end SSA
