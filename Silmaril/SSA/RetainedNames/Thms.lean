module

public import Silmaril.SSA.RetainedNames.Pool
import Silmaril.Proofs.SSA.RetainedNames.Interleave

/-! # The scheduled parallel rule for known names -/

@[expose] public section

namespace Silmaril.SSA.RetainedNames

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

variable {M : Machine 𝔸 S W} {L : Context 𝔸 El W}

/-- A closed assertion may protect heaps with names outside its own support. -/
theorem locks_closed (hf : ∀ (π : FinPerm 𝔸) i, π • L.family i = L.family i) :
    (locks M L).Closed :=
  Proofs.locks_closed hf

variable [DecidableEq ι]

/-- Keep the original non-lock scheduling action. -/
noncomputable def scheduler (L : Context 𝔸 El W) (σ : M.Sched) : (shared M L).Sched :=
  let sched : (untracked M L).Sched :=
    { ch := ⟨.inl σ.ch.kind, σ.ch.arg⟩
      l := σ.l
      r := σ.r
      ne := σ.ne
      fix_ch := fun π =>
        congrArg (fun a : S.Act => ActSig.Act.mk (S := knownSig 𝔸 S El W) (.inl a.kind) a.arg)
          (σ.fix_ch π)
      fix_res := σ.fix_res
      step_eq := σ.step_eq }
  sched.lock (locks M L) rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- With fixed replies, changing the assertions changes no shared step. -/
theorem shared_step_eq {L' : Context 𝔸 El W} (h : L.reply = L'.reply)
    (a : (knownSig 𝔸 S El W).Act) (w : W × Free ι) :
    (shared M L).step a w = (shared M L').step a w :=
  Proofs.shared_step_eq h a w

/-- The shared dynamics are equivariant even when a guard mentions a fixed name. -/
theorem shared_equivariant (hE : M.Equivariant) : (shared M L).Equivariant :=
  Proofs.shared_equivariant hE

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A common support for the guards also supports the shared invariant. -/
theorem invariant_support {sL : Finset 𝔸} (hf : ∀ i, Supports (↑sL : Set 𝔸) (L.family i)) :
    Supports (↑sL : Set 𝔸) (LockInv (locks M L)) :=
  Proofs.invariant_support hf

/-- The shared machine invents no names, even if the untracked local reading does. -/
theorem shared_noInvent (hi : M.NoInvent) : (shared M L).NoInvent :=
  Proofs.shared_noInvent hi

variable {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
  {c₁ : Tree (knownSig 𝔸 S El W).R X} {c₂ : Tree (knownSig 𝔸 S El W).R Y}
  {s₁ s₂ sQ₁ sQ₂ : Finset 𝔸}

/-- The scheduled rule also works with a common finite support for the assertions.
In particular a lock may guard a list rooted at a fixed address. -/
theorem inter_triple_supported {sL : Finset 𝔸} (𝒮 : (shared M L).Sched)
    (hE : M.Equivariant) (hi : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hf : ∀ i, Supports (↑sL : Set 𝔸) (L.family i))
    (a₁ : Acts (Allowed M L) c₁) (a₂ : Acts (Allowed M L) c₂)
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (t₁ : (M.withKnown El).Triple c₁ (kn P₁) (knPost Q₁))
    (t₂ : (M.withKnown El).Triple c₂ (kn P₂) (knPost Q₂))
    (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) :
    (shared M L).Triple (𝒮.inter c₁ c₂) (star (up ι (star P₁ P₂)) (LockInv (locks M L)))
      (starPost (upPost ι (parPost 𝔸 Q₁ Q₂)) (LockInv (locks M L))) :=
  Proofs.inter_triple_supported 𝒮 hE hi hW hf a₁ a₂ hs₁ hs₂ t₁ t₂ hQ₁ hQ₂

/-- The §8.4 parallel triple with the §8.8 local hypotheses. All outcomes of the
scheduled interleaving are accounted for up to nominal equality. No termination or
fairness requirement is imposed. -/
theorem inter_triple (𝒮 : (shared M L).Sched) (hE : M.Equivariant) (hi : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hf : ∀ (π : FinPerm 𝔸) i, π • L.family i = L.family i)
    (a₁ : Acts (Allowed M L) c₁) (a₂ : Acts (Allowed M L) c₂)
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (t₁ : (M.withKnown El).Triple c₁ (kn P₁) (knPost Q₁))
    (t₂ : (M.withKnown El).Triple c₂ (kn P₂) (knPost Q₂))
    (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) :
    (shared M L).Triple (𝒮.inter c₁ c₂) (star (up ι (star P₁ P₂)) (LockInv (locks M L)))
      (starPost (upPost ι (parPost 𝔸 Q₁ Q₂)) (LockInv (locks M L))) :=
  inter_triple_supported (sL := ∅) 𝒮 hE hi hW (fun i π _ => hf π i)
    a₁ a₂ hs₁ hs₂ t₁ t₂ hQ₁ hQ₂

end Silmaril.SSA.RetainedNames
