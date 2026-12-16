module

public import Silmaril.SSA.Refinement.RunValidity.Bridge.Source
public import Silmaril.SSA.Refinement.RunValidity.Institution

/-! Direct and institutional contracts with **Neel Krishnaswami**'s
live stop test. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Refinement.RunValidity.Bridge

open Nom Ref Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {W : Type} [NomSepAlg A W]

section Native

variable {G N X F : Type} [Nominal A X] [Nominal A F] {R : ActSig}
  [∀ k, Nominal A (R.Arg k)] [∀ k, Nominal A (R.Ret k)]
  (M : Machine A R W) (sem : F → Set (Part A W F)) (known : G → Finset A)
  (eval : N → G → Tree (thrSigF A F R).R X)

/-- The same assertion, obligation-token projection and program, with
the source interpretation of each partial contract. -/
def liveMeaning : Native.Meaning G (LPart A W F) X N :=
  fun g t P Q => ∀ a ∈ P, ∀ D, known g ⊆ D → supp a.1 ⊆ D →
    Pool.ValidRuns M sem (fun _ => {y | ∃ O, (y.2, a.2.set O) ∈ Q y.1})
      (fun _ => ∅) D (eval t g) a.1

/-- Equality of meanings gives equality at every link and sentence. -/
theorem meaning_eq : liveMeaning M sem known eval = meaning M sem known eval := by
  unfold liveMeaning meaning
  simp only [fixed_iff]

end Native

variable {S : Sig} {I : ModelD16 A S W} {T : ThrModelD16 I} {Γ : Ctx S}
  {ξ : Comp Γ} {l k : S.LTy}

/-- Read the indexed calculus in the source predicate. -/
def livePart (T : ThrModelD16 I) : Ref.SafeRel T where
  Rs := LPart A W T.Fml
  er := id
  Kn D q := supp q.1 ⊆ D
  safe Post D c q := Pool.ValidRuns I.Mt T.sem (fun _ => postP Post q.2) (fun _ => ∅) D c q.1

/-- Equality of relations transports all established laws of runPart. -/
theorem part_eq : livePart T = runPart T := by
  unfold livePart runPart
  simp only [fixed_iff]

theorem region_iff {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    (livePart T).ValidReg L r P ↔ Institution.Region L r P := by
  rw [part_eq]
  exact Institution.region_iff.symm

theorem label_iff {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k} :
    (livePart T).ValidLab L t K ↔ Institution.Label L t K := by
  rw [part_eq]
  exact Institution.label_iff.symm

end SSA.Refinement.RunValidity.Bridge
