module

public import Silmaril.SSA.Refinement.RunValidity.Direct
public import Silmaril.SSA.SeparationInstitution.Concurrent.Correspondence

/-! Partial run contracts in the separation institution, for both the
indexed and the original calculus of **Neel Krishnaswami**. See
`NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Refinement.RunValidity

open Nom Ref Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {W : Type} [NomSepAlg A W]

/-- Interpret the same precondition, program name and exit assertions as
the native safety contract. A returned part must admit a final lockset. -/
def meaning {G N X F : Type} [Nominal A X] [Nominal A F] {R : ActSig}
    [∀ k, Nominal A (R.Arg k)] [∀ k, Nominal A (R.Ret k)]
    (M : Machine A R W) (sem : F → Set (Part A W F)) (known : G → Finset A)
    (eval : N → G → Tree (thrSigF A F R).R X) : Native.Meaning G (LPart A W F) X N :=
  fun g t P Q => ∀ a ∈ P, ∀ D, known g ⊆ D → supp a.1 ⊆ D →
    ValidRuns M sem (fun _ => {y | ∃ O, (y.2, a.2.set O) ∈ Q y.1})
      (fun _ => ∅) D (eval t g) a.1

variable {S : Sig} {Γ : Ctx S} {l k : S.LTy}

namespace Institution

variable {I : ModelD16 A S W} {T : ThrModelD16 I} {ξ : Comp Γ}

def regions : Native.Meaning (I.env Γ) (LPart A W T.Fml) (I.lab l) (CTm9BA T Γ ξ l .reg) :=
  meaning I.Mt T.sem (fun γ => supp γ) (fun r γ => r.den γ)

def labels : Native.Meaning (I.env Γ × I.lab k) (LPart A W T.Fml) (I.lab l)
    (CTm9BA T Γ ξ l (.lab k)) :=
  meaning I.Mt T.sem (fun g => supp g.1 ∪ supp g.2) (fun t g => t.den g.1 g.2)

def Region (L : LTyRD16 T.parts Γ l) (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) : Prop :=
  Native.Valid regions (Native.contract P.sat r L.at)

def Label (L : LTyRD16 T.parts Γ l) (t : CTm9BA T Γ ξ l (.lab k))
    (K : LTyRD16 T.parts Γ k) : Prop :=
  Native.Valid labels (Native.contract (fun g => K.at g.1 g.2) t (fun g => L.at g.1))

theorem region_iff {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    Region L r P ↔ RunValidity.Region L r P :=
  Native.contract_iff _ _ _ _

theorem label_iff {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)}
    {K : LTyRD16 T.parts Γ k} : Label L t K ↔ RunValidity.Label L t K :=
  (Native.contract_iff _ _ _ _).trans ⟨fun h γ e => h (γ, e), fun h g => h g.1 g.2⟩

end Institution

namespace Original

variable {I : Ref.Model A S W} {T : ThrModel I}

def regions : Native.Meaning (I.env Γ) (Concurrent.Owned T) (I.lab l) (CTm T Γ l .reg) :=
  meaning I.Mt T.sem (fun γ => supp γ) (fun r γ => r.den γ)

def labels : Native.Meaning (I.env Γ × I.lab k) (Concurrent.Owned T) (I.lab l)
    (CTm T Γ l (.lab k)) :=
  meaning I.Mt T.sem (fun g => supp g.1 ∪ supp g.2) (fun t g => t.den g.1 g.2)

variable {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ}
  {t : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}

/-- Existing institutional region proofs use the original release clause.
The new contract uses the very same sentence. -/
theorem region (h : Concurrent.Region .part L r P) :
    Native.Valid regions (Native.contract P.sat r L.at) :=
  (Native.contract_iff ..).mpr (fun γ q hq D hd hk =>
    of_original (Concurrent.region_part.mp h γ q hq D hd hk))

theorem label (h : Concurrent.Label .part L t K) :
    Native.Valid labels (Native.contract (fun g => K.at g.1 g.2) t (fun g => L.at g.1)) :=
  (Native.contract_iff ..).mpr (fun g q hq D hd hk =>
    of_original (Concurrent.label_part.mp h g.1 g.2 q hq D hd hk))

end Original
end SSA.Refinement.RunValidity
