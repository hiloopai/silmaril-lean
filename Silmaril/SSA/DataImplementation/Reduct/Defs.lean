module

public import Silmaril.SSA.DataImplementation.Ghosts.Thms

/-! # The action machine for a sequential implementation with data images
Neel Krishnaswami, *ssa-v2*, theory §7.2. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Ref.DataImplementation

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}

/-- Evaluate an instruction in the target, without passing the contract ghost. -/
noncomputable def Call.tree : {A B : T.Ty} → Call J A B → J.ty A → J.T (J.ty B)
  | _, _, .keep f, x => J.act f x
  | _, _, .code t, x => t.den ((), x)

/-- Convert the argument into its image and decode each possible return. -/
noncomputable def implementation {b : S.Base → Type}
    (d : ∀ X, J.ty (F.base X) ≃ b X) (C : Calls F J) : Code (actSigOf S b) J.sig
  | ⟨f, a⟩ => recode (decode (F := F) d (S.etrg f))
      ((C f).tree ((decode (F := F) d (S.esrc f)).symm a))

namespace Values

variable (V : Values F I J) (C : Calls F J)

noncomputable abbrev code := implementation V.base C

/-- Collapse ordinary actions only. A fault, divergence or absence of
exits makes the step fault. Successful steps retain all restricted exits. -/
noncomputable abbrev machine := pull J.M (V.code C)

/-- The substitution on *all* tree nodes, including ghosts. -/
noncomputable def fullCode : Code I.sig J.sig
  | ⟨.inl f, a⟩ => V.code C ⟨f, a⟩
  | ⟨.inr k, p⟩ => V.ghostCode k p

end Values
end SSA.Ref.DataImplementation
