module

public import Silmaril.Logic.Isabelle.Dialect.Defs

@[expose] public section

/-! # Changing dialect and vocabulary in a Pure proof tree -/

namespace Silmaril.Logic.Isabelle.Dialect

open CategoryTheory Institution Derivation
open Institution.Metatheory (HolSig)

variable {A B C : Axioms} {S T U : HolSig}
variable {P : Set (Pure.Sentence S)} {Q : Set (Pure.Sentence T)} {R : Set (Pure.Sentence U)}
variable {Γ : List HOLLight.Ty} {H : List Pure.Formula} {p : Pure.Formula}

/-- Transport both kinds of global leaf. This also works below binders and
local assumptions. Taking Q to be the image of P gives the π translation. -/
def mapProof (h : A ≤ B) (k : S ≤ T) (b : Set.MapsTo (Pure.Sentence.map k) P Q)
    (d : Proof (A.obj S) P Γ H p) : Proof (B.obj T) Q Γ H p :=
  d.bind k (fun φ hx => .extra (φ.map k) (B.map (homOfLE k) (h S hx)))
    (fun φ hx => .premise (φ.map k) (b hx))

theorem mapProof_id (d : Proof (A.obj S) P Γ H p) :
    mapProof (le_refl A) (le_refl S) (fun _ hx => hx) d = d :=
  d.bind_id

theorem mapProof_comp (h : A ≤ B) (h' : B ≤ C) (k : S ≤ T) (k' : T ≤ U)
    (b : Set.MapsTo (Pure.Sentence.map k) P Q) (c : Set.MapsTo (Pure.Sentence.map k') Q R)
    (d : Proof (A.obj S) P Γ H p) :
    mapProof h' k' c (mapProof h k b d) =
      mapProof (h.trans h') (k.trans k') (fun _ hx => c (b hx)) d :=
  d.bind_bind k k' _ _ _ _

theorem mapProof_family (h : A ≤ B) (d : Proof (A.obj S) P Γ H p) :
    mapProof h (le_refl S) (fun _ hx => hx) d =
      (proofFamily.map (homOfLE h)).map ⟨S, P, Γ, H⟩ p d := rfl

end Silmaril.Logic.Isabelle.Dialect
