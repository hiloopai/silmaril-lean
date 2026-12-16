module

public import Silmaril.SSA.BaseRuleRepair.Records.Defs
import Silmaril.Proofs.SSA.BaseRuleRepair.Records

/-!
# Meet and existential equations at record entries

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.1, 4.11 and proof §1.9.
The induction on the record and witness exchange adapt `RuleCorrespondence.Records`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair

open Ref Nom BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k j : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A : S.Ty} {B : LTyR I (A :: Γ) k}

/-- Only the premise equations at the record's own argument binders
need to be transported. The result includes both endpoint typings. -/
theorem meet_entries (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N)
    (h : ∀ C ∈ arguments k, TypedEquation Sg E (L.wk (A := C)) t.wk u.wk M.wk)
    (h' : ∀ C ∈ arguments k, TypedEquation Sg E (L.wk (A := C)) t.wk u.wk N.wk) :
    TypedEquation Sg E L t u (M.meet N) :=
  Proofs.meet_entries d e h h'

/-- Hide the witness, given the premise at each inserted argument binder.
The witness stays the newest variable. No effect-algebra law is required. -/
theorem hide_entries (d : TypedEquation Sg E L.wk t.wk u.wk B)
    (h : ∀ C ∈ arguments k, TypedEquation Sg E (L.wk (A := C)).wk t.wk.wk u.wk.wk
      (B.substS (Subst.wk (A := C)).lift)) :
    TypedEquation Sg E L t u B.ex :=
  Proofs.hide_entries d h

/-- Hide the witness, given the premise at each inserted argument binder.
The substitution retains the witness as the newest variable. -/
theorem ex_entries (g : EffectSubst E) (d : TypedEquation Sg E L.wk t.wk u.wk B)
    (h : ∀ C ∈ arguments k, TypedEquation Sg E (L.wk (A := C)).wk t.wk.wk u.wk.wk
      (B.substS (Subst.wk (A := C)).lift)) :
    TypedEquation Sg E L t u B.ex :=
  Proofs.ex_entries g d h

end SSA.BaseRuleRepair
