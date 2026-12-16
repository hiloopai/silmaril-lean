module

public import Silmaril.SSA.DataImplementation.Results.Thms
public import Silmaril.SSA.DataImplementation.Syntax.Thms

/-! # Reindexing the witness of a primitive ghost step -/

@[expose] public section

namespace SSA.Ref.DataImplementation

open Nom

/-- A family has the same free names after a bijective, equivariant
change of witness. This matters for the binders of all three ghost steps. -/
def family {𝔸 W X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 W]
    (e : X ≃ Y) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x)
    (P : Fam 𝔸 Y W) : Fam 𝔸 X W where
  sat x := P.sat (e x)
  fs := P.fs.imp fun _ h π k x => (h π k (e x)).trans (congrArg P.sat (he π x).symm)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} (V : Values F I J)

abbrev Values.fam (A : S.Ty) (P : Fam 𝔸 (I.ty A) W) : Fam 𝔸 (J.ty (F.ty A)) W :=
  family (V.ty A) (V.ty_smul A) P

theorem Values.fam_assn {A Γ} (P : Assn I (A :: Γ)) (γ : J.env (F.ctx Γ)) :
    V.fam A (P.fam (V.env Γ γ)) = (V.assn P).fam γ := rfl

/-- Keep the ghost primitive. Its argument and reply use the translated
sort. The name returned by new is already shared. -/
noncomputable def Values.ghostCode : (k : GKind S.Ty) →
    GKind.Arg 𝔸 I.ty W k → J.T (GKind.Ret 𝔸 I.ty k)
  | .inhale A, P => recode (V.ty A) (J.inhale (F.ty A) (V.fam A P))
  | .exhale A, P => recode (V.ty A) (J.exhale (F.ty A) (V.fam A P))
  | .observe A, P => recode (V.ty A) (J.observe (F.ty A) (V.fam A P))
  | .new, _ => J.new

end SSA.Ref.DataImplementation
