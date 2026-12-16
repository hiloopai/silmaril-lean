module

public import Silmaril.SSA.RefillCalculus.Core.Thms
public import Silmaril.SSA.AddressSimulation.Validity.Thms

/-! Consequences of the vacated-space rule for M9. The premise and
typings can all be proofs in Neel Krishnaswami's original calculus. -/

public section

namespace SSA.RefillCalculus.Proofs

open Nom SepAlg Ref BaseStructure ResetSimulation AddressSimulation Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W)
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)

include he hi h1 h2 g hq in
/-- Every precise part supplies its own room. No primitive or
global availability hypothesis is needed. -/
theorem removal_absorbs :
    Der (extend Sg) E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) := by
  let r : RTm I (A :: Γ) (.arr A) .reg := .app .stoup (.var .z)
  have d : TypReg (rest P).wk (take Q r) (P.star Q) := by
    rintro ⟨γ, x⟩
    exact (absorption_valid P Q he hi h1 h2 hq).2.1.typ γ x
  have pre : (P.star Q).Entails (Q.star .top) :=
    fun _ _ ⟨p, q, _, h, j⟩ => ⟨q, p, h, Set.mem_univ _, join_comm j⟩
  have room : Q.Room (Q.wk (A := .unit)) := fun _ z hz _ v j => ⟨.unit, z, hz, v, j⟩
  have e := derive (E := E) (Sg := Sg) (.vacated Q Q Q r pre hq hq (fun _ _ h => h) room) d
  rw [← havoc_eq] at e
  exact absorb_of_jump g hq e

variable {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))} {s : RTm I Γ l (.lab k)}

include he hi h1 h2 g hq in
/-- Repair of the base derivability claim for typed endpoints. The
conclusion is in the validated extension. All premises use the original
signature. No determinism or progress test on either loop is needed. -/
theorem fix_ignores
    (det : (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)).det)
    (hs : Der Sg E (.lab .part L s K))
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hb' : Der Sg E (.lab .part (.prod K (inv P Q)) (hv Q (onBack Q t)) (inv P Q)))
    (hr : Der Sg E (.lab .part L (hv Q (.fix s t)) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der (extend Sg) E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) := by
  exact fix_endpoints g hq det (removal_absorbs he hi h1 h2 g hq)
    (lift hs) (lift ht) (lift hb) (lift hb') (lift hr) (lift eq)

end SSA.RefillCalculus.Proofs
