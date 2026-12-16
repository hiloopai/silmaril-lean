module

public import Silmaril.SSA.SignatureRestriction.Model.Defs

/-! The typed and full ghost machines commute with restriction. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

local notation "I₀" => reduct h I hf hl
local notation "f" => actions h I hf hl

theorem observable (A : s.Ty) (P : Fam 𝔸 ((I₀).ty A) W) :
    (I₀).Observable A P ↔ I.Observable (h.ty A) (family (tyEq h I.base A) P) := by
  let p := restriction h I hf hl
  have E : p.family A P = family (tyEq h I.base A) P := by
    apply Fam.ext
    funext x
    obtain ⟨y, rfl⟩ := (elem_bijective (tyEq (𝔸 := 𝔸) h I.base A)).2 x
    erw [family_sat, elem_inv]
    change P.sat (TyDen.ofMap h.base I.base A (elem (tyEq (𝔸 := 𝔸) h I.base A) y)) = P.sat y
    erw [tyElem, TyDen.ofMap_toMap]
  exact iff_of_eq (congrArg (I.Observable (h.ty A)) E)

theorem actionReplies : (f).RetBij := by
  rintro (k | (A | A | A | _))
  · exact replies (A := 𝔸) h I.base k
  · exact elem_bijective (tyEq h I.base A).symm
  · exact elem_bijective (tyEq h I.base A).symm
  · exact elem_bijective (tyEq h I.base A).symm
  · exact Function.bijective_id

private theorem mach_ext {S : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {L R : Machine 𝔸 S W} (e : L.step = R.step) : L = R := by cases L; cases R; cases e; rfl

private theorem same {X : Type} [Nominal 𝔸 X] (O : Option (Set (Res 𝔸 (X × W)))) :
    O = O.map (fun o => Res.map id (fun _ _ => rfl) '' o) := by
  have eq : Res.map (𝔸 := 𝔸) (id : X × W → X × W) (fun _ _ => rfl) = id :=
    funext fun o => Res.ind (motive := fun r => Res.map id (fun _ _ => rfl) r = r) (fun _ _ => rfl) o
  rw [eq]; cases O <;> simp

private theorem reindex {X Y : NomCat.{0,0} 𝔸} (e : X = Y) (P : Fam 𝔸 X W)
    (H : (Z : NomCat.{0,0} 𝔸) → Fam 𝔸 Z W → Option (Set (Res 𝔸 (Z × W)))) :
    H X P = (H Y (family e P)).map (fun o =>
      Res.map (fun x : Y × W => (elem e.symm x.1, x.2))
        (fun π x => Prod.ext (elem_smul e.symm π x.1) rfl) '' o) := by
  cases e
  exact same _

theorem fullMachine : (I₀).M = I.M.restrict f := by
  apply mach_ext
  funext a w
  rcases a with ⟨k | (A | A | A | _), v⟩
  · rfl
  · exact reindex (tyEq h I.base A) v (fun _ P => some (inhaleSet P w))
  · exact reindex (tyEq h I.base A) v (fun _ P => orFault (exhaleSet P w))
  · exact reindex (tyEq h I.base A) v (fun _ P => orFault (observeSet P w))
  · exact same (some (newSet w))

omit [Infinite 𝔸] in
private theorem functional {X Y : NomCat.{0,0} 𝔸} (e : X = Y) (P : Fam 𝔸 X W) :
    (family e P).Functional ↔ P.Functional := by cases e; rfl

private theorem guard (a : (I₀).sig.Act) :
    Machine.TStepD16 𝔸 _ _ W ((f).act a) ↔ Machine.TStepD16 𝔸 _ _ W a := by
  rcases a with ⟨k | (A | A | A | _), v⟩
  · rfl
  · rfl
  · rfl
  · exact functional (tyEq h I.base A) v
  · rfl

theorem threadMachine : (I₀).Mt = I.Mt.restrict f := by
  apply mach_ext
  funext a w
  have he := guard h I hf hl a
  unfold Designated.Ref.Model.Mt Machine.withGhostTD16
  rw [Machine.restrict_step]
  by_cases ha : Machine.TStepD16 𝔸 _ _ W a
  · rw [Machine.only_step_of ha, Machine.only_step_of (he.mpr ha)]
    exact congrArg (fun M => M.step a w) (fullMachine h I hf hl)
  · rw [Machine.only_step_not ha, Machine.only_step_not (mt he.mp ha)]
    rfl

end SSA.SignatureRestriction.Proofs
