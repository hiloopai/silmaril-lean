module

public import Silmaril.Proofs.SSA.RecordObstruction.Route

/-! Duplicate the stoup, route to a projection, and cancel the duplication
before substituting either label. Neither given equation crosses a binder. -/

@[expose] public noncomputable section
namespace SSA.RecordObstruction.Proofs
open Ref Nom SepAlg BaseStructure BaseRuleRepair
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR I Γ l} {A : S.Ty} {P Q : Assn I (A :: Γ)}

abbrev entry (P : Assn I (A :: Γ)) : LTyR I Γ (.arr A) := .arr A P .none
abbrev inputs (P Q : Assn I (A :: Γ)) := (entry P).prod (entry Q)
abbrev dup : RTm I Γ (.arr A) (.lab (.prod (.arr A) (.arr A))) := .pair .stoup .stoup

def gate (P Q : Assn I (A :: Γ)) : RTm I Γ (.prod (.arr A) (.arr A)) (.lab (.arr A)) :=
  .lam (route P Q (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z)))

private theorem intro {r : RTm I (A :: Γ) l .reg} {ε : E.E (A :: Γ)}
    (h : Der Sg E (.reg .part L.wk r P ε)) :
    Der Sg E (.lab .part L (.lam r) (entry P)) :=
  .subLab (.lam h) (.arr (fun _ _ x => x) (Fx.le_none _))

private theorem jump {v : RTm I (A :: Γ) l (.lab (.arr A))}
    (d : Der Sg E (.lab .part (L.wk (A := A)) v (entry P).wk)) :
    Der Sg E (.reg .part L.wk (.app v (.var .z)) P E.inhale) := by
  refine .conseq (.app d (.var .z) ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩) ?_
  rintro ⟨γ, a⟩ w h
  change w ∈ P.sat (γ, I.val (.var .z) (γ, a))
  rwa [Model.val_var]

private theorem jump_eq {v u : RTm I (A :: Γ) l (.lab (.arr A))}
    (d : Der Sg E (.eqLab (L.wk (A := A)) v u (entry P).wk)) :
    Der Sg E (.eqReg L.wk (.app v (.var .z)) (.app u (.var .z)) P) := by
  refine .conseqEq (.congApp d (fun _ => rfl)) ?_
  rintro ⟨γ, a⟩ w h
  change w ∈ P.sat (γ, I.val (.var .z) (γ, a))
  rwa [Model.val_var]

variable (g : EffectSubst E) (hf : ∀ γ, ((tags P Q).fam γ).Functional)
include g hf

theorem gate_type :
    Der Sg E (.lab .part (inputs P Q) (gate P Q) (entry (P.or Q))) := by
  let h := Der.stoup (𝓔 := E) (Sg := Sg) (m := .part) (L := (inputs P Q).wk (A := A))
  exact intro (routes g (jump (L := inputs P Q) h.fst) (jump (L := inputs P Q) h.snd) hf).1

omit g hf in
theorem copy_type :
    Der Sg E (.lab .part (entry (P.or Q)) dup (inputs P Q)) :=
  .pair (.subLab .stoup (.arr (fun _ _ p => .inl p) (Fx.le_refl _)))
    (.subLab .stoup (.arr (fun _ _ q => .inr q) (Fx.le_refl _)))

theorem gate_copy :
    Der Sg E (.eqLab (entry (P.or Q)) (.slet dup (gate P Q)) .stoup (entry (P.or Q))) := by
  let K := entry (P.or Q)
  let v := Der.stoup (𝓔 := E) (Sg := Sg) (m := .part) (L := K.wk (A := A))
  have l := jump (L := K) (Der.pair v v).fst
  have r := jump (L := K) (Der.pair v v).snd
  obtain ⟨d, a, b⟩ := routes g (l.conseq fun _ _ p => .inl p) (r.conseq fun _ _ q => .inr q) hf
  have e := jump_eq (L := K) (Der.andBeta1 (Der.pair v v).fst v)
  have f := jump_eq (L := K) (Der.andBeta2 (Der.pair v v).snd v)
  have h := (a.transReg (e.conseqEq fun _ _ p => .inl p)).orEq (b.transReg (f.conseqEq fun _ _ q => .inr q))
  have t := intro (L := K) d
  have id := intro (L := K) (jump (L := K) v)
  have eq := Der.congLam (φ := Fx.none) (L := K) h
  have cut := Der.sletLab (copy_type (Sg := Sg) (E := E) (P := P) (Q := Q)) (gate_type g hf)
  exact (Der.stoupBetaLab cut t).transLab (eq.transLab (Der.arrEta id .stoup))

variable {t u : RTm I Γ l (.lab (.arr A))}

theorem collapse (d : Der Sg E (.lab .part L t (entry P))) (e : Der Sg E (.lab .part L t (entry Q))) :
    Der Sg E (.eqLab L (.slet (.pair t t) (gate P Q)) t (entry (P.or Q))) := by
  have k : Der Sg E (.lab .part L t (entry (P.or Q))) :=
    .subLab (.meet d e) (.arr (fun _ _ h => h) (Fx.le_none _))
  have h := gate_type (Sg := Sg) g hf
  have a := Der.sletLab k (Der.sletLab copy_type h)
  have b := Der.sletLab (Der.pair d e) h
  have f := Der.stoupBetaLab a b
  have c := Der.congSletLab k.reflLab (gate_copy g hf)
  exact f.symmLab.transLab (c.transLab (Der.stoupBetaLab (.sletLab k .stoup) k))

theorem paste (d : TypedEquation Sg E L t u (entry P)) (e : TypedEquation Sg E L t u (entry Q)) :
    Der Sg E (.eqLab L t u (entry (P.or Q))) := by
  have b := Der.congSletLab (Der.congPair d.equation e.equation) (gate_type g hf).reflLab
  exact (collapse g hf d.left e.left).symmLab.transLab (b.transLab (collapse g hf d.right e.right))

end SSA.RecordObstruction.Proofs
