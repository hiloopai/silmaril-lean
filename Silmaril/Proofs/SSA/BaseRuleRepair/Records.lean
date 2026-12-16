module

public import Silmaril.SSA.BaseRuleRepair.Records.Defs

/-!
# Meet and existential equations at record entries

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.1, 4.11 and proof §1.9.
The induction on the record and witness exchange adapt `RuleCorrespondence.Records`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Ref Nom BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k j : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A : S.Ty} {B : LTyR I (A :: Γ) k}

private theorem first {B : LTyR I Γ j} {v w : RTm I Γ l (.lab (.prod k j))}
    (d : TypedEquation Sg E L v w (.prod M B)) :
    TypedEquation Sg E L (.fst v) (.fst w) M :=
  ⟨d.left.fst, d.right.fst, d.equation.congFst⟩

private theorem second {B : LTyR I Γ j} {v w : RTm I Γ l (.lab (.prod k j))}
    (d : TypedEquation Sg E L v w (.prod M B)) :
    TypedEquation Sg E L (.snd v) (.snd w) B :=
  ⟨d.left.snd, d.right.snd, d.equation.congSnd⟩

private theorem pair_ext {B : LTyR I Γ j} {v w : RTm I Γ l (.lab (.prod k j))}
    (hv : Der Sg E (.lab .part L v ((M.prod B).set .none)))
    (hw : Der Sg E (.lab .part L w ((M.prod B).set .none)))
    (a : Der Sg E (.eqLab L (.fst v) (.fst w) M))
    (b : Der Sg E (.eqLab L (.snd v) (.snd w) B)) : Der Sg E (.eqLab L v w (.prod M B)) := by
  have x := (Der.andEta (.pair hv.fst hv.snd) hv).effEqLab rfl ((M.prod B).set_set .none .none)
  have y := (Der.andEta (.pair hw.fst hw.snd) hw).effEqLab rfl ((M.prod B).set_set .none .none)
  exact x.symmLab.transLab ((Der.congPair a b).transLab y)

private theorem meet_set (M N : LTyR I Γ k) :
    (M.set .none).meet (N.set .none) = (M.meet N).set .none := by
  induction M <;> cases N <;> simp_all [LTyR.meet, LTyR.set, Fx.both, Fx.none]

private theorem hide_set (B : LTyR I (A :: Γ) k) : (B.set .none).ex = B.ex.set .none := by
  induction B <;> simp_all [LTyR.ex, LTyR.set]

private theorem jump_domain {C : S.Ty} (P : Assn I (C :: Γ)) :
    P.Entails ((P.map (fun γ : I.env (C :: C :: Γ) => (γ.1.1, γ.2))
      (fun _ _ => rfl)).subst (.var .z)) := by
  rintro ⟨γ, x⟩ y h
  change y ∈ P.sat (γ, I.val (.var .z) (γ, x))
  rwa [Model.val_var]

private theorem enter {C : S.Ty} {P : Assn I (C :: Γ)} {v : RTm I Γ l (.lab (.arr C))}
    (d : Der Sg E (.lab .part (L.wk (A := C)) v.wk (LTyR.arr C P Fx.none).wk)) :
    Der Sg E (.reg .part L.wk (.app v.wk (.var .z)) P E.inhale) :=
  .conseq (.app d (.var .z) ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩) (jump_domain P)

private theorem jump_entry {C : S.Ty} {P : Assn I (C :: Γ)} {φ : Fx}
    {v w : RTm I Γ l (.lab (.arr C))}
    (d : TypedEquation Sg E (L.wk (A := C)) v.wk w.wk (LTyR.arr C P φ).wk) :
    Der Sg E (.reg .part L.wk (.app v.wk (.var .z)) P E.inhale) ∧
    Der Sg E (.reg .part L.wk (.app w.wk (.var .z)) P E.inhale) ∧
    Der Sg E (.eqReg L.wk (.app v.wk (.var .z)) (.app w.wk (.var .z)) P) := by
  exact ⟨enter d.left, enter d.right, .conseqEq (.congApp d.equation (fun _ => rfl)) (jump_domain P)⟩

/-- Only the premise equations at the record's own argument binders
need to be transported. The result includes both endpoint typings. -/
theorem meet_entries (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N)
    (h : ∀ C ∈ arguments k, TypedEquation Sg E (L.wk (A := C)) t.wk u.wk M.wk)
    (h' : ∀ C ∈ arguments k, TypedEquation Sg E (L.wk (A := C)) t.wk u.wk N.wk) :
    TypedEquation Sg E L t u (M.meet N) := by
  have ht := Der.meet d.left e.left
  have hu := Der.meet d.right e.right
  rw [meet_set] at ht hu
  refine ⟨ht, hu, ?_⟩
  induction M with
  | top => cases N; exact d.equation
  | prod a b ih ik =>
    cases N with
    | prod x y =>
      apply pair_ext ht hu
      · exact ih (first d) (first e) (fun C z => first (h C (List.mem_append_left _ z)))
          (fun C z => first (h' C (List.mem_append_left _ z))) ht.fst hu.fst
      · exact ik (second d) (second e) (fun C z => second (h C (List.mem_append_right _ z)))
          (fun C z => second (h' C (List.mem_append_right _ z))) ht.snd hu.snd
  | arr C P φ =>
    cases N with
    | arr _ Q ψ =>
      obtain ⟨a, b, x⟩ := jump_entry (h C (by simp [arguments]))
      obtain ⟨c, f, y⟩ := jump_entry (h' C (by simp [arguments]))
      exact .effEqLab (arrow_ext ht hu (.or a c) (.or b f) (.orEq x y)) rfl rfl

-- Hide the witness at label level before typing a jump. This avoids
-- reindexing any effect in the existential rule for regions.
private theorem hide_call {C : S.Ty} {T : LTyR I (A :: Γ) (.arr C)} {v : RTm I Γ l (.lab (.arr C))}
    (z : Der Sg E (.lab .part (L.wk (A := C)).wk v.wk.wk
      ((T.substS (Subst.wk (A := C)).lift).set .none))) :
    Der Sg E (.lab .part (L.wk (A := C)) v.wk (T.ex.wk.set .none)) := by
  have a := Der.exLab z
  rw [hide_set, ← LTyR.substS_ex] at a
  rw [show Subst.wk (Γ := Γ) (A := C) = Subst.ofRen Ren.wk from rfl,
    LTyR.substS_ofRen, ← LTyR.wk_eq_ren] at a
  exact a

/-- Hide the witness, given the premise at each inserted argument binder.
The witness stays the newest variable. No effect-algebra law is required. -/
theorem hide_entries (d : TypedEquation Sg E L.wk t.wk u.wk B)
    (h : ∀ C ∈ arguments k, TypedEquation Sg E (L.wk (A := C)).wk t.wk.wk u.wk.wk
      (B.substS (Subst.wk (A := C)).lift)) :
    TypedEquation Sg E L t u B.ex := by
  have ht := Der.exLab d.left
  have hu := Der.exLab d.right
  rw [hide_set] at ht hu
  refine ⟨ht, hu, ?_⟩
  induction B with
  | top => exact (Der.topEta ht .top).transLab (Der.topEta hu .top).symmLab
  | prod a b ih ik =>
    apply pair_ext ht hu
    · exact ih (first d) (fun C z => first (h C (List.mem_append_left _ z))) ht.fst hu.fst
    · exact ik (second d) (fun C z => second (h C (List.mem_append_right _ z))) ht.snd hu.snd
  | arr C P φ =>
    let σ : Subst Γ (C :: Γ) := Subst.wk
    have z := h C (by simp [arguments])
    have l := hide_call z.left
    have r := hide_call z.right
    rw [LTyR.substS_arr] at z
    let R := P.map (fun δ : I.env (A :: C :: Γ) => ((δ.1.1, δ.2), δ.1.2)) (fun _ _ => rfl)
    have ent : R.Entails ((P.substS σ.lift.lift).subst (.var (.s .z))) := by
      rintro ⟨⟨γ, c⟩, a⟩ w hw
      change w ∈ P.sat (I.substEnv σ.lift.lift (((γ, c), a), I.val (.var (.s .z)) ((γ, c), a)))
      rw [Model.val_var, Model.substEnv_lift, Model.substEnv_lift, show σ = Subst.wk from rfl, Model.substEnv_wk]
      exact hw
    have eq := Der.conseqEq (.congApp (v := .var (.s .z)) z.equation (fun _ => rfl)) ent
    have x := enter (P := R.ex) l
    have y := enter (P := R.ex) r
    exact .effEqLab (arrow_ext ht hu x y (.exEq eq)) rfl rfl

/-- Hide the witness, given the premise at each inserted argument binder.
The substitution retains the witness as the newest variable. -/
theorem ex_entries (_g : EffectSubst E) (d : TypedEquation Sg E L.wk t.wk u.wk B)
    (h : ∀ C ∈ arguments k, TypedEquation Sg E (L.wk (A := C)).wk t.wk.wk u.wk.wk
      (B.substS (Subst.wk (A := C)).lift)) :
    TypedEquation Sg E L t u B.ex := by
  exact hide_entries d h

end SSA.BaseRuleRepair.Proofs
