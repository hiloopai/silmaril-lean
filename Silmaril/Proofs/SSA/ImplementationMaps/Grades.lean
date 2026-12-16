module

public import Silmaril.SSA.ImplementationMaps.Grades.Defs

/-! Discharge the action attributes and interpret complete derivations in the reduct. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Machine Silmaril.SSA.SeparationInstitution

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {F : Syntax I} {E D : EffAlg I} {G : Effects F E D} {U V : Specs I}
  (keep : F.body I.sched.ch.kind = none)

private theorem attributes_of_bodies
    (hr : ∀ f, (F.body f).isSome → ∀ {Γ} (v : Tm S .pure Γ (S.esrc f)),
      E.pred .ro (E.act f v) → (reduct F keep).ReadOnly f)
    (hd : ∀ f, (F.body f).isSome → ∀ {Γ} (v : Tm S .pure Γ (S.esrc f)),
      E.pred .det (E.act f v) → (reduct F keep).Deterministic f) : Attributes keep E := by
  constructor
  · intro Γ f v h
    cases hb : F.body f with
    | none => exact fun x w O st => E.ro_act f v h x w O ((retained_some keep hb).mp st).1
    | some _ => exact hr f (by simp [hb]) v h
  · intro Γ f v h
    cases hb : F.body f with
    | none => exact fun x w O st => E.det_act f v h x w O ((retained_some keep hb).mp st).1
    | some _ => exact hd f (by simp [hb]) v h

theorem typed_attributes (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (cover : ∀ f, (F.body f).isSome → Covers F keep U f)
    (openInput : ∀ f, (F.body f).isSome → ∀ {Γ} (v : Tm S .pure Γ (S.esrc f)) π, π ≠ .nb →
      E.pred π (E.act f v) → E.pred π (E.act f (input U f))) : Attributes keep E := by
  apply attributes_of_bodies
  · intro f hb Γ v h
    exact typed_readOnly keep f H K m (cover f) (openInput f hb v .ro (by intro e; cases e) h)
  · intro f hb Γ v h
    exact typed_deterministic keep f H K m (cover f) (openInput f hb v .det (by intro e; cases e) h)

theorem computed_maps (E : EffAlg I) (h0 : Silmaril.SSA.SpawnLaws.Progress I)
    (pure : ∀ f t, F.body f = some t → ∃ p, t = returning p) :
    Progress F ∧ Unblocked F ∧ Attributes keep E := by
  refine ⟨?_, unblocked_of_noInhale h0 ?_, ?_⟩
  · rintro ⟨f, x⟩ w nf
    cases hb : F.body f with
    | none =>
      have eq : F.code ⟨f, x⟩ = I.act f x := by simp only [Syntax.code, hb]; rfl
      rw [eq] at nf
      obtain ⟨O, st⟩ := Option.ne_none_iff_exists'.mp (mt faults_op_iff.mpr nf)
      have h := kept_step F (a := ⟨f, x⟩) hb st (h0 ⟨f, x⟩ w O st)
      exact (collapse_some.mp h).1
    | some t =>
      obtain ⟨p, rfl⟩ := pure f t hb
      exact (collapse_some.mp (computed_step keep p hb x w)).1
  · intro f t hb
    obtain ⟨_, rfl⟩ := pure f t hb
    trivial
  · have h f (hb : (F.body f).isSome) :
        (reduct F keep).ReadOnly f ∧ (reduct F keep).Deterministic f := by
      obtain ⟨t, eq⟩ := Option.isSome_iff_exists.mp hb
      obtain ⟨p, rfl⟩ := pure f t eq
      exact computed_attributes keep p eq
    exact attributes_of_bodies keep (fun f hb _ _ _ => (h f hb).1) (fun f hb _ _ _ => (h f hb).2)

theorem represented_iff (G : Effects F E D) (a : Attributes keep E)
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hp : Progress F) {j : Judg I E} (hj : SeqJudgement j) (hu : mode j = .tot → Unblocked F) :
    Native.Refined.Holds (represented keep G a j) ↔ Native.Refined.Holds (G.judgement j) := by
  rw [Native.Refined.holds_iff, Native.Refined.holds_iff]
  cases j with
  | reg m L r P ε => exact region_valid_iff keep he hi hw hp hu hj L P (D.fx (G.send ε))
  | lab m L t K => exact label_valid_iff keep he hi hw hp hu hj L K
  | eqReg L r s P => exact region_equation_iff keep he hi hw hp hj.1 hj.2 L P
  | eqLab L t u K => exact label_equation_iff keep he hi hw hp hj.1 hj.2 L K

theorem reflect_judgement (G : Effects F E D) (a : Attributes keep E)
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hp : Progress F) {j : Judg I E} (hj : SeqJudgement j) (h : Native.Refined.Holds (G.judgement j)) :
    Native.Refined.Holds (represented keep G a j) := by
  rw [Native.Refined.holds_iff] at h ⊢
  cases j with
  | reg m L r P ε =>
    change ValidReg m (exits F keep L) (represent F keep r) (predicate F keep P) (D.fx (G.send ε))
    intro γ
    rw [exits_fx, exits_post]
    apply reflect_holds keep he hi hw hp ((represent F keep r).supports_den γ)
    rw [region_den F keep r hj]
    exact h γ
  | lab m L t K =>
    change ValidLab m (exits F keep L) (represent F keep t) (exits F keep K)
    intro γ x
    rw [exits_fx, exits_fx, exits_at, exits_post]
    apply reflect_holds keep he hi hw hp (((represent F keep t).funSupports_den γ).apply x)
    rw [label_den F keep t hj]
    exact h γ x
  | eqReg L r s P => exact (region_equation_iff keep he hi hw hp hj.1 hj.2 L P).mpr h
  | eqLab L t u K => exact (label_equation_iff keep he hi hw hp hj.1 hj.2 L K).mpr h

end SSA.Ref.ImplementationMaps.Proofs
