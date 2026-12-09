module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Compose
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Bridge

@[expose] public section

/-! # Proofs: two specializations of field-level conditionals are one

Proofs of `Conditions.Thms.specialize_compose_fields`. The walk is the identity on
condition-free syntax (`spec_id_instr`, one `Instr.rec` induction, and `spec_id_field`);
`specFields` distributes over concatenation (`specFields_append`); and a conditional field
is decided, or left residual, by its guard's evaluation, where
`Compose.compose` relates the first pass, the second pass on the residual guard, and the
combined pass. Both sides are built by the same production walk: a selected branch is
spliced in (its conditional wrapper dropped) the same way on both sides, and a surviving
conditional keeps its field location and branch locations, so the equality is exact. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeFields

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-! ## Specialization is the identity where there is no condition -/

section
variable (e : List (String × CondValue))

theorem desc_id {d : InstrDesc Loc} (hd : specDesc e d = pure d)
    (hnot : ∀ c t el, d ≠ .ifAnnotation c t el) :
    specDesc e d = pure d ∧ ∀ info hints, specInstr e (.mk d info hints) = pure [.mk d info hints] ∧
      specOne e (.mk d info hints) = pure (.mk d info hints) := by
  refine ⟨hd, fun info hints => ⟨?_, ?_⟩⟩
  · rw [specInstr.eq_def]
    split
    · simp_all
    · simp only [Instr.mk.injEq] at *
      obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›
      simp [hd]
  · rw [specOne.eq_def]
    split
    · simp_all
    · simp only [Instr.mk.injEq] at *
      obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›
      simp [hd]

theorem spec_id_instr (y : Instr Loc) : occInstr y = [] →
    specInstr e y = pure [y] ∧ specOne e y = pure y := by
  apply Instr.rec
    (motive_1 := fun d => occDesc d = [] →
      specDesc e d = pure d ∧ ∀ info hints, specInstr e (.mk d info hints) = pure [.mk d info hints] ∧
        specOne e (.mk d info hints) = pure (.mk d info hints))
    (motive_2 := fun y => occInstr y = [] → specInstr e y = pure [y] ∧ specOne e y = pure y)
    (motive_3 := fun a => occArm a = [] → ∀ rest, specArms e rest = pure rest →
      specArms e (a :: rest) = pure (a :: rest))
    (motive_4 := fun b => occBlock b = [] → specBody e b = pure b ∧ specBodyInstrs e b = pure b.desc)
    (motive_5 := fun o => occOptInstr o = [] → specOneOpt e o = pure o)
    (motive_6 := fun o => occOptBlock o = [] → specBodyOpt e o = pure o)
    (motive_7 := fun bs => occNamedBlocks bs = [] → specLabelledBodies e bs = pure bs)
    (motive_8 := fun as => occArms as = [] → specArms e as = pure as)
    (motive_9 := fun is => occInstrs is = [] → specInstrs e is = pure is ∧ specOnes e is = pure is)
    (motive_10 := fun fs => occInits fs = [] → specStructFields e fs = pure fs)
    (motive_11 := fun as => occMatchArms as = [] → specMatchArms e as = pure as)
    (motive_12 := fun p => occBlock p.2 = [] → specBody e p.2 = pure p.2)
    (motive_13 := fun p => occOptInstr p.2 = [] → specOneOpt e p.2 = pure p.2)
    (motive_14 := fun p => occBlock p.2 = [] → specBody e p.2 = pure p.2)
  case ifAnnotation => intro c t el _ _ h; simp [occDesc] at h
  all_goals intros
  all_goals simp only [occDesc, occInstr, occArm, occBlock, occOptInstr, occOptBlock,
    occNamedBlocks, occArms, occInstrs, occInits, occMatchArms, List.append_eq_nil_iff] at *
  all_goals (try simp_all only [true_implies])
  all_goals first
    | (apply desc_id e
       · rw [specDesc.eq_def] <;> simp_all
       · intros; simp)
    | skip
  all_goals (try simp only [specBody, specBodyInstrs, specBodyOpt, specOneOpt, specInstrs, specOnes,
    specLabelledBodies, specArms, specStructFields, specMatchArms])
  all_goals simp_all

end

section
variable (e : List (String × CondValue))

theorem spec_id_instrs (is : List (Instr Loc)) (h : occInstrs is = []) : specInstrs e is = pure is := by
  induction is with
  | nil => simp [specInstrs]
  | cons i is ih =>
    simp only [occInstrs, List.append_eq_nil_iff] at h
    simp [specInstrs, (spec_id_instr e i h.1).1, ih h.2]

theorem attrGuards_nil {as : List Attribute} (h : occAttrs as = []) : occAttrGuards as = [] := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [occAttrs, List.flatMap_cons, List.append_eq_nil_iff, occAttr] at h ih
    simp only [occAttrGuards, List.flatMap_cons, List.append_eq_nil_iff] at ih ⊢
    exact ⟨h.1.2, ih h.2⟩

theorem spec_id_attrs (as : List Attribute) (h : occAttrs as = []) : specAttrs e as = pure as :=
  Bridge.specAttrs_noGuards e as (attrGuards_nil h)

theorem spec_id_decls (ds : List (Located ImportDecl)) (h : occDecls ds = []) :
    ds.mapM (specDecl e) = pure ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [occDecls, List.flatMap_cons, List.append_eq_nil_iff] at h ih
    obtain ⟨⟨x, k, as⟩, l⟩ := d
    simp only [occDecl] at h
    simp [List.mapM_cons, specDecl, spec_id_attrs e as h.1, ih h.2]

/-- A field that is not a conditional and holds no condition is left as it is. -/
theorem spec_id_field (f : ModuleField Loc) (hnc : ∀ c th el, f ≠ .conditional c th el)
    (h : occField f = []) (hu : occUnwalkedField f = []) (loc : Loc) :
    specField e ⟨f, loc⟩ = pure [⟨f, loc⟩] := by
  cases f with
  | conditional c th el => exact absurd rfl (hnc c th el)
  | func n t sg b a =>
    obtain ⟨l, is⟩ := b
    simp only [occField, List.append_eq_nil_iff] at h
    simp [specField, spec_id_instrs e is h.1, spec_id_attrs e a h.2]
  | global n mu t i a =>
    simp only [occField, List.append_eq_nil_iff] at h
    simp [specField, (spec_id_instr e i h.1).2, spec_id_attrs e a h.2]
  | tag n t sg a => simp only [occField] at h; simp [specField, spec_id_attrs e a h]
  | memory n at_ l p sh d a =>
    simp only [occField, List.append_eq_nil_iff] at h
    simp [specField, spec_id_attrs e a h.2]
  | table n at_ r l i a =>
    simp only [occField, List.append_eq_nil_iff] at h
    simp [specField, spec_id_attrs e a h.2]
  | data n md i a => simp [specField]
  | elem n r md i a => simp [specField]
  | import_ md d =>
    obtain ⟨⟨x, k, as⟩, l⟩ := d
    simp only [occField, occDecl] at h
    simp [specField, specDecl, spec_id_attrs e as h]
  | importGroup md ds => simp only [occField] at h; simp [specField, spec_id_decls e ds h]
  | moduleAnnotation a =>
    simp only [occUnwalkedField] at hu
    simp [specField, Bridge.specAttrs_noGuards e a hu]
  | type_ r => simp [specField]
  | typeAlias n t => simp [specField]

end

/-! ## Two specializations of field-level conditionals are one -/

theorem specFields_append (e : List (String × CondValue)) (a b : List (Located (ModuleField Loc))) :
    specFields e (a ++ b) = (do let xs ← specFields e a; let ys ← specFields e b; pure (xs ++ ys)) := by
  induction a with
  | nil => simp [specFields]
  | cons x a ih =>
    simp only [List.cons_append, specFields, ih, bind_assoc, pure_bind]
    simp [List.append_assoc]

section
variable (e : List (String × CondValue)) (c : Cond) (th : Located (List (Located (ModuleField Loc))))
  (el : Option (Located (List (Located (ModuleField Loc))))) (loc : Loc)

theorem spec_cond_true (h : specEval e c = pure .true_) :
    specField e ⟨.conditional c th el, loc⟩ = specFieldsBody e th := by
  rw [specField.eq_def]; simp only [h, pure_bind]

theorem spec_cond_false (h : specEval e c = pure .false_) :
    specField e ⟨.conditional c th el, loc⟩ =
      (match el with | some b => specFieldsBody e b | none => pure []) := by
  rw [specField.eq_def]; simp only [h, pure_bind]; cases el <;> rfl

theorem spec_cond_res {c' : Cond} (h : specEval e c = pure (.residual c')) :
    specField e ⟨.conditional c th el, loc⟩ = (do
      let t ← specFieldsLocated e th
      let e' ← specFieldsOpt e el
      pure [⟨.conditional c' t e', loc⟩]) := by
  rw [specField.eq_def]; simp only [h, pure_bind]

end

section
variable {vs : Vars} {e₁ e₂ : List (String × CondValue)}

theorem specEval_pure {e : List (String × CondValue)} {c : Cond} {r : CondResult}
    (h : ∀ d, (evalCondM e c).run d = pure (r, d)) : specEval e c = pure r :=
  Bridge.specEval_of_run h

theorem fields_compose (hdis : Compose.Disjoint e₁ e₂) (hk : Compose.Kinded vs (e₁ ++ e₂))
    {fs : List (Located (ModuleField Loc))} (h : FieldGuards vs fs) :
    ∃ fs₁ fs', specFields e₁ fs = pure fs₁ ∧ specFields e₂ fs₁ = pure fs' ∧
      specFields (e₁ ++ e₂) fs = pure fs' := by
  induction h with
  | nil => exact ⟨[], [], by simp [specFields], by simp [specFields], by simp [specFields]⟩
  | @plain f loc rest hnc h0 hu _ ih =>
    obtain ⟨r₁, r', h1, h2, h3⟩ := ih
    refine ⟨⟨f, loc⟩ :: r₁, ⟨f, loc⟩ :: r', ?_, ?_, ?_⟩
    · simp [specFields, spec_id_field e₁ f hnc h0 hu loc, h1]
    · simp [specFields, spec_id_field e₂ f hnc h0 hu loc, h2]
    · simp [specFields, spec_id_field _ f hnc h0 hu loc, h3]
  | @cond c th el loc rest hc _ _ _ iht ihe ihr =>
    obtain ⟨t₁, t', ht1, ht2, ht3⟩ := iht
    obtain ⟨tl, tloc⟩ := th
    simp only at ht1 ht3
    obtain ⟨r₁, r', hr1, hr2, hr3⟩ := ihr
    obtain ⟨q₁, q, hq1, hq2, hqs, _⟩ := Compose.compose hdis hk hc
    have he1 := specEval_pure hq1
    have he := specEval_pure hq2
    -- the else branch, if any
    have hel : ∃ b₁ b' el₁ el',
        (match el with | some b => specFieldsBody e₁ b | none => pure []) = pure b₁ ∧
        specFields e₂ b₁ = pure b' ∧
        (match el with | some b => specFieldsBody (e₁ ++ e₂) b | none => pure []) = pure b' ∧
        specFieldsOpt e₁ el = pure el₁ ∧ specFieldsOpt e₂ el₁ = pure el' ∧
        specFieldsOpt (e₁ ++ e₂) el = pure el' ∧
        (match el₁ with | some b => specFieldsBody e₂ b | none => pure []) = pure b' := by
      cases el with
      | none =>
        exact ⟨[], [], none, none, rfl, by simp [specFields], rfl, by simp [specFieldsOpt],
          by simp [specFieldsOpt], by simp [specFieldsOpt], rfl⟩
      | some b =>
        obtain ⟨b₁, b', hb1, hb2, hb3⟩ := ihe b rfl
        obtain ⟨bl, bloc⟩ := b
        simp only at hb1 hb3
        exact ⟨b₁, b', some ⟨b₁, bloc⟩, some ⟨b', bloc⟩, by simp [specFieldsBody, hb1], hb2,
          by simp [specFieldsBody, hb3], by simp [specFieldsOpt, specFieldsLocated, hb1],
          by simp [specFieldsOpt, specFieldsLocated, hb2], by simp [specFieldsOpt, specFieldsLocated, hb3],
          by simp [specFieldsBody, hb2]⟩
    obtain ⟨b₁, b', el₁, el', hb1, hb2, hb3, ho1, ho2, ho3, hb2'⟩ := hel
    cases q₁ with
    | true_ =>
      simp only [Compose.Sec] at hqs; subst hqs
      refine ⟨t₁ ++ r₁, t' ++ r', ?_, ?_, ?_⟩
      · simp [specFields, spec_cond_true _ _ _ _ _ he1, specFieldsBody, ht1, hr1]
      · rw [specFields_append]; simp [ht2, hr2]
      · simp [specFields, spec_cond_true _ _ _ _ _ he, specFieldsBody, ht3, hr3]
    | false_ =>
      simp only [Compose.Sec] at hqs; subst hqs
      refine ⟨b₁ ++ r₁, b' ++ r', ?_, ?_, ?_⟩
      · simp [specFields, spec_cond_false _ _ _ _ _ he1, hb1, hr1]
      · rw [specFields_append]; simp [hb2, hr2]
      · simp [specFields, spec_cond_false _ _ _ _ _ he, hb3, hr3]
    | residual c' =>
      have he2 := specEval_pure hqs
      have hfirst : specFields e₁ (⟨.conditional c ⟨tl, tloc⟩ el, loc⟩ :: rest) =
          pure (⟨.conditional c' ⟨t₁, tloc⟩ el₁, loc⟩ :: r₁) := by
        simp [specFields, spec_cond_res _ _ _ _ _ he1, specFieldsLocated, ht1, ho1, hr1]
      cases q with
      | true_ =>
        refine ⟨_, t' ++ r', hfirst, ?_, ?_⟩
        · simp [specFields, spec_cond_true _ _ _ _ _ he2, specFieldsBody, ht2, hr2]
        · simp [specFields, spec_cond_true _ _ _ _ _ he, specFieldsBody, ht3, hr3]
      | false_ =>
        refine ⟨_, b' ++ r', hfirst, ?_, ?_⟩
        · simp [specFields, spec_cond_false _ _ _ _ _ he2, hb2', hr2]
        · simp [specFields, spec_cond_false _ _ _ _ _ he, hb3, hr3]
      | residual c'' =>
        refine ⟨_, ⟨.conditional c'' ⟨t', tloc⟩ el', loc⟩ :: r', hfirst, ?_, ?_⟩
        · simp [specFields, spec_cond_res _ _ _ _ _ he2, specFieldsLocated, ht2, ho2, hr2]
        · simp [specFields, spec_cond_res _ _ _ _ _ he, specFieldsLocated, ht3, ho3, hr3]

end

theorem specialize_of_pure {e : List (String × CondValue)} {fs r : List (Located (ModuleField Loc))}
    (he : e ≠ []) (h : specFields e fs = pure r) : specialize e fs = .ok r := by
  have h1 : e.isEmpty = false := by cases e <;> simp_all
  simp only [specialize, h1, Bool.false_eq_true, ↓reduceIte, h]
  rfl

/-- **Two specializations are one**, on modules whose only conditions are field-level
guards: both steps succeed and give, at exact `Module Loc` equality, the combined result. -/
theorem specialize_compose_fields {vs : Vars} {e₁ e₂ : List (String × CondValue)}
    (hdis : Compose.Disjoint e₁ e₂) (hk : Compose.Kinded vs (e₁ ++ e₂)) {m : Module Loc}
    (h : FieldGuards vs m) :
    ∃ m₁, specialize e₁ m = .ok m₁ ∧ specialize e₂ m₁ = specialize (e₁ ++ e₂) m := by
  by_cases h1 : e₁ = []
  · subst h1; exact ⟨m, rfl, rfl⟩
  by_cases h2 : e₂ = []
  · subst h2
    obtain ⟨fs₁, _, hp, _, _⟩ := fields_compose hdis hk h
    refine ⟨fs₁, specialize_of_pure h1 hp, ?_⟩
    simp only [List.append_nil, specialize_of_pure h1 hp]
    rfl
  obtain ⟨fs₁, fs', hp1, hp2, hp3⟩ := fields_compose hdis hk h
  refine ⟨fs₁, specialize_of_pure h1 hp1, ?_⟩
  rw [specialize_of_pure h2 hp2, specialize_of_pure (by simp [h1]) hp3]

/-- The same law with every step's success visible. -/
theorem specialize_compose_fields_ok {vs : Vars} {e₁ e₂ : List (String × CondValue)}
    (hdis : Compose.Disjoint e₁ e₂) (hk : Compose.Kinded vs (e₁ ++ e₂)) {m : Module Loc}
    (h : FieldGuards vs m) :
    ∃ m₁ m', specialize e₁ m = .ok m₁ ∧ specialize e₂ m₁ = .ok m' ∧
      specialize (e₁ ++ e₂) m = .ok m' := by
  by_cases h1 : e₁ = []
  · subst h1
    by_cases h2 : e₂ = []
    · subst h2; exact ⟨m, m, rfl, rfl, rfl⟩
    obtain ⟨_, fs', _, _, hp3⟩ := fields_compose hdis hk h
    have := specialize_of_pure (by simpa using h2) hp3
    exact ⟨m, fs', rfl, by simpa using this, this⟩
  by_cases h2 : e₂ = []
  · subst h2
    obtain ⟨fs₁, _, hp, _, _⟩ := fields_compose hdis hk h
    refine ⟨fs₁, fs₁, specialize_of_pure h1 hp, rfl, ?_⟩
    simpa using specialize_of_pure h1 hp
  obtain ⟨fs₁, fs', hp1, hp2, hp3⟩ := fields_compose hdis hk h
  exact ⟨fs₁, fs', specialize_of_pure h1 hp1, specialize_of_pure h2 hp2,
    specialize_of_pure (by simp [h1]) hp3⟩

/-! ## A concrete instance of the domain -/

theorem exModule_fieldGuards : FieldGuards exVars exModule := by
  refine .cond (.var rfl rfl) (.cond (.var rfl rfl) ?_ ?_ .nil) (fun b hb => by cases hb) .nil
  · exact .plain (by intros; simp) rfl rfl .nil
  · intro b hb
    cases hb
    exact .plain (by intros; simp) rfl rfl .nil

/-- The law on that instance, `b := false` then `a := true`. -/
theorem exModule_compose :
    ∃ m₁ m', specialize [("b", .bool false)] exModule = .ok m₁ ∧
      specialize [("a", .bool true)] m₁ = .ok m' ∧
      specialize ([("b", .bool false)] ++ [("a", .bool true)]) exModule = .ok m' := by
  apply specialize_compose_fields_ok _ _ exModule_fieldGuards
  · intro x hx
    by_cases hb : x = "b"
    · subst hb; simp [lookupDefine]
    · simp [lookupDefine] at hx; exact absurd hx.symm hb
  · intro x i v hi hv
    have hv' : (x = "a" ∧ v = .bool true) ∨ (x = "b" ∧ v = .bool false) := by
      by_cases ha : x = "a"
      · subst ha; simp [lookupDefine] at hv; exact .inl ⟨rfl, hv.symm⟩
      · by_cases hb : x = "b"
        · subst hb; simp [lookupDefine] at hv; exact .inr ⟨rfl, hv.symm⟩
        · have h1 : ("a" = x) = False := by simp; exact fun h => ha h.symm
          have h2 : ("b" = x) = False := by simp; exact fun h => hb h.symm
          simp [lookupDefine, h1, h2] at hv
    have la : List.lookup "a" exVars = some { kind := .bool } := by simp [exVars]
    have lb : List.lookup "b" exVars = some { kind := .bool } := by
      simp [exVars, List.lookup, show ("b" == "a") = false from by decide]
    rcases hv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [la] at hi; cases hi; rfl
    · rw [lb] at hi; cases hi; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeFields
