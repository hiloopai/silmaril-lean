module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeStmts
import Mathlib.Tactic.CasesM

@[expose] public section

/-! # Proofs: two specializations are one, with guarded attributes

Proofs of `Conditions.Thms.specialize_compose_attrs_ok`. `specAttrs` decides each guard
by `Compose.compose`: kept without its guard, dropped, or kept with the residual guard at
the guard's location, the name, value and span the attribute's (`specAttrs_guard`);
`attrs_compose` is the list law. `field_compose` goes through every equation of
`specField` other than a conditional; data and element segments, type definitions and
aliases are returned as they are by both passes. The list induction is that of
`ComposeStmts.fields_compose_stmt`, with `field_compose` for every non-conditional field. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeAttrs

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open ComposeStmts (Rel rel_intro spec_pure_eq_iff)

/-! ## One guarded attribute -/

/-- `specAttrs` on an attribute with a guard: kept without its guard, dropped, or kept with
the residual guard at the guard's location. The name, value and span are the attribute's. -/
theorem specAttrs_guard (e : List (String × CondValue)) (a : Attribute) (g : Located Cond)
    (rest : List Attribute) (hg : a.guard = some g) {r : CondResult}
    (hr : specEval e g.desc = pure r) :
    specAttrs e (a :: rest) = (do
      let rest' ← specAttrs e rest
      pure ((match r with
        | .true_ => [{ a with guard := none }]
        | .false_ => []
        | .residual c => [{ a with guard := some ⟨c, g.loc⟩ }]) ++ rest')) := by
  rw [specAttrs.eq_def]
  simp only [hg, hr, pure_bind]
  cases r <;> simp

/-- An unguarded attribute is kept as it is. -/
theorem specAttrs_unguarded (e : List (String × CondValue)) (a : Attribute) (rest : List Attribute)
    (hg : a.guard = none) :
    specAttrs e (a :: rest) = (do let rest' ← specAttrs e rest; pure (a :: rest')) := by
  rw [specAttrs.eq_def]; simp [hg]

section
variable {vs : Vars} {e₁ e₂ E : List (String × CondValue)}
  (hq : ∀ c, WellFormed vs c → ComposeStmts.QGen e₁ e₂ E c)
include hq

/-- **The attribute-list law**: two specializations of a list of attributes are one. -/
theorem attrs_compose_gen (as : List Attribute) (h : GuardsWF vs as) :
    Rel (specAttrs e₁ as) (specAttrs e₂) (specAttrs E as) := by
  induction as with
  | nil => exact rel_intro (r := []) (r' := []) (by simp [specAttrs]) (by simp [specAttrs]) (by simp [specAttrs])
  | cons a as ih =>
    have hrest : GuardsWF vs as := fun c hc => h c (by simp [occAttrGuards] at hc ⊢; exact .inr hc)
    obtain ⟨r₁, hr1, hr2, r', hr3⟩ := ih hrest
    cases hg : a.guard with
    | none =>
      refine rel_intro (r := a :: r₁) (r' := a :: r') ?_ ?_ ?_
      · simp [specAttrs_unguarded _ _ _ hg, hr1]
      · simp [specAttrs_unguarded _ _ _ hg, hr2, hr3]
      · simp [specAttrs_unguarded _ _ _ hg, hr3]
    | some g =>
      have hc : WellFormed vs g.desc := h g.desc (by simp [occAttrGuards, hg])
      obtain ⟨q₁, q, hq1, hq2, hqs, _⟩ := hq _ hc
      have hs1 := ComposeFields.specEval_pure hq1
      have hs := ComposeFields.specEval_pure hq2
      cases q₁ with
      | true_ =>
        simp only [Compose.Sec] at hqs; subst hqs
        refine rel_intro (r := { a with guard := none } :: r₁) (r' := { a with guard := none } :: r')
          ?_ ?_ ?_
        · simp [specAttrs_guard _ _ _ _ hg hs1, hr1]
        · rw [specAttrs_unguarded e₂ { a with guard := none } r₁ rfl]
          simp [hr2, hr3, specAttrs_guard _ _ _ _ hg hs]
        · simp [specAttrs_guard _ _ _ _ hg hs, hr3]
      | false_ =>
        simp only [Compose.Sec] at hqs; subst hqs
        refine rel_intro (r := r₁) (r' := r') ?_ ?_ ?_
        · simp [specAttrs_guard _ _ _ _ hg hs1, hr1]
        · simp [hr2, specAttrs_guard _ _ _ _ hg hs, hr3]
        · simp [specAttrs_guard _ _ _ _ hg hs, hr3]
      | residual c' =>
        have hs2 := ComposeFields.specEval_pure hqs
        have hg' : ({ a with guard := some ⟨c', g.loc⟩ } : Attribute).guard = some ⟨c', g.loc⟩ := rfl
        cases q with
        | true_ =>
          refine rel_intro (r := { a with guard := some ⟨c', g.loc⟩ } :: r₁)
            (r' := { a with guard := none } :: r') ?_ ?_ ?_
          · simp [specAttrs_guard _ _ _ _ hg hs1, hr1]
          · rw [specAttrs_guard _ _ _ _ hg' hs2]; simp [hr2, hr3, specAttrs_guard _ _ _ _ hg hs]
          · simp [specAttrs_guard _ _ _ _ hg hs, hr3]
        | false_ =>
          refine rel_intro (r := { a with guard := some ⟨c', g.loc⟩ } :: r₁) (r' := r') ?_ ?_ ?_
          · simp [specAttrs_guard _ _ _ _ hg hs1, hr1]
          · rw [specAttrs_guard _ _ _ _ hg' hs2]; simp [hr2, hr3, specAttrs_guard _ _ _ _ hg hs]
          · simp [specAttrs_guard _ _ _ _ hg hs, hr3]
        | residual c'' =>
          refine rel_intro (r := { a with guard := some ⟨c', g.loc⟩ } :: r₁)
            (r' := { a with guard := some ⟨c'', g.loc⟩ } :: r') ?_ ?_ ?_
          · simp [specAttrs_guard _ _ _ _ hg hs1, hr1]
          · rw [specAttrs_guard _ _ _ _ hg' hs2]; simp [hr2, hr3, specAttrs_guard _ _ _ _ hg hs]
          · simp [specAttrs_guard _ _ _ _ hg hs, hr3]

end


/-! ## Fields -/

section
variable {vs : Vars} {e₁ e₂ E : List (String × CondValue)}
  (hq : ∀ c, WellFormed vs c → ComposeStmts.QGen e₁ e₂ E c)
include hq

theorem decl_compose_gen (d : Located ImportDecl) (h : GuardsWF vs d.desc.attributes) :
    Rel (specDecl e₁ d) (specDecl e₂) (specDecl E d) := by
  obtain ⟨⟨x, k, as⟩, l⟩ := d
  obtain ⟨r₁, h1, h2, r', h3⟩ := attrs_compose_gen hq as h
  exact rel_intro (r := ⟨⟨x, k, r₁⟩, l⟩) (r' := ⟨⟨x, k, r'⟩, l⟩) (by simp [specDecl, h1])
    (by simp [specDecl, h2, h3]) (by simp [specDecl, h3])

theorem decls_compose_gen (ds : List (Located ImportDecl)) (h : ∀ d ∈ ds, GuardsWF vs d.desc.attributes) :
    Rel (ds.mapM (specDecl e₁)) (fun r => r.mapM (specDecl e₂)) (ds.mapM (specDecl E)) := by
  induction ds with
  | nil => exact rel_intro (r := []) (r' := []) rfl rfl rfl
  | cons d ds ih =>
    obtain ⟨x₁, hx1, hx2, x', hx3⟩ := decl_compose_gen hq d (h d (by simp))
    obtain ⟨r₁, h1, h2, r', h3⟩ := ih (fun d' hd' => h d' (by simp [hd']))
    exact rel_intro (r := x₁ :: r₁) (r' := x' :: r') (by simp [hx1, h1])
      (by simp only [List.mapM_cons] at h2 ⊢; simp [hx2, h2, hx3, h3]) (by simp [hx3, h3])

/-- Every field case of `specField` other than a conditional. -/
theorem field_compose_gen (f : ModuleField Loc) (h : FieldWalkOk vs f) (loc : Loc) :
    Rel (specField e₁ ⟨f, loc⟩) (specFields e₂) (specField E ⟨f, loc⟩) := by
  cases f with
  | func n t sg b a =>
    obtain ⟨l, body⟩ := b
    obtain ⟨hw, hok, ha⟩ := h
    obtain ⟨b₁, hb1, hb2, b', hb3⟩ := ComposeStmts.compose_instrs_gen hq body hw hok
    obtain ⟨a₁, ha1, ha2, a', ha3⟩ := attrs_compose_gen hq a ha
    exact rel_intro (r := [⟨.func n t sg (l, b₁) a₁, loc⟩]) (r' := [⟨.func n t sg (l, b') a', loc⟩])
      (by simp [specField, hb1, ha1]) (by simp [specFields, specField, hb2, ha2, hb3, ha3])
      (by simp [specField, hb3, ha3])
  | global n mu t i a =>
    obtain ⟨hw, hok, ha⟩ := h
    obtain ⟨i₁, hi1, hi2, i', hi3⟩ := (ComposeStmts.compose_instr_gen hq i hw).2 hok
    obtain ⟨a₁, ha1, ha2, a', ha3⟩ := attrs_compose_gen hq a ha
    exact rel_intro (r := [⟨.global n mu t i₁ a₁, loc⟩]) (r' := [⟨.global n mu t i' a', loc⟩])
      (by simp [specField, hi1, ha1]) (by simp [specFields, specField, hi2, ha2, hi3, ha3])
      (by simp [specField, hi3, ha3])
  | tag n t sg a =>
    obtain ⟨a₁, ha1, ha2, a', ha3⟩ := attrs_compose_gen hq a h
    exact rel_intro (r := [⟨.tag n t sg a₁, loc⟩]) (r' := [⟨.tag n t sg a', loc⟩])
      (by simp [specField, ha1]) (by simp [specFields, specField, ha2, ha3]) (by simp [specField, ha3])
  | memory n at_ l p sh d a =>
    obtain ⟨a₁, ha1, ha2, a', ha3⟩ := attrs_compose_gen hq a h
    exact rel_intro (r := [⟨.memory n at_ l p sh d a₁, loc⟩]) (r' := [⟨.memory n at_ l p sh d a', loc⟩])
      (by simp [specField, ha1]) (by simp [specFields, specField, ha2, ha3]) (by simp [specField, ha3])
  | table n at_ r l i a =>
    obtain ⟨a₁, ha1, ha2, a', ha3⟩ := attrs_compose_gen hq a h
    exact rel_intro (r := [⟨.table n at_ r l i a₁, loc⟩]) (r' := [⟨.table n at_ r l i a', loc⟩])
      (by simp [specField, ha1]) (by simp [specFields, specField, ha2, ha3]) (by simp [specField, ha3])
  | data n md i a =>
    exact rel_intro (r := [⟨.data n md i a, loc⟩]) (r' := [⟨.data n md i a, loc⟩])
      (by simp [specField]) (by simp [specFields, specField]) (by simp [specField])
  | elem n r md i a =>
    exact rel_intro (r := [⟨.elem n r md i a, loc⟩]) (r' := [⟨.elem n r md i a, loc⟩])
      (by simp [specField]) (by simp [specFields, specField]) (by simp [specField])
  | import_ md d =>
    obtain ⟨d₁, hd1, hd2, d', hd3⟩ := decl_compose_gen hq d h
    exact rel_intro (r := [⟨.import_ md d₁, loc⟩]) (r' := [⟨.import_ md d', loc⟩])
      (by simp [specField, hd1]) (by simp [specFields, specField, hd2, hd3]) (by simp [specField, hd3])
  | importGroup md ds =>
    obtain ⟨d₁, hd1, hd2, d', hd3⟩ := decls_compose_gen hq ds h
    exact rel_intro (r := [⟨.importGroup md d₁, loc⟩]) (r' := [⟨.importGroup md d', loc⟩])
      (by simp [specField, hd1]) (by simp [specFields, specField, hd2, hd3]) (by simp [specField, hd3])
  | moduleAnnotation a =>
    obtain ⟨a₁, ha1, ha2, a', ha3⟩ := attrs_compose_gen hq a h
    exact rel_intro (r := [⟨.moduleAnnotation a₁, loc⟩]) (r' := [⟨.moduleAnnotation a', loc⟩])
      (by simp [specField, ha1]) (by simp [specFields, specField, ha2, ha3]) (by simp [specField, ha3])
  | type_ r =>
    exact rel_intro (r := [⟨.type_ r, loc⟩]) (r' := [⟨.type_ r, loc⟩])
      (by simp [specField]) (by simp [specFields, specField]) (by simp [specField])
  | typeAlias n t =>
    exact rel_intro (r := [⟨.typeAlias n t, loc⟩]) (r' := [⟨.typeAlias n t, loc⟩])
      (by simp [specField]) (by simp [specFields, specField]) (by simp [specField])
  | conditional c th el => exact h.elim

end


section
variable {vs : Vars} {e₁ e₂ E : List (String × CondValue)}
  (hq : ∀ c, WellFormed vs c → ComposeStmts.QGen e₁ e₂ E c)
include hq

theorem fields_compose_attrs_gen
    {fs : List (Located (ModuleField Loc))} (h : AttrGuards vs fs) :
    ∃ fs₁ fs', specFields e₁ fs = pure fs₁ ∧ specFields e₂ fs₁ = pure fs' ∧
      specFields E fs = pure fs' := by
  induction h with
  | nil => exact ⟨[], [], by simp [specFields], by simp [specFields], by simp [specFields]⟩
  | @field f loc rest hf _ ih =>
    obtain ⟨r₁, r', h1, h2, h3⟩ := ih
    obtain ⟨x₁, hx1, hx2, x', hx3⟩ := field_compose_gen hq f hf loc
    refine ⟨x₁ ++ r₁, x' ++ r', ?_, ?_, ?_⟩
    · simp [specFields, hx1, h1]
    · rw [ComposeFields.specFields_append]; simp [hx2, hx3, h2]
    · simp [specFields, hx3, h3]
  | @cond c th el loc rest hc _ _ _ iht ihe ihr =>
    obtain ⟨t₁, t', ht1, ht2, ht3⟩ := iht
    obtain ⟨tl, tloc⟩ := th
    simp only at ht1 ht3
    obtain ⟨r₁, r', hr1, hr2, hr3⟩ := ihr
    obtain ⟨q₁, q, hq1, hq2, hqs, _⟩ := hq _ hc
    have he1 := ComposeFields.specEval_pure hq1
    have he := ComposeFields.specEval_pure hq2
    -- the else branch, if any
    have hel : ∃ b₁ b' el₁ el',
        (match el with | some b => specFieldsBody e₁ b | none => pure []) = pure b₁ ∧
        specFields e₂ b₁ = pure b' ∧
        (match el with | some b => specFieldsBody E b | none => pure []) = pure b' ∧
        specFieldsOpt e₁ el = pure el₁ ∧ specFieldsOpt e₂ el₁ = pure el' ∧
        specFieldsOpt E el = pure el' ∧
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
      · simp [specFields, ComposeFields.spec_cond_true _ _ _ _ _ he1, specFieldsBody, ht1, hr1]
      · rw [ComposeFields.specFields_append]; simp [ht2, hr2]
      · simp [specFields, ComposeFields.spec_cond_true _ _ _ _ _ he, specFieldsBody, ht3, hr3]
    | false_ =>
      simp only [Compose.Sec] at hqs; subst hqs
      refine ⟨b₁ ++ r₁, b' ++ r', ?_, ?_, ?_⟩
      · rw [specFields, ComposeFields.spec_cond_false _ _ _ _ _ he1]
        cases el <;> simp_all [ComposeStmts.spec_pure_eq_iff]
      · rw [ComposeFields.specFields_append]; simp [hb2, hr2]
      · rw [specFields, ComposeFields.spec_cond_false _ _ _ _ _ he]
        cases el <;> simp_all [ComposeStmts.spec_pure_eq_iff]
    | residual c' =>
      have he2 := ComposeFields.specEval_pure hqs
      have hfirst : specFields e₁ (⟨.conditional c ⟨tl, tloc⟩ el, loc⟩ :: rest) =
          pure (⟨.conditional c' ⟨t₁, tloc⟩ el₁, loc⟩ :: r₁) := by
        simp [specFields, ComposeFields.spec_cond_res _ _ _ _ _ he1, specFieldsLocated, ht1, ho1, hr1]
      cases q with
      | true_ =>
        refine ⟨_, t' ++ r', hfirst, ?_, ?_⟩
        · simp [specFields, ComposeFields.spec_cond_true _ _ _ _ _ he2, specFieldsBody, ht2, hr2]
        · simp [specFields, ComposeFields.spec_cond_true _ _ _ _ _ he, specFieldsBody, ht3, hr3]
      | false_ =>
        refine ⟨_, b' ++ r', hfirst, ?_, ?_⟩
        · rw [specFields, ComposeFields.spec_cond_false _ _ _ _ _ he2]
          cases el₁ <;> simp_all [ComposeStmts.spec_pure_eq_iff]
        · rw [specFields, ComposeFields.spec_cond_false _ _ _ _ _ he]
          cases el <;> simp_all [ComposeStmts.spec_pure_eq_iff]
      | residual c'' =>
        refine ⟨_, ⟨.conditional c'' ⟨t', tloc⟩ el', loc⟩ :: r', hfirst, ?_, ?_⟩
        · simp [specFields, ComposeFields.spec_cond_res _ _ _ _ _ he2, specFieldsLocated, ht2, ho2, hr2]
        · simp [specFields, ComposeFields.spec_cond_res _ _ _ _ _ he, specFieldsLocated, ht3, ho3, hr3]


end

section
variable {vs : Vars} {e₁ e₂ : List (String × CondValue)}
  (hdis : Compose.Disjoint e₁ e₂) (hk : Compose.Kinded vs (e₁ ++ e₂))
include hdis hk

/-- **The attribute-list law**: two specializations of a list of attributes are one. -/
theorem attrs_compose (as : List Attribute) (h : GuardsWF vs as) :
    Rel (specAttrs e₁ as) (specAttrs e₂) (specAttrs (e₁ ++ e₂) as) :=
  attrs_compose_gen (ComposeStmts.qgen_compose hdis hk) as h

theorem decl_compose (d : Located ImportDecl) (h : GuardsWF vs d.desc.attributes) :
    Rel (specDecl e₁ d) (specDecl e₂) (specDecl (e₁ ++ e₂) d) :=
  decl_compose_gen (ComposeStmts.qgen_compose hdis hk) d h

theorem decls_compose (ds : List (Located ImportDecl)) (h : ∀ d ∈ ds, GuardsWF vs d.desc.attributes) :
    Rel (ds.mapM (specDecl e₁)) (fun r => r.mapM (specDecl e₂)) (ds.mapM (specDecl (e₁ ++ e₂))) :=
  decls_compose_gen (ComposeStmts.qgen_compose hdis hk) ds h

/-- Every field case of `specField` other than a conditional. -/
theorem field_compose (f : ModuleField Loc) (h : FieldWalkOk vs f) (loc : Loc) :
    Rel (specField e₁ ⟨f, loc⟩) (specFields e₂) (specField (e₁ ++ e₂) ⟨f, loc⟩) :=
  field_compose_gen (ComposeStmts.qgen_compose hdis hk) f h loc

theorem fields_compose_attrs {fs : List (Located (ModuleField Loc))} (h : AttrGuards vs fs) :
    ∃ fs₁ fs', specFields e₁ fs = pure fs₁ ∧ specFields e₂ fs₁ = pure fs' ∧
      specFields (e₁ ++ e₂) fs = pure fs' :=
  fields_compose_attrs_gen (ComposeStmts.qgen_compose hdis hk) h

end

/-- **Two specializations are one** with guarded attributes: every step succeeds, at exact
`Module Loc` equality. -/
theorem specialize_compose_attrs_ok {vs : Vars} {e₁ e₂ : List (String × CondValue)}
    (hdis : Compose.Disjoint e₁ e₂) (hk : Compose.Kinded vs (e₁ ++ e₂)) {m : Module Loc}
    (h : AttrGuards vs m) :
    ∃ m₁ m', specialize e₁ m = .ok m₁ ∧ specialize e₂ m₁ = .ok m' ∧
      specialize (e₁ ++ e₂) m = .ok m' := by
  by_cases h1 : e₁ = []
  · subst h1
    by_cases h2 : e₂ = []
    · subst h2; exact ⟨m, m, rfl, rfl, rfl⟩
    obtain ⟨_, fs', _, _, hp3⟩ := fields_compose_attrs hdis hk h
    have := ComposeFields.specialize_of_pure (by simpa using h2) hp3
    exact ⟨m, fs', rfl, by simpa using this, this⟩
  by_cases h2 : e₂ = []
  · subst h2
    obtain ⟨fs₁, _, hp, _, _⟩ := fields_compose_attrs hdis hk h
    refine ⟨fs₁, fs₁, ComposeFields.specialize_of_pure h1 hp, rfl, ?_⟩
    simpa using ComposeFields.specialize_of_pure h1 hp
  obtain ⟨fs₁, fs', hp1, hp2, hp3⟩ := fields_compose_attrs hdis hk h
  exact ⟨fs₁, fs', ComposeFields.specialize_of_pure h1 hp1, ComposeFields.specialize_of_pure h2 hp2,
    ComposeFields.specialize_of_pure (by simp [h1]) hp3⟩



/-! ## A concrete instance with guarded attributes -/

theorem exAttrModule_guards : AttrGuards exVars exAttrModule := by
  have wa : WellFormed exVars (.var ⟨"a", ⟨23, 24⟩⟩) := .var ComposeStmts.exVars_a rfl
  have wb : ∀ l, WellFormed exVars (.var ⟨"b", l⟩) := fun _ => .var ComposeStmts.exVars_b rfl
  refine .field ⟨?_, ?_, ?_⟩ (.field ⟨?_, ?_, ?_⟩ .nil)
  · intro c hc
    simp [occInstrs, occInstr, occDesc, occBlock, occOptBlock] at hc
    subst hc; exact wb _
  · simp [OkStmts, OkStmt, OkBlock, OkOptBlock, OkDesc]
  · intro c hc
    simp [occAttrGuards] at hc
    subst hc
    refine .and fun c hc => ?_
    simp at hc
    rcases hc with rfl | rfl
    · exact wa
    · exact wb _
  · intro c hc; simp [occInstr, occDesc] at hc
  · simp [OkOperand, OkDesc]
  · intro c hc
    simp [occAttrGuards] at hc
    subst hc
    exact .not (wb _)

/-- The law on that module: `b := false`, then `a := true`. -/
theorem exAttrModule_compose :
    ∃ m₁ m', specialize [("b", .bool false)] exAttrModule = .ok m₁ ∧
      specialize [("a", .bool true)] m₁ = .ok m' ∧
      specialize ([("b", .bool false)] ++ [("a", .bool true)]) exAttrModule = .ok m' := by
  apply specialize_compose_attrs_ok _ _ exAttrModule_guards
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
    rcases hv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ComposeStmts.exVars_a] at hi; cases hi; rfl
    · rw [ComposeStmts.exVars_b] at hi; cases hi; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeAttrs
