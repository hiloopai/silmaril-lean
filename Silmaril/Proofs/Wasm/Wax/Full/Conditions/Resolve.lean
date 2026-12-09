module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Bridge

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.Resolve

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-! ## Results of a specialization walk -/

/-- Every successful result of `x` satisfies `P`. -/
def Ok {α : Type} (P : α → Prop) (x : SpecM α) : Prop :=
  ∀ d r d', x.run d = .ok (r, d') → P r

theorem Ok.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Ok P (Pure.pure a : SpecM α) := by
  intro d r d' hx
  simp only [StateT.run_pure] at hx
  cases hx
  exact h

theorem Ok.bind {α β : Type} {P : β → Prop} {Q : α → Prop} {x : SpecM α} {f : α → SpecM β}
    (hx : Ok Q x) (hf : ∀ a, Q a → Ok P (f a)) : Ok P (x >>= f) := by
  intro d r d' h
  simp only [StateT.run_bind] at h
  cases hr : x.run d with
  | error e => rw [hr] at h; cases h
  | ok p =>
    rw [hr] at h
    exact hf p.1 (hx d p.1 p.2 hr) p.2 r d' h

theorem Ok.map {α β : Type} {P : β → Prop} {Q : α → Prop} {x : SpecM α} {f : α → β}
    (hx : Ok Q x) (hf : ∀ a, Q a → P (f a)) : Ok P (f <$> x) := by
  rw [map_eq_pure_bind]
  exact Ok.bind hx fun a ha => Ok.pure (hf a ha)

theorem Ok.throw {α : Type} {P : α → Prop} (e : String) : Ok P (throw e : SpecM α) := by
  intro d r d' h
  cases h

theorem Ok.mono {α : Type} {P Q : α → Prop} {x : SpecM α} (h : Ok P x) (hpq : ∀ a, P a → Q a) :
    Ok Q x := fun d r d' hx => hpq r (h d r d' hx)

/-- The evaluator folds `c` under `env` to a constant, with no diagnostic. -/
def Det (env : List (String × CondValue)) (l : List Cond) : Prop :=
  ∀ c ∈ l, ∃ b, specEval env c = Pure.pure (CondResult.ofBool b)

theorem det_append {env : List (String × CondValue)} {a b : List Cond} :
    Det env (a ++ b) ↔ Det env a ∧ Det env b := by
  simp only [Det, List.mem_append, or_imp, forall_and]

/-- One step of an `Ok` goal: a bind or map on a known walk, or the final `pure`. -/
macro "ok_known" : tactic => `(tactic| first
  | assumption
  | (apply And.left; assumption)
  | (apply And.right; assumption))

macro "ok_step" : tactic => `(tactic| first
  | exact Ok.throw _
  | (refine Ok.bind (by ok_known) (fun _ _ => ?_))
  | (refine Ok.map (by ok_known) (fun _ _ => ?_))
  | (refine Ok.pure ?_))

section
variable (env : List (String × CondValue))

theorem occInstrs_append (a b : List (Instr Loc)) : occInstrs (a ++ b) = occInstrs a ++ occInstrs b := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [occInstrs, ih]

/-- A non-`#[if]` instruction: its statement and expression walks are its description's. -/
theorem desc_stmt {d : InstrDesc Loc} (hd : Ok (fun r => occDesc r = []) (specDesc env d))
    (hnot : ∀ c t e, d ≠ .ifAnnotation c t e) :
    Ok (fun r => occDesc r = []) (specDesc env d) ∧
    ∀ info hints, Ok (fun r => occInstrs r = []) (specInstr env (.mk d info hints)) ∧
      Ok (fun r => occInstr r = []) (specOne env (.mk d info hints)) := by
  refine ⟨hd, fun info hints => ⟨?_, ?_⟩⟩
  · rw [specInstr.eq_def]
    split
    · simp_all
    · simp only [Instr.mk.injEq] at *
      obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›
      exact Ok.bind hd fun a ha => Ok.pure (by simp [occInstrs, occInstr, ha])
  · rw [specOne.eq_def]
    split
    · simp_all
    · simp only [Instr.mk.injEq] at *
      obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›
      exact Ok.bind hd fun a ha => Ok.pure (by simp [occInstr, ha])

theorem resolve_instr (y : Instr Loc) : Det env (occInstr y) →
    Ok (fun r => occInstrs r = []) (specInstr env y) ∧ Ok (fun r => occInstr r = []) (specOne env y) := by
  apply Instr.rec
    (motive_1 := fun d => Det env (occDesc d) →
      Ok (fun r => occDesc r = []) (specDesc env d) ∧
      ∀ info hints, Ok (fun r => occInstrs r = []) (specInstr env (.mk d info hints)) ∧
        Ok (fun r => occInstr r = []) (specOne env (.mk d info hints)))
    (motive_2 := fun y => Det env (occInstr y) →
      Ok (fun r => occInstrs r = []) (specInstr env y) ∧ Ok (fun r => occInstr r = []) (specOne env y))
    (motive_3 := fun a => Det env (occArm a) → ∀ rest : List (TryCatchArm Loc),
      Ok (fun r => occArms r = []) (specArms env rest) →
      Ok (fun r => occArms r = []) (specArms env (a :: rest)))
    (motive_4 := fun b => Det env (occBlock b) →
      Ok (fun r => occBlock r = []) (specBody env b) ∧
      Ok (fun r => occInstrs r = []) (specBodyInstrs env b))
    (motive_5 := fun o => Det env (occOptInstr o) →
      Ok (fun r => occOptInstr r = []) (specOneOpt env o))
    (motive_6 := fun o => Det env (occOptBlock o) →
      Ok (fun r => occOptBlock r = []) (specBodyOpt env o) ∧
      Ok (fun r => occInstrs r = [])
        (match o with | some e => specBodyInstrs env e | none => Pure.pure []))
    (motive_7 := fun bs => Det env (occNamedBlocks bs) →
      Ok (fun r => occNamedBlocks r = []) (specLabelledBodies env bs))
    (motive_8 := fun as => Det env (occArms as) → Ok (fun r => occArms r = []) (specArms env as))
    (motive_9 := fun is => Det env (occInstrs is) →
      Ok (fun r => occInstrs r = []) (specInstrs env is) ∧
      Ok (fun r => occInstrs r = []) (specOnes env is))
    (motive_10 := fun fs => Det env (occInits fs) →
      Ok (fun r => occInits r = []) (specStructFields env fs))
    (motive_11 := fun as => Det env (occMatchArms as) →
      Ok (fun r => occMatchArms r = []) (specMatchArms env as))
    (motive_12 := fun p => Det env (occBlock p.2) → Ok (fun r => occBlock r = []) (specBody env p.2))
    (motive_13 := fun p => Det env (occOptInstr p.2) →
      Ok (fun r => occOptInstr r = []) (specOneOpt env p.2))
    (motive_14 := fun p => Det env (occBlock p.2) → Ok (fun r => occBlock r = []) (specBody env p.2))
  case ifAnnotation =>
    intro c t e iht ihe h
    obtain ⟨b, hb⟩ := h c (by simp [occDesc])
    have ht := iht (fun x hx => h x (by simp [occDesc, hx]))
    have he := ihe (fun x hx => h x (by simp [occDesc, hx]))
    refine ⟨?_, fun info hints => ⟨?_, ?_⟩⟩
    · rw [specDesc.eq_def]; exact Ok.throw _
    · rw [specInstr.eq_def]
      simp only [hb, pure_bind]
      cases b
      · exact he.2
      · exact ht.2
    · rw [specOne.eq_def]; exact Ok.throw _
  all_goals intros
  all_goals simp only [occDesc, occInstr, occArm, occBlock, occOptInstr, occOptBlock,
    occNamedBlocks, occArms, occInstrs, occInits, occMatchArms, det_append] at *
  all_goals (try simp_all only [true_implies])
  all_goals first
    | (apply desc_stmt env
       · rw [specDesc.eq_def]; try simp only []
         repeat ok_step
         all_goals (simp only [occDesc] <;> simp_all)
       · intros; simp)
    | skip
  all_goals (try simp only [specBody, specBodyInstrs, specBodyOpt, specOneOpt, specInstrs, specOnes,
    specLabelledBodies, specArms, specStructFields, specMatchArms])
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (repeat ok_step)
  all_goals simp_all [occArm, occBlock, occOptInstr, occOptBlock,
    occNamedBlocks, occArms, occInstrs, occInits, occMatchArms, occInstrs_append]

end

/-! ## Fields -/

section
variable (env : List (String × CondValue))

theorem resolve_instrs (is : List (Instr Loc)) (h : Det env (occInstrs is)) :
    Ok (fun r => occInstrs r = []) (specInstrs env is) := by
  induction is with
  | nil => exact Ok.pure rfl
  | cons i is ih =>
    simp only [occInstrs, det_append] at h
    simp only [specInstrs]
    exact Ok.bind (resolve_instr env i h.1).1 fun a ha => Ok.bind (ih h.2) fun b hb =>
      Ok.pure (by simp [occInstrs_append, ha, hb])

theorem resolve_attrs (as : List Attribute) (h : Det env (occAttrs as))
    (hv : occAttrValues as = []) : Ok (fun r => occAttrs r = []) (specAttrs env as) := by
  induction as with
  | nil => exact Ok.pure rfl
  | cons a as ih =>
    simp only [occAttrs, List.flatMap_cons, det_append] at h
    simp only [occAttrValues, List.flatMap_cons, List.append_eq_nil_iff] at hv
    have ih' := ih h.2 hv.2
    simp only [occAttrs] at ih'
    obtain ⟨n, v, gd, sp⟩ := a
    simp only [occAttr] at h hv
    cases gd with
    | none =>
      simp only [specAttrs, pure_bind]
      exact Ok.bind ih' fun b hb => Ok.pure (by simp_all [occAttrs, occAttr])
    | some c =>
      obtain ⟨bv, hb⟩ := h.1 c.desc (by simp)
      simp only [specAttrs, hb, pure_bind]
      cases bv
      · exact Ok.bind ih' fun b hb' => Ok.pure (by simp_all [occAttrs, occAttr])
      · exact Ok.bind ih' fun b hb' => Ok.pure (by simp_all [occAttrs, occAttr])

theorem resolve_decl (d : Located ImportDecl) (h : Det env (occDecl d))
    (hv : occAttrValues d.desc.attributes = []) :
    Ok (fun r => occDecl r = []) (specDecl env d) := by
  obtain ⟨⟨x, k, as⟩, l⟩ := d
  simp only [specDecl]
  exact Ok.bind (resolve_attrs env as h hv) fun a ha => Ok.pure (by simpa [occDecl] using ha)

theorem resolve_decls (ds : List (Located ImportDecl)) (h : Det env (occDecls ds))
    (hv : ds.flatMap (occAttrValues ·.desc.attributes) = []) :
    Ok (fun r => occDecls r = []) (ds.mapM (specDecl env)) := by
  induction ds with
  | nil => exact Ok.pure rfl
  | cons d ds ih =>
    simp only [occDecls, List.flatMap_cons, det_append] at h
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at hv
    simp only [List.mapM_cons]
    exact Ok.bind (resolve_decl env d h.1 hv.1) fun a ha => Ok.bind (ih h.2 hv.2) fun b hb =>
      Ok.pure (by simp_all [occDecls])

theorem occLocatedFields_append (a b : List (Located (ModuleField Loc))) :
    occLocatedFields (a ++ b) = occLocatedFields a ++ occLocatedFields b := by
  induction a with
  | nil => rfl
  | cons f a ih => simp [occLocatedFields, ih]

theorem resolve_field (f : ModuleField Loc) : Det env (occField f) → occUnwalkedField f = [] →
    ∀ loc, Ok (fun r => occLocatedFields r = []) (specField env ⟨f, loc⟩) := by
  apply ModuleField.rec
    (motive_1 := fun f => Det env (occField f) → occUnwalkedField f = [] →
      ∀ loc, Ok (fun r => occLocatedFields r = []) (specField env ⟨f, loc⟩))
    (motive_2 := fun b => Det env (occFieldBlock b) → occUnwalkedFieldBlock b = [] →
      Ok (fun r => occLocatedFields r = []) (specFieldsBody env b) ∧
      Ok (fun r => occFieldBlock r = []) (specFieldsLocated env b))
    (motive_3 := fun o => Det env (occOptFieldBlock o) → occUnwalkedOptFieldBlock o = [] →
      Ok (fun r => occOptFieldBlock r = []) (specFieldsOpt env o) ∧
      Ok (fun r => occLocatedFields r = [])
        (match o with | some e => specFieldsBody env e | none => Pure.pure []))
    (motive_4 := fun fs => Det env (occLocatedFields fs) → occUnwalkedLocatedFields fs = [] →
      Ok (fun r => occLocatedFields r = []) (specFields env fs))
    (motive_5 := fun f => Det env (occLocatedField f) → occUnwalkedField f.desc = [] →
      Ok (fun r => occLocatedFields r = []) (specField env f))
  case conditional =>
    intro c th el iht ihe h hu loc
    obtain ⟨b, hb⟩ := h c (by simp [occField])
    simp only [occUnwalkedField, List.append_eq_nil_iff] at hu
    have ht := iht (fun x hx => h x (by simp [occField, hx])) hu.1
    have he := ihe (fun x hx => h x (by simp [occField, hx])) hu.2
    rw [specField.eq_def]
    simp only [hb, pure_bind]
    cases b
    · exact he.2
    · exact ht.1
  case func =>
    intro n t sg body a h hu loc
    obtain ⟨l, is⟩ := body
    simp only [occField, det_append] at h
    simp only [occUnwalkedField] at hu
    simp only [specField]
    exact Ok.bind (resolve_instrs env is h.1) fun x hx => Ok.bind (resolve_attrs env a h.2 hu)
      fun y hy => Ok.pure (by simp [occLocatedFields, occLocatedField, occField, hx, hy])
  case global =>
    intro n mu t i a h hu loc
    simp only [occField, det_append] at h
    simp only [occUnwalkedField] at hu
    simp only [specField]
    exact Ok.bind (resolve_instr env i h.1).2 fun x hx => Ok.bind (resolve_attrs env a h.2 hu)
      fun y hy => Ok.pure (by simp_all [occLocatedFields, occLocatedField, occField])
  case tag =>
    intro n t sg a h hu loc
    simp only [occField] at h
    simp only [occUnwalkedField] at hu
    simp only [specField]
    exact Ok.bind (resolve_attrs env a h hu) fun y hy => Ok.pure (by simp_all [occLocatedFields, occLocatedField, occField])
  case memory =>
    intro n at_ l p sh d a h hu loc
    simp only [occField, det_append] at h
    simp only [occUnwalkedField, List.append_eq_nil_iff] at hu
    simp only [specField]
    exact Ok.bind (resolve_attrs env a h.2 hu.2) fun y hy =>
      Ok.pure (by simp [occLocatedFields, occLocatedField, occField, hu.1, hy])
  case data =>
    intro n md i a h hu loc
    simp only [occUnwalkedField, List.append_eq_nil_iff] at hu
    simp only [specField]
    exact Ok.pure (by simp [occLocatedFields, occLocatedField, occField, hu.1, hu.2])
  case table =>
    intro n at_ r l i a h hu loc
    simp only [occField, det_append] at h
    simp only [occUnwalkedField, List.append_eq_nil_iff] at hu
    simp only [specField]
    exact Ok.bind (resolve_attrs env a h.2 hu.2) fun y hy =>
      Ok.pure (by simp [occLocatedFields, occLocatedField, occField, hu.1, hy])
  case elem =>
    intro n r md i a h hu loc
    simp only [occUnwalkedField, List.append_eq_nil_iff] at hu
    simp only [specField]
    exact Ok.pure (by simp [occLocatedFields, occLocatedField, occField, hu.1.1, hu.1.2, hu.2])
  case import_ =>
    intro md d h hu loc
    simp only [occField] at h
    simp only [occUnwalkedField] at hu
    simp only [specField]
    exact Ok.bind (resolve_decl env d h hu) fun y hy =>
      Ok.pure (by simp [occLocatedFields, occLocatedField, occField, hy])
  case importGroup =>
    intro md ds h hu loc
    simp only [occField] at h
    simp only [occUnwalkedField] at hu
    simp only [specField]
    exact Ok.bind (resolve_decls env ds h hu) fun y hy =>
      Ok.pure (by simp [occLocatedFields, occLocatedField, occField, hy])
  case moduleAnnotation =>
    intro a h hu loc
    simp only [specField]
    exact Ok.bind (Q := fun _ => True) (fun _ _ _ _ => trivial) fun y _ =>
      Ok.pure (by simp [occLocatedFields, occLocatedField, occField])
  case type_ =>
    intro r h hu loc
    simp only [specField]
    exact Ok.pure (by simp [occLocatedFields, occLocatedField, occField])
  case typeAlias =>
    intro n t h hu loc
    simp only [specField]
    exact Ok.pure (by simp [occLocatedFields, occLocatedField, occField])
  all_goals intros
  all_goals simp only [occFieldBlock, occOptFieldBlock, occLocatedFields, occLocatedField,
    occUnwalkedFieldBlock, occUnwalkedOptFieldBlock, occUnwalkedLocatedFields, det_append,
    List.append_eq_nil_iff] at *
  all_goals (try simp_all only [true_implies])
  all_goals (try simp only [specFields, specFieldsBody, specFieldsLocated, specFieldsOpt])
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (repeat ok_step)
  all_goals first
    | ok_known
    | simp_all [occOptFieldBlock, occLocatedFields, occLocatedFields_append]

end

section
variable (env : List (String × CondValue))

theorem resolve_fields (fs : List (Located (ModuleField Loc))) (h : Det env (occLocatedFields fs))
    (hu : occUnwalkedLocatedFields fs = []) :
    Ok (fun r => occLocatedFields r = []) (specFields env fs) := by
  induction fs with
  | nil => simp only [specFields]; exact Ok.pure rfl
  | cons f fs ih =>
    obtain ⟨f, l⟩ := f
    simp only [occLocatedFields, occLocatedField, det_append] at h
    simp only [occUnwalkedLocatedFields, List.append_eq_nil_iff] at hu
    simp only [specFields]
    exact Ok.bind (resolve_field env f h.1 hu.1 l) fun a ha => Ok.bind (ih h.2 hu.2) fun b hb =>
      Ok.pure (by simp [occLocatedFields_append, ha, hb])

/-- Specialization under bindings that fold every collected condition leaves none. -/
theorem specialize_resolves {m m' : Module Loc} (henv : env ≠ []) (h : Det env (collect m))
    (hu : occUnwalkedModule m = []) (hs : specialize env m = .ok m') : collect m' = [] := by
  rw [Outcomes.collect_eq_occModule] at h ⊢
  have hok := resolve_fields env m h hu
  have h1 : env.isEmpty = false := by cases env <;> simp_all
  simp only [specialize, h1, Bool.false_eq_true, ↓reduceIte] at hs
  cases hr : (specFields env m).run #[] with
  | error e => rw [hr] at hs; cases hs
  | ok p =>
    obtain ⟨r, diags⟩ := p
    rw [hr] at hs
    simp only [bind, Except.bind] at hs
    split at hs
    · injection hs with hs
      subst hs
      exact hok #[] r diags hr
    · cases hs

/-- **A full assignment resolves every condition**: specialization under a full `-D`
assignment of the scanned variables, where it walks every collected condition, leaves no
open condition. -/
theorem specialize_full_resolves {m m' : Module Loc} {vs : Vars}
    (hscan : (collect m).foldlM scan [] = .ok vs) (hA : Assigns vs env) (henv : env ≠ [])
    (hu : occUnwalkedModule m = []) (hs : specialize env m = .ok m') : collect m' = [] := by
  apply specialize_resolves env henv _ hu hs
  intro c hc
  exact ⟨_, Bridge.specEval_of_run
    (Complete.evalCondM_agrees hA (Complete.wellFormed_of_scan hscan c hc))⟩

end

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.Resolve
