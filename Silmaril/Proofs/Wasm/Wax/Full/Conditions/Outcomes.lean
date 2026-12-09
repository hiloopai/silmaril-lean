module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs

@[expose] public section

/-! # Proofs: equal guard outcomes, equal specialization

Proofs of the outcome theorems of `Silmaril.Wasm.Wax.Full.Conditions.Thms`. The
instruction syntax is handled by one `Instr.rec` induction (fourteen motives) per
property and module fields by `ModuleField.rec`, as in `Relocate`: once for the collector
(`collect`'s state monad prepends exactly the occurrences), once for the pure rewriting
(agreement on the occurrences gives the same result). The exploration loop `explore` is
handled by induction on the combination numbers, with the invariant that `seen` holds
exactly the kept outcome vectors. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.Outcomes

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-- The collector `collect` runs. -/
abbrev gc : Cond → StateM (List Cond) Cond := fun c => do modify (c :: ·); pure c

theorem instr_collect (y : Instr Loc) (s : List Cond) :
    (mapInstrM gc y).run s = pure (y, (occInstr y).reverse ++ s) := by
  revert s
  apply Instr.rec
    (motive_1 := fun d => ∀ s, (mapDescM gc d).run s = pure (d, (occDesc d).reverse ++ s))
    (motive_2 := fun y => ∀ s, (mapInstrM gc y).run s = pure (y, (occInstr y).reverse ++ s))
    (motive_3 := fun a => ∀ s, (mapArmM gc a).run s = pure (a, (occArm a).reverse ++ s))
    (motive_4 := fun b => ∀ s, (mapBlockM gc b).run s = pure (b, (occBlock b).reverse ++ s))
    (motive_5 := fun o => ∀ s, (mapOptInstrM gc o).run s = pure (o, (occOptInstr o).reverse ++ s))
    (motive_6 := fun o => ∀ s, (mapOptBlockM gc o).run s = pure (o, (occOptBlock o).reverse ++ s))
    (motive_7 := fun bs => ∀ s,
      (mapNamedBlocksM gc bs).run s = pure (bs, (occNamedBlocks bs).reverse ++ s))
    (motive_8 := fun as => ∀ s, (mapArmsM gc as).run s = pure (as, (occArms as).reverse ++ s))
    (motive_9 := fun is => ∀ s, (mapInstrsM gc is).run s = pure (is, (occInstrs is).reverse ++ s))
    (motive_10 := fun fs => ∀ s, (mapInitsM gc fs).run s = pure (fs, (occInits fs).reverse ++ s))
    (motive_11 := fun as => ∀ s,
      (mapMatchArmsM gc as).run s = pure (as, (occMatchArms as).reverse ++ s))
    (motive_12 := fun p => ∀ s, (mapBlockM gc p.2).run s = pure (p.2, (occBlock p.2).reverse ++ s))
    (motive_13 := fun p => ∀ s,
      (mapOptInstrM gc p.2).run s = pure (p.2, (occOptInstr p.2).reverse ++ s))
    (motive_14 := fun p => ∀ s, (mapBlockM gc p.2).run s = pure (p.2, (occBlock p.2).reverse ++ s))
  all_goals intros
  all_goals
    simp_all [mapInstrM, mapDescM, mapArmM, mapBlockM, mapOptInstrM, mapOptBlockM,
      mapNamedBlocksM, mapArmsM, mapInstrsM, mapInitsM, mapMatchArmsM,
      occInstr, occDesc, occArm, occBlock, occOptInstr, occOptBlock, occNamedBlocks, occArms,
      occInstrs, occInits, occMatchArms]

/-- The pure rewriting `mapModule` runs. -/
abbrev G (g : Cond → Cond) : Cond → Id Cond := fun c => pure (g c)

theorem instr_congr (g₁ g₂ : Cond → Cond) (y : Instr Loc) :
    (∀ c ∈ occInstr y, g₁ c = g₂ c) → mapInstrM (M := Id) (G g₁) y = mapInstrM (G g₂) y := by
  apply Instr.rec
    (motive_1 := fun d => (∀ c ∈ occDesc d, g₁ c = g₂ c) →
      mapDescM (M := Id) (G g₁) d = mapDescM (G g₂) d)
    (motive_2 := fun y => (∀ c ∈ occInstr y, g₁ c = g₂ c) →
      mapInstrM (M := Id) (G g₁) y = mapInstrM (G g₂) y)
    (motive_3 := fun a => (∀ c ∈ occArm a, g₁ c = g₂ c) →
      mapArmM (M := Id) (G g₁) a = mapArmM (G g₂) a)
    (motive_4 := fun b => (∀ c ∈ occBlock b, g₁ c = g₂ c) →
      mapBlockM (M := Id) (G g₁) b = mapBlockM (G g₂) b)
    (motive_5 := fun o => (∀ c ∈ occOptInstr o, g₁ c = g₂ c) →
      mapOptInstrM (M := Id) (G g₁) o = mapOptInstrM (G g₂) o)
    (motive_6 := fun o => (∀ c ∈ occOptBlock o, g₁ c = g₂ c) →
      mapOptBlockM (M := Id) (G g₁) o = mapOptBlockM (G g₂) o)
    (motive_7 := fun bs => (∀ c ∈ occNamedBlocks bs, g₁ c = g₂ c) →
      mapNamedBlocksM (M := Id) (G g₁) bs = mapNamedBlocksM (G g₂) bs)
    (motive_8 := fun as => (∀ c ∈ occArms as, g₁ c = g₂ c) →
      mapArmsM (M := Id) (G g₁) as = mapArmsM (G g₂) as)
    (motive_9 := fun is => (∀ c ∈ occInstrs is, g₁ c = g₂ c) →
      mapInstrsM (M := Id) (G g₁) is = mapInstrsM (G g₂) is)
    (motive_10 := fun fs => (∀ c ∈ occInits fs, g₁ c = g₂ c) →
      mapInitsM (M := Id) (G g₁) fs = mapInitsM (G g₂) fs)
    (motive_11 := fun as => (∀ c ∈ occMatchArms as, g₁ c = g₂ c) →
      mapMatchArmsM (M := Id) (G g₁) as = mapMatchArmsM (G g₂) as)
    (motive_12 := fun p => (∀ c ∈ occBlock p.2, g₁ c = g₂ c) →
      mapBlockM (M := Id) (G g₁) p.2 = mapBlockM (G g₂) p.2)
    (motive_13 := fun p => (∀ c ∈ occOptInstr p.2, g₁ c = g₂ c) →
      mapOptInstrM (M := Id) (G g₁) p.2 = mapOptInstrM (G g₂) p.2)
    (motive_14 := fun p => (∀ c ∈ occBlock p.2, g₁ c = g₂ c) →
      mapBlockM (M := Id) (G g₁) p.2 = mapBlockM (G g₂) p.2)
  all_goals intros
  all_goals
    simp_all [mapInstrM, mapDescM, mapArmM, mapBlockM, mapOptInstrM, mapOptBlockM,
      mapNamedBlocksM, mapArmsM, mapInstrsM, mapInitsM, mapMatchArmsM,
      occInstr, occDesc, occArm, occBlock, occOptInstr, occOptBlock, occNamedBlocks, occArms,
      occInstrs, occInits, occMatchArms, or_imp, forall_and]

/-! ## Instruction lists and options -/

theorem instrs_collect (is : List (Instr Loc)) (s : List Cond) :
    (mapInstrsM gc is).run s = pure (is, (occInstrs is).reverse ++ s) := by
  induction is generalizing s with
  | nil => simp [mapInstrsM, occInstrs]
  | cons i is ih => simp [mapInstrsM, occInstrs, instr_collect, ih]

theorem optInstr_collect (o : Option (Instr Loc)) (s : List Cond) :
    (mapOptInstrM gc o).run s = pure (o, (occOptInstr o).reverse ++ s) := by
  cases o <;> simp [mapOptInstrM, occOptInstr, instr_collect]

theorem instrs_congr (g₁ g₂ : Cond → Cond) (is : List (Instr Loc))
    (h : ∀ c ∈ occInstrs is, g₁ c = g₂ c) :
    mapInstrsM (M := Id) (G g₁) is = mapInstrsM (G g₂) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [occInstrs, List.mem_append, or_imp, forall_and] at h
    simp [mapInstrsM, instr_congr g₁ g₂ i h.1, ih h.2]

theorem optInstr_congr (g₁ g₂ : Cond → Cond) (o : Option (Instr Loc))
    (h : ∀ c ∈ occOptInstr o, g₁ c = g₂ c) :
    mapOptInstrM (M := Id) (G g₁) o = mapOptInstrM (G g₂) o := by
  cases o with
  | none => rfl
  | some i => simp [mapOptInstrM, instr_congr g₁ g₂ i h]

/-! ## Attributes, declarations, segments -/

theorem attr_collect (a : Attribute) (s : List Cond) :
    (mapAttrM gc a).run s = pure (a, (occAttr a).reverse ++ s) := by
  rcases a with ⟨n, v, gd, sp⟩
  cases gd <;> simp [mapAttrM, occAttr, optInstr_collect]

theorem attrs_collect (as : List Attribute) (s : List Cond) :
    (mapAttrsM gc as).run s = pure (as, (occAttrs as).reverse ++ s) := by
  induction as generalizing s with
  | nil => simp [mapAttrsM, occAttrs]
  | cons a as ih =>
    simp only [occAttrs] at ih
    simp [mapAttrsM, occAttrs, attr_collect, ih]

theorem decl_collect (d : Located ImportDecl) (s : List Cond) :
    (mapDeclM gc d).run s = pure (d, (occDecl d).reverse ++ s) := by
  rcases d with ⟨⟨x, k, as⟩, l⟩
  simp [mapDeclM, occDecl, attrs_collect]

theorem decls_collect (ds : List (Located ImportDecl)) (s : List Cond) :
    (mapDeclsM gc ds).run s = pure (ds, (occDecls ds).reverse ++ s) := by
  induction ds generalizing s with
  | nil => simp [mapDeclsM, occDecls]
  | cons d ds ih =>
    simp only [occDecls] at ih
    simp [mapDeclsM, occDecls, decl_collect, ih]

theorem memData_collect (ds : List (MemData Loc)) (s : List Cond) :
    (mapMemDataM gc ds).run s = pure (ds, (occMemData ds).reverse ++ s) := by
  induction ds generalizing s with
  | nil => simp [mapMemDataM, occMemData]
  | cons d ds ih =>
    simp only [occMemData] at ih
    simp [mapMemDataM, occMemData, instr_collect, ih]

theorem dataMode_collect (md : DataMode Loc) (s : List Cond) :
    (mapDataModeM gc md).run s = pure (md, (occDataMode md).reverse ++ s) := by
  cases md <;> simp [mapDataModeM, occDataMode, instr_collect]

theorem elemMode_collect (md : ElemMode Loc) (s : List Cond) :
    (mapElemModeM gc md).run s = pure (md, (occElemMode md).reverse ++ s) := by
  cases md <;> simp [mapElemModeM, occElemMode, instr_collect]

theorem attr_congr (g₁ g₂ : Cond → Cond) (a : Attribute) (h : ∀ c ∈ occAttr a, g₁ c = g₂ c) :
    mapAttrM (M := Id) (G g₁) a = mapAttrM (G g₂) a := by
  rcases a with ⟨n, v, gd, sp⟩
  simp only [occAttr, List.mem_append, or_imp, forall_and] at h
  cases gd <;> simp_all [mapAttrM, optInstr_congr g₁ g₂ v h.1]

theorem attrs_congr (g₁ g₂ : Cond → Cond) (as : List Attribute)
    (h : ∀ c ∈ occAttrs as, g₁ c = g₂ c) :
    mapAttrsM (M := Id) (G g₁) as = mapAttrsM (G g₂) as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [occAttrs, List.flatMap_cons, List.mem_append, or_imp, forall_and] at h ih
    simp [mapAttrsM, attr_congr g₁ g₂ a h.1, ih h.2]

theorem decl_congr (g₁ g₂ : Cond → Cond) (d : Located ImportDecl)
    (h : ∀ c ∈ occDecl d, g₁ c = g₂ c) :
    mapDeclM (M := Id) (G g₁) d = mapDeclM (G g₂) d := by
  simp [mapDeclM, attrs_congr g₁ g₂ _ h]

theorem decls_congr (g₁ g₂ : Cond → Cond) (ds : List (Located ImportDecl))
    (h : ∀ c ∈ occDecls ds, g₁ c = g₂ c) :
    mapDeclsM (M := Id) (G g₁) ds = mapDeclsM (G g₂) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [occDecls, List.flatMap_cons, List.mem_append, or_imp, forall_and] at h
    simp only [occDecls] at ih
    simp [mapDeclsM, decl_congr g₁ g₂ d h.1, ih h.2]

theorem memData_congr (g₁ g₂ : Cond → Cond) (ds : List (MemData Loc))
    (h : ∀ c ∈ occMemData ds, g₁ c = g₂ c) :
    mapMemDataM (M := Id) (G g₁) ds = mapMemDataM (G g₂) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [occMemData, List.flatMap_cons, List.mem_append, or_imp, forall_and] at h ih
    simp [mapMemDataM, instr_congr g₁ g₂ _ h.1, ih h.2]

theorem dataMode_congr (g₁ g₂ : Cond → Cond) (md : DataMode Loc)
    (h : ∀ c ∈ occDataMode md, g₁ c = g₂ c) :
    mapDataModeM (M := Id) (G g₁) md = mapDataModeM (G g₂) md := by
  cases md with
  | passive => rfl
  | active x o => simp [mapDataModeM, instr_congr g₁ g₂ o h]

theorem elemMode_congr (g₁ g₂ : Cond → Cond) (md : ElemMode Loc)
    (h : ∀ c ∈ occElemMode md, g₁ c = g₂ c) :
    mapElemModeM (M := Id) (G g₁) md = mapElemModeM (G g₂) md := by
  cases md with
  | passive => rfl
  | active x o => simp [mapElemModeM, instr_congr g₁ g₂ o h]

/-! ## Module fields -/

theorem field_collect (f : ModuleField Loc) (s : List Cond) :
    (mapFieldM gc f).run s = pure (f, (occField f).reverse ++ s) := by
  revert s
  apply ModuleField.rec
    (motive_1 := fun f => ∀ s, (mapFieldM gc f).run s = pure (f, (occField f).reverse ++ s))
    (motive_2 := fun b => ∀ s,
      (mapFieldBlockM gc b).run s = pure (b, (occFieldBlock b).reverse ++ s))
    (motive_3 := fun o => ∀ s,
      (mapOptFieldBlockM gc o).run s = pure (o, (occOptFieldBlock o).reverse ++ s))
    (motive_4 := fun fs => ∀ s,
      (mapLocatedFieldsM gc fs).run s = pure (fs, (occLocatedFields fs).reverse ++ s))
    (motive_5 := fun f => ∀ s,
      (mapLocatedFieldM gc f).run s = pure (f, (occLocatedField f).reverse ++ s))
  all_goals intros
  all_goals
    simp_all [mapFieldM, mapFieldBlockM, mapOptFieldBlockM, mapLocatedFieldsM,
      mapLocatedFieldM, occField, occFieldBlock, occOptFieldBlock, occLocatedFields,
      occLocatedField, instrs_collect, instr_collect, optInstr_collect, attrs_collect,
      decl_collect, decls_collect, memData_collect, dataMode_collect, elemMode_collect]

theorem fields_collect (fs : List (Located (ModuleField Loc))) (s : List Cond) :
    (mapLocatedFieldsM gc fs).run s = pure (fs, (occLocatedFields fs).reverse ++ s) := by
  induction fs generalizing s with
  | nil => simp [mapLocatedFieldsM, occLocatedFields]
  | cons f fs ih =>
    rcases f with ⟨f, l⟩
    simp [mapLocatedFieldsM, mapLocatedFieldM, occLocatedFields, occLocatedField,
      field_collect, ih]

theorem field_congr (g₁ g₂ : Cond → Cond) (f : ModuleField Loc) :
    (∀ c ∈ occField f, g₁ c = g₂ c) → mapFieldM (M := Id) (G g₁) f = mapFieldM (G g₂) f := by
  apply ModuleField.rec
    (motive_1 := fun f => (∀ c ∈ occField f, g₁ c = g₂ c) →
      mapFieldM (M := Id) (G g₁) f = mapFieldM (G g₂) f)
    (motive_2 := fun b => (∀ c ∈ occFieldBlock b, g₁ c = g₂ c) →
      mapFieldBlockM (M := Id) (G g₁) b = mapFieldBlockM (G g₂) b)
    (motive_3 := fun o => (∀ c ∈ occOptFieldBlock o, g₁ c = g₂ c) →
      mapOptFieldBlockM (M := Id) (G g₁) o = mapOptFieldBlockM (G g₂) o)
    (motive_4 := fun fs => (∀ c ∈ occLocatedFields fs, g₁ c = g₂ c) →
      mapLocatedFieldsM (M := Id) (G g₁) fs = mapLocatedFieldsM (G g₂) fs)
    (motive_5 := fun f => (∀ c ∈ occLocatedField f, g₁ c = g₂ c) →
      mapLocatedFieldM (M := Id) (G g₁) f = mapLocatedFieldM (G g₂) f)
  all_goals intros
  all_goals simp only [occField, occFieldBlock, occOptFieldBlock, occLocatedFields,
    occLocatedField, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at *
  all_goals
    simp_all [mapFieldM, mapFieldBlockM, mapOptFieldBlockM, mapLocatedFieldsM,
      mapLocatedFieldM, instrs_congr g₁ g₂, instr_congr g₁ g₂, optInstr_congr g₁ g₂,
      attrs_congr g₁ g₂, decl_congr g₁ g₂, decls_congr g₁ g₂, memData_congr g₁ g₂,
      dataMode_congr g₁ g₂, elemMode_congr g₁ g₂]

theorem fields_congr (g₁ g₂ : Cond → Cond) (fs : List (Located (ModuleField Loc)))
    (h : ∀ c ∈ occLocatedFields fs, g₁ c = g₂ c) :
    mapLocatedFieldsM (M := Id) (G g₁) fs = mapLocatedFieldsM (G g₂) fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨f, l⟩
    simp only [occLocatedFields, occLocatedField, List.mem_append, or_imp, forall_and] at h
    simp [mapLocatedFieldsM, mapLocatedFieldM, field_congr g₁ g₂ f h.1, ih h.2]

/-! ## `collect`, `mapModule`, `apply` -/

theorem collect_eq_occModule (m : Module Loc) : collect m = occModule m := by
  show ((mapLocatedFieldsM gc m).run []).2.reverse = occLocatedFields m
  rw [fields_collect]
  show ((occLocatedFields m).reverse ++ []).reverse = _
  simp

theorem mapModule_congr (g₁ g₂ : Cond → Cond) (m : Module Loc)
    (h : ∀ c ∈ collect m, g₁ c = g₂ c) : mapModule g₁ m = mapModule g₂ m := by
  rw [collect_eq_occModule] at h
  exact congrArg Id.run (fields_congr g₁ g₂ m h)

theorem apply_congr (vs : Vars) (ρ ρ' : Config) (m : Module Loc)
    (h : ∀ c ∈ collect m, eval vs ρ c = eval vs ρ' c) : apply vs ρ m = apply vs ρ' m :=
  mapModule_congr _ _ m fun c hc => by simp [h c hc]

theorem apply_eq_of_outcomes (vs : Vars) (ρ ρ' : Config) (m : Module Loc)
    (h : outcomes vs (collect m) ρ = outcomes vs (collect m) ρ') :
    apply vs ρ m = apply vs ρ' m :=
  apply_congr vs ρ ρ' m (List.map_inj_left.mp h)

/-! ## The exploration loop -/

section
variable (vs : Vars) (conds : List Cond) (cap : Nat)

/-- A kept combination: one of the enumerated ones. -/
def Src (N : Nat) (ρ : Config) : Prop := ∃ k < N, ρ = decode vs k

theorem explore_ok (N : Nat) (ks : List Nat) :
    ∀ (seen : Std.HashSet (List Bool)) (out : Array Config) (cs : List Config),
    (∀ v, seen.contains v = true ↔ v ∈ out.toList.map (outcomes vs conds)) →
    (out.toList.map (outcomes vs conds)).Nodup →
    (∀ ρ ∈ out.toList, Src vs N ρ) → (∀ k ∈ ks, k < N) → out.size ≤ cap →
    explore vs conds cap ks seen out = .ok cs →
    (∀ ρ ∈ out.toList, ρ ∈ cs) ∧
    (∀ k ∈ ks, ∃ ρ ∈ cs, outcomes vs conds ρ = outcomes vs conds (decode vs k)) ∧
    (∀ ρ ∈ cs, Src vs N ρ) ∧ (cs.map (outcomes vs conds)).Nodup ∧ cs.length ≤ cap := by
  induction ks with
  | nil =>
    intro seen out cs _ hnd hsrc _ hcap h
    simp only [explore, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ h => h, by simp, hsrc, hnd, by simpa using hcap⟩
  | cons k ks ih =>
    intro seen out cs hinv hnd hsrc hks hcap h
    simp only [explore] at h
    have hk : k < N := hks k (by simp)
    have hks' : ∀ k ∈ ks, k < N := fun k' hk' => hks k' (by simp [hk'])
    by_cases hc : seen.contains (outcomes vs conds (decode vs k)) = true
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih seen out cs hinv hnd hsrc hks' hcap h
      refine ⟨h1, ?_, h3, h4, h5⟩
      intro k' hk'
      simp only [List.mem_cons] at hk'
      rcases hk' with rfl | hk'
      · obtain ⟨ρ, hρ, hv⟩ := List.mem_map.mp ((hinv _).mp hc)
        exact ⟨ρ, h1 ρ hρ, hv⟩
      · exact h2 k' hk'
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hsz : (out.push (decode vs k)).size > cap
      · simp only [hsz, ↓reduceIte] at h; cases h
      · simp only [hsz, ↓reduceIte] at h
        have hinv' : ∀ v, (seen.insert (outcomes vs conds (decode vs k))).contains v = true ↔
            v ∈ (out.push (decode vs k)).toList.map (outcomes vs conds) := by
          intro v
          rw [Std.HashSet.contains_insert]
          simp only [Bool.or_eq_true, beq_iff_eq, Array.toList_push, List.map_append,
            List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, hinv v]
          constructor
          · rintro (h | h) <;> simp [h]
          · rintro (h | h) <;> simp [h]
        have hnd' : ((out.push (decode vs k)).toList.map (outcomes vs conds)).Nodup := by
          simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
          refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          intro hab; subst hab
          exact hc ((hinv _).mpr ha)
        have hsrc' : ∀ ρ ∈ (out.push (decode vs k)).toList, Src vs N ρ := by
          intro ρ hρ
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hρ
          rcases hρ with hρ | rfl
          · exact hsrc ρ hρ
          · exact ⟨k, hk, rfl⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ :=
          ih _ _ cs hinv' hnd' hsrc' hks' (Nat.le_of_not_gt hsz) h
        refine ⟨fun ρ hρ => h1 ρ (by simp [hρ]), ?_, h3, h4, h5⟩
        intro k' hk'
        simp only [List.mem_cons] at hk'
        rcases hk' with rfl | hk'
        · exact ⟨decode vs k', h1 _ (by simp), rfl⟩
        · exact h2 k' hk'

theorem explore_cap (N : Nat) (ks : List Nat) :
    ∀ (seen : Std.HashSet (List Bool)) (out : Array Config) (n : Nat),
    (∀ v, seen.contains v = true ↔ v ∈ out.toList.map (outcomes vs conds)) →
    (out.toList.map (outcomes vs conds)).Nodup →
    (∀ ρ ∈ out.toList, Src vs N ρ) → (∀ k ∈ ks, k < N) → out.size ≤ cap →
    explore vs conds cap ks seen out = .error (.cap n) →
    ∃ l : List Config, l.length = n ∧ n = cap + 1 ∧ (∀ ρ ∈ l, Src vs N ρ) ∧
      (l.map (outcomes vs conds)).Nodup := by
  induction ks with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons k ks ih =>
    intro seen out n hinv hnd hsrc hks hcap h
    simp only [explore] at h
    have hk : k < N := hks k (by simp)
    have hks' : ∀ k ∈ ks, k < N := fun k' hk' => hks k' (by simp [hk'])
    by_cases hc : seen.contains (outcomes vs conds (decode vs k)) = true
    · simp only [hc, ↓reduceIte] at h
      exact ih seen out n hinv hnd hsrc hks' hcap h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hnd' : ((out.push (decode vs k)).toList.map (outcomes vs conds)).Nodup := by
        simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro hab; subst hab
        exact hc ((hinv _).mpr ha)
      have hsrc' : ∀ ρ ∈ (out.push (decode vs k)).toList, Src vs N ρ := by
        intro ρ hρ
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hρ
        rcases hρ with hρ | rfl
        · exact hsrc ρ hρ
        · exact ⟨k, hk, rfl⟩
      by_cases hsz : (out.push (decode vs k)).size > cap
      · simp only [hsz, ↓reduceIte, Except.error.injEq, Exit.cap.injEq] at h
        refine ⟨(out.push (decode vs k)).toList, by simp [← h], ?_, hsrc', hnd'⟩
        simp only [Array.size_push] at hsz h
        omega
      · simp only [hsz, ↓reduceIte] at h
        have hinv' : ∀ v, (seen.insert (outcomes vs conds (decode vs k))).contains v = true ↔
            v ∈ (out.push (decode vs k)).toList.map (outcomes vs conds) := by
          intro v
          rw [Std.HashSet.contains_insert]
          simp only [Bool.or_eq_true, beq_iff_eq, Array.toList_push, List.map_append,
            List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, hinv v]
          constructor
          · rintro (h | h) <;> simp [h]
          · rintro (h | h) <;> simp [h]
        exact ih _ _ n hinv' hnd' hsrc' hks' (Nat.le_of_not_gt hsz) h

end

theorem configurations_ok (vs : Vars) (conds : List Cond) (cap budget : Nat) (cs : List Config)
    (h : configurations vs conds cap budget = .ok cs) :
    combinations vs ≤ budget ∧
    (∀ k < combinations vs, ∃ ρ ∈ cs, outcomes vs conds ρ = outcomes vs conds (decode vs k)) ∧
    (∀ ρ ∈ cs, ∃ k < combinations vs, ρ = decode vs k) ∧
    (cs.map (outcomes vs conds)).Nodup ∧ cs.length ≤ cap := by
  simp only [configurations] at h
  by_cases hb : combinations vs > budget
  · simp only [hb, ↓reduceIte] at h; cases h
  · simp only [hb, ↓reduceIte] at h
    obtain ⟨_, h2, h3, h4, h5⟩ := explore_ok vs conds cap (combinations vs) _ _ _ cs
      (by simp) (by simp) (by simp) (fun k hk => List.mem_range.mp hk) (by simp) h
    exact ⟨Nat.le_of_not_gt hb, fun k hk => h2 k (List.mem_range.mpr hk), h3, h4, h5⟩

theorem configurations_budget (vs : Vars) (conds : List Cond) (cap budget n : Nat)
    (h : configurations vs conds cap budget = .error (.budget n)) :
    n = combinations vs ∧ budget < n := by
  simp only [configurations] at h
  by_cases hb : combinations vs > budget
  · simp only [hb, ↓reduceIte] at h
    simp only [Except.error.injEq, Exit.budget.injEq] at h
    exact ⟨h.symm, h ▸ hb⟩
  · simp only [hb, ↓reduceIte] at h
    exfalso
    -- `explore` never exits with `.budget`.
    suffices ∀ ks seen out, explore vs conds cap ks seen out ≠ .error (.budget n) from
      this _ _ _ h
    intro ks
    induction ks with
    | nil => intro _ _ h; cases h
    | cons k ks ih =>
      intro seen out h
      simp only [explore] at h
      split at h
      · exact ih _ _ h
      · split at h
        · cases h
        · exact ih _ _ h

theorem configurations_cap (vs : Vars) (conds : List Cond) (cap budget n : Nat)
    (h : configurations vs conds cap budget = .error (.cap n)) :
    combinations vs ≤ budget ∧ n = cap + 1 ∧
    ∃ l : List Config, l.length = n ∧ (∀ ρ ∈ l, ∃ k < combinations vs, ρ = decode vs k) ∧
      (l.map (outcomes vs conds)).Nodup := by
  simp only [configurations] at h
  by_cases hb : combinations vs > budget
  · simp only [hb, ↓reduceIte] at h; cases h
  · simp only [hb, ↓reduceIte] at h
    obtain ⟨l, h1, h2, h3, h4⟩ := explore_cap vs conds cap (combinations vs) _ _ _ n
      (by simp) (by simp) (by simp) (fun k hk => List.mem_range.mp hk) (by simp) h
    exact ⟨Nat.le_of_not_gt hb, h2, l, h1, h3, h4⟩

/-- Every enumerated combination's applied module is a kept representative's. -/
theorem apply_representative (vs : Vars) (m : Module Loc) (cap budget : Nat) (cs : List Config)
    (h : configurations vs (collect m) cap budget = .ok cs) (k : Nat) (hk : k < combinations vs) :
    ∃ ρ ∈ cs, apply vs (decode vs k) m = apply vs ρ m := by
  obtain ⟨_, h2, _⟩ := configurations_ok vs (collect m) cap budget cs h
  obtain ⟨ρ, hρ, hv⟩ := h2 k hk
  exact ⟨ρ, hρ, apply_eq_of_outcomes vs _ _ m hv.symm⟩

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.Outcomes
