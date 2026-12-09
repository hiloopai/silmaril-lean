module

public import Silmaril.Wasm.Wax.Equiv.Defs
public import Silmaril.Wasm.Wax.Elab.Defs

/-! # Proofs: the lowering respects sugar equivalence

See `Silmaril.Wasm.Wax.Equiv.Thms` for the statements.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Proofs

theorem desugarList_append : ∀ (a b : List Instr),
    desugarList (a ++ b) = desugarList a ++ desugarList b
  | [], _ => by simp [desugarList]
  | i :: is, b => by simp [desugarList, desugarList_append is b]

theorem desugar_lowerWhile (l : Option String) (c : Instr) (s : Option Instr) (b : List Instr) :
    desugar (lowerWhile l c s b) = lowerWhile l (desugar c) (desugarOpt s) (desugarList b) := by
  cases s <;> cases l <;>
    simp [lowerWhile, desugar, desugarList, desugarOpt, desugarOptList, desugarList_append]

theorem desugar_compoundExpansion (x : String) (op : Binop) (v : Instr) :
    desugar (compoundExpansion x op v) = compoundExpansion x op (desugar v) := by
  simp [compoundExpansion, desugar]

mutual
theorem step_desugar : ∀ (a b : Instr), Step a b → desugar a = desugar b
  | _, _, .while_ l c s b => by rw [desugar, desugar_lowerWhile]
  | _, _, .compound x op v => by rw [desugar, desugar_compoundExpansion]
  | _, _, .emptyBlock l b => by simp only [desugar, normBlockType]
  | _, _, .emptyLoop l b => by simp only [desugar, normBlockType]
  | _, _, .emptyIf l c a e => by simp only [desugar, normBlockType]
  | _, _, .block h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .loop h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .whileCond h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .whileStep h => by simp only [desugar, stepOpt_desugar _ _ h]
  | _, _, .whileBody h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .ifCond h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .ifThen h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .ifElse h => by simp only [desugar, desugarOptList, steps_desugar _ _ h]
  | _, _, .set (op := op) h => by
    cases op <;> simp only [desugar, compoundExpansion, step_desugar _ _ h]
  | _, _, .tee h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .callee h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .callArgs h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .tailCallee h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .tailCallArgs h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .cast h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .test h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .nonNull h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .struct h => by simp only [desugar, stepFields_desugar _ _ h]
  | _, _, .structGet h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .structSetL h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .structSetR h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arrayInit h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arrayLen h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arrayDefault h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arrayFixed h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .arrayGetA h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arrayGetI h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arraySetA h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arraySetI h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arraySetV h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .binopL h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .binopR h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .unop h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .let_ h => by simp only [desugar, stepOpt_desugar _ _ h]
  | _, _, .br h => by simp only [desugar, stepOpt_desugar _ _ h]
  | _, _, .brIf h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .brTable h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .brOnNull h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .brOnNonNull h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .brOnCast h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .brOnCastFail h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .return_ h => by simp only [desugar, stepOpt_desugar _ _ h]
  | _, _, .sequence h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .selectC h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .selectA h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .selectB h => by simp only [desugar, step_desugar _ _ h]

theorem steps_desugar : ∀ (a b : List Instr), Steps a b → desugarList a = desugarList b
  | _, _, .head h => by simp only [desugarList, step_desugar _ _ h]
  | _, _, .tail h => by simp only [desugarList, steps_desugar _ _ h]

theorem stepOpt_desugar : ∀ (a b : Option Instr), StepOpt a b → desugarOpt a = desugarOpt b
  | _, _, .some h => by simp only [desugarOpt, step_desugar _ _ h]

theorem stepFields_desugar : ∀ (a b : List (String × Option Instr)), StepFields a b →
    desugarFields a = desugarFields b
  | _, _, .head h => by simp only [desugarFields, stepOpt_desugar _ _ h]
  | _, _, .tail h => by simp only [desugarFields, stepFields_desugar _ _ h]
end

theorem sugarEq_desugar {a b : Instr} (h : SugarEq a b) : desugar a = desugar b := by
  induction h with
  | rel _ _ h => exact step_desugar _ _ h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem moduleStep_desugar {m m' : Module} (h : ModuleStep m m') :
    desugarModule m = desugarModule m' := by
  induction h with
  | head h =>
    cases h with
    | func h => simp [desugarModule, desugarField, steps_desugar _ _ h]
    | global h => simp [desugarModule, desugarField, step_desugar _ _ h]
  | tail _ ih =>
    simp only [desugarModule, List.map_cons] at ih ⊢
    rw [ih]

theorem moduleSugarEq_desugar {m m' : Module} (h : ModuleSugarEq m m') :
    desugarModule m = desugarModule m' := by
  induction h with
  | rel _ _ h => exact moduleStep_desugar h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem lower_of_moduleSugarEq {m m' : Module} (h : ModuleSugarEq m m') : lower m = lower m' := by
  unfold lower
  rw [moduleSugarEq_desugar h]

theorem normBlockType_idem (t : Option BlockType) :
    normBlockType (normBlockType t) = normBlockType t := by
  rcases t with _ | ⟨_ | _, _ | _⟩ <;> rfl

mutual
theorem desugar_idem : ∀ (a : Instr), desugar (desugar a) = desugar a
  | .while_ l c s b => by
    rw [desugar, desugar_lowerWhile, desugar_idem c, desugarOpt_idem s, desugarList_idem b]
  | .set x none v => by simp only [desugar, desugar_idem v]
  | .set x (some op) v => by
    rw [desugar, desugar_compoundExpansion, desugar_idem v]
  | .block l t b => by simp only [desugar, normBlockType_idem, desugarList_idem b]
  | .loop l t b => by simp only [desugar, normBlockType_idem, desugarList_idem b]
  | .if_ l t c a e => by simp only [desugar, normBlockType_idem, desugar_idem c, desugarList_idem a, desugarOptList_idem e]
  | .tee x v => by simp only [desugar, desugar_idem v]
  | .call f as => by simp only [desugar, desugar_idem f, desugarList_idem as]
  | .tailCall f as => by simp only [desugar, desugar_idem f, desugarList_idem as]
  | .cast v t => by simp only [desugar, desugar_idem v]
  | .test v t => by simp only [desugar, desugar_idem v]
  | .nonNull v => by simp only [desugar, desugar_idem v]
  | .struct t fs => by simp only [desugar, desugarFields_idem fs]
  | .structGet v f => by simp only [desugar, desugar_idem v]
  | .structSet v f w => by simp only [desugar, desugar_idem v, desugar_idem w]
  | .array t i n => by simp only [desugar, desugar_idem i, desugar_idem n]
  | .arrayDefault t n => by simp only [desugar, desugar_idem n]
  | .arrayFixed t es => by simp only [desugar, desugarList_idem es]
  | .arrayGet a i => by simp only [desugar, desugar_idem a, desugar_idem i]
  | .arraySet a i v => by simp only [desugar, desugar_idem a, desugar_idem i, desugar_idem v]
  | .binop op a b => by simp only [desugar, desugar_idem a, desugar_idem b]
  | .unop op a => by simp only [desugar, desugar_idem a]
  | .let_ ps i => by simp only [desugar, desugarOpt_idem i]
  | .br l v => by simp only [desugar, desugarOpt_idem v]
  | .brIf l c => by simp only [desugar, desugar_idem c]
  | .brTable ls d i => by simp only [desugar, desugar_idem i]
  | .brOnNull l v => by simp only [desugar, desugar_idem v]
  | .brOnNonNull l v => by simp only [desugar, desugar_idem v]
  | .brOnCast l t v => by simp only [desugar, desugar_idem v]
  | .brOnCastFail l t v => by simp only [desugar, desugar_idem v]
  | .return_ v => by simp only [desugar, desugarOpt_idem v]
  | .sequence es => by simp only [desugar, desugarList_idem es]
  | .select c a b => by simp only [desugar, desugar_idem c, desugar_idem a, desugar_idem b]
  | .unreachable => rfl
  | .nop => rfl
  | .hole => rfl
  | .null => rfl
  | .get x => rfl
  | .char c => rfl
  | .string t b => rfl
  | .int s => rfl
  | .float s => rfl
  | .structDefault t => rfl

theorem desugarList_idem : ∀ (a : List Instr), desugarList (desugarList a) = desugarList a
  | [] => rfl
  | i :: is => by simp only [desugarList, desugar_idem i, desugarList_idem is]

theorem desugarOpt_idem : ∀ (a : Option Instr), desugarOpt (desugarOpt a) = desugarOpt a
  | none => rfl
  | some i => by simp only [desugarOpt, desugar_idem i]

theorem desugarOptList_idem : ∀ (a : Option (List Instr)),
    desugarOptList (desugarOptList a) = desugarOptList a
  | none => rfl
  | some is => by simp only [desugarOptList, desugarList_idem is]

theorem desugarFields_idem : ∀ (a : List (String × Option Instr)),
    desugarFields (desugarFields a) = desugarFields a
  | [] => rfl
  | (x, v) :: fs => by simp only [desugarFields, desugarOpt_idem v, desugarFields_idem fs]
end

theorem blockNorm (l : Option String) (t : Option BlockType) (b : List Instr) :
    Relation.ReflTransGen Step (.block l t b) (.block l (normBlockType t) b) := by
  rcases t with _ | ⟨_ | _, _ | _⟩
  all_goals first | exact .refl | exact .single (.emptyBlock l b)

theorem loopNorm (l : Option String) (t : Option BlockType) (b : List Instr) :
    Relation.ReflTransGen Step (.loop l t b) (.loop l (normBlockType t) b) := by
  rcases t with _ | ⟨_ | _, _ | _⟩
  all_goals first | exact .refl | exact .single (.emptyLoop l b)

theorem ifNorm (l : Option String) (t : Option BlockType) (c : Instr) (a : List Instr)
    (e : Option (List Instr)) :
    Relation.ReflTransGen Step (.if_ l t c a e) (.if_ l (normBlockType t) c a e) := by
  rcases t with _ | ⟨_ | _, _ | _⟩
  all_goals first | exact .refl | exact .single (.emptyIf l c a e)

abbrev RT (α : Type) (r : α → α → Prop) : α → α → Prop := Relation.ReflTransGen r

mutual
theorem toNormal : ∀ (a : Instr), RT Instr Step a (desugar a)
  | .while_ l c s b => by
    have h₁ : RT Instr Step (.while_ l c s b) (.while_ l (desugar c) s b) :=
      (toNormal c).lift (fun x => Instr.while_ l x s b) (fun _ _ h => .whileCond h)
    have h₂ : RT Instr Step (.while_ l (desugar c) s b) (.while_ l (desugar c) (desugarOpt s) b) :=
      (toNormalOpt s).lift (fun x => Instr.while_ l (desugar c) x b) (fun _ _ h => .whileStep h)
    have h₃ : RT Instr Step (.while_ l (desugar c) (desugarOpt s) b)
        (.while_ l (desugar c) (desugarOpt s) (desugarList b)) :=
      (toNormalList b).lift (fun x => Instr.while_ l (desugar c) (desugarOpt s) x)
        (fun _ _ h => .whileBody h)
    exact (h₁.trans h₂).trans (h₃.tail (.while_ _ _ _ _))
  | .set x none v => (toNormal v).lift (fun y => Instr.set x none y) (fun _ _ h => .set h)
  | .set x (some op) v =>
    ((toNormal v).lift (fun y => Instr.set x (some op) y) (fun _ _ h => .set h)).tail
      (.compound _ _ _)
  | .block l t b => (((toNormalList b).lift (fun y => Instr.block l t y) (fun _ _ h => .block h)).trans (blockNorm l t (desugarList b)))
  | .loop l t b => (((toNormalList b).lift (fun y => Instr.loop l t y) (fun _ _ h => .loop h)).trans (loopNorm l t (desugarList b)))
  | .if_ l t c a none =>
    ((toNormal c).lift (fun y => Instr.if_ l t y a none) (fun _ _ h => .ifCond h)).trans
      ((toNormalList a).lift (fun y => Instr.if_ l t (desugar c) y none) (fun _ _ h => .ifThen h))
    |>.trans (ifNorm l t (desugar c) (desugarList a) none)
  | .if_ l t c a (some e) =>
    (((toNormal c).lift (fun y => Instr.if_ l t y a (some e)) (fun _ _ h => .ifCond h)).trans
      ((toNormalList a).lift (fun y => Instr.if_ l t (desugar c) y (some e))
        (fun _ _ h => .ifThen h))).trans
      ((toNormalList e).lift (fun y => Instr.if_ l t (desugar c) (desugarList a) (some y))
        (fun _ _ h => .ifElse h))
    |>.trans (ifNorm l t (desugar c) (desugarList a) (some (desugarList e)))
  | .tee x v => ((toNormal v).lift (fun y => Instr.tee x y) (fun _ _ h => .tee h))
  | .call f as => (((toNormal f).lift (fun y => Instr.call y as) (fun _ _ h => .callee h)).trans ((toNormalList as).lift (fun y => Instr.call (desugar f) y) (fun _ _ h => .callArgs h)))
  | .tailCall f as => (((toNormal f).lift (fun y => Instr.tailCall y as) (fun _ _ h => .tailCallee h)).trans ((toNormalList as).lift (fun y => Instr.tailCall (desugar f) y) (fun _ _ h => .tailCallArgs h)))
  | .cast v t => ((toNormal v).lift (fun y => Instr.cast y t) (fun _ _ h => .cast h))
  | .test v t => ((toNormal v).lift (fun y => Instr.test y t) (fun _ _ h => .test h))
  | .nonNull v => ((toNormal v).lift (fun y => Instr.nonNull y) (fun _ _ h => .nonNull h))
  | .struct t fs => ((toNormalFields fs).lift (fun y => Instr.struct t y) (fun _ _ h => .struct h))
  | .structGet v f => ((toNormal v).lift (fun y => Instr.structGet y f) (fun _ _ h => .structGet h))
  | .structSet v f w => (((toNormal v).lift (fun y => Instr.structSet y f w) (fun _ _ h => .structSetL h)).trans ((toNormal w).lift (fun y => Instr.structSet (desugar v) f y) (fun _ _ h => .structSetR h)))
  | .array t i n => (((toNormal i).lift (fun y => Instr.array t y n) (fun _ _ h => .arrayInit h)).trans ((toNormal n).lift (fun y => Instr.array t (desugar i) y) (fun _ _ h => .arrayLen h)))
  | .arrayDefault t n => ((toNormal n).lift (fun y => Instr.arrayDefault t y) (fun _ _ h => .arrayDefault h))
  | .arrayFixed t es => ((toNormalList es).lift (fun y => Instr.arrayFixed t y) (fun _ _ h => .arrayFixed h))
  | .arrayGet a i => (((toNormal a).lift (fun y => Instr.arrayGet y i) (fun _ _ h => .arrayGetA h)).trans ((toNormal i).lift (fun y => Instr.arrayGet (desugar a) y) (fun _ _ h => .arrayGetI h)))
  | .arraySet a i v => ((((toNormal a).lift (fun y => Instr.arraySet y i v) (fun _ _ h => .arraySetA h)).trans ((toNormal i).lift (fun y => Instr.arraySet (desugar a) y v) (fun _ _ h => .arraySetI h))).trans ((toNormal v).lift (fun y => Instr.arraySet (desugar a) (desugar i) y) (fun _ _ h => .arraySetV h)))
  | .binop op a b => (((toNormal a).lift (fun y => Instr.binop op y b) (fun _ _ h => .binopL h)).trans ((toNormal b).lift (fun y => Instr.binop op (desugar a) y) (fun _ _ h => .binopR h)))
  | .unop op a => ((toNormal a).lift (fun y => Instr.unop op y) (fun _ _ h => .unop h))
  | .let_ ps i => ((toNormalOpt i).lift (fun y => Instr.let_ ps y) (fun _ _ h => .let_ h))
  | .br l v => ((toNormalOpt v).lift (fun y => Instr.br l y) (fun _ _ h => .br h))
  | .brIf l c => ((toNormal c).lift (fun y => Instr.brIf l y) (fun _ _ h => .brIf h))
  | .brTable ls d i => ((toNormal i).lift (fun y => Instr.brTable ls d y) (fun _ _ h => .brTable h))
  | .brOnNull l v => ((toNormal v).lift (fun y => Instr.brOnNull l y) (fun _ _ h => .brOnNull h))
  | .brOnNonNull l v => ((toNormal v).lift (fun y => Instr.brOnNonNull l y) (fun _ _ h => .brOnNonNull h))
  | .brOnCast l t v => ((toNormal v).lift (fun y => Instr.brOnCast l t y) (fun _ _ h => .brOnCast h))
  | .brOnCastFail l t v => ((toNormal v).lift (fun y => Instr.brOnCastFail l t y) (fun _ _ h => .brOnCastFail h))
  | .return_ v => ((toNormalOpt v).lift (fun y => Instr.return_ y) (fun _ _ h => .return_ h))
  | .sequence es => ((toNormalList es).lift (fun y => Instr.sequence y) (fun _ _ h => .sequence h))
  | .select c a b => ((((toNormal c).lift (fun y => Instr.select y a b) (fun _ _ h => .selectC h)).trans ((toNormal a).lift (fun y => Instr.select (desugar c) y b) (fun _ _ h => .selectA h))).trans ((toNormal b).lift (fun y => Instr.select (desugar c) (desugar a) y) (fun _ _ h => .selectB h)))
  | .unreachable => .refl
  | .nop => .refl
  | .hole => .refl
  | .null => .refl
  | .get x => .refl
  | .char c => .refl
  | .string t b => .refl
  | .int s => .refl
  | .float s => .refl
  | .structDefault t => .refl

theorem toNormalList : ∀ (a : List Instr), RT (List Instr) Steps a (desugarList a)
  | [] => .refl
  | i :: is =>
    ((toNormal i).lift (fun y => y :: is) (fun _ _ h => .head h)).trans
      ((toNormalList is).lift (fun y => desugar i :: y) (fun _ _ h => .tail h))

theorem toNormalOpt : ∀ (a : Option Instr), RT (Option Instr) StepOpt a (desugarOpt a)
  | none => .refl
  | some i => (toNormal i).lift some (fun _ _ h => .some h)

theorem toNormalFields : ∀ (a : List (String × Option Instr)),
    RT (List (String × Option Instr)) StepFields a (desugarFields a)
  | [] => .refl
  | (x, v) :: fs =>
    ((toNormalOpt v).lift (fun y => (x, y) :: fs) (fun _ _ h => .head h)).trans
      ((toNormalFields fs).lift (fun y => (x, desugarOpt v) :: y) (fun _ _ h => .tail h))
end

theorem eqvGen_of_reflTransGen {α : Type} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.EqvGen r a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hbc ih => exact .trans _ _ _ ih (.rel _ _ hbc)

theorem sugarEq_toNormal (a : Instr) : SugarEq a (desugar a) :=
  eqvGen_of_reflTransGen (toNormal a)

theorem sugarEq_iff {a b : Instr} : SugarEq a b ↔ desugar a = desugar b := by
  refine ⟨fun h => sugarEq_desugar h, fun h => ?_⟩
  have ha := sugarEq_toNormal a
  have hb := sugarEq_toNormal b
  rw [← h] at hb
  exact Relation.EqvGen.trans _ _ _ ha (Relation.EqvGen.symm _ _ hb)

theorem toNormalField : ∀ (f : Field), RT Field FieldStep f (desugarField f)
  | .func n t s l b a => (toNormalList b).lift (fun y => Field.func n t s l y a) (fun _ _ h => .func h)
  | .global n m t i a => (toNormal i).lift (fun y => Field.global n m t y a) (fun _ _ h => .global h)
  | .types _ | .typeAlias _ _ | .import_ _ _ | .importGroup _ _ => .refl

theorem toNormalModule : ∀ (m : Module), RT Module ModuleStep m (desugarModule m)
  | [] => .refl
  | f :: fs =>
    ((toNormalField f).lift (fun y => y :: fs) (fun _ _ h => .head h)).trans
      ((toNormalModule fs).lift (fun y => desugarField f :: y) (fun _ _ h => .tail h))

theorem moduleSugarEq_iff {m m' : Module} :
    ModuleSugarEq m m' ↔ desugarModule m = desugarModule m' := by
  refine ⟨fun h => moduleSugarEq_desugar h, fun h => ?_⟩
  have ha : ModuleSugarEq m (desugarModule m) := eqvGen_of_reflTransGen (toNormalModule m)
  have hb : ModuleSugarEq m' (desugarModule m') := eqvGen_of_reflTransGen (toNormalModule m')
  rw [← h] at hb
  exact Relation.EqvGen.trans _ _ _ ha (Relation.EqvGen.symm _ _ hb)

end Silmaril.Wasm.Wax.Proofs
