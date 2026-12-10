module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra.Proofs
open Core Elaboration Library.Lists
open scoped Shallow
set_option maxRecDepth 40000
variable (d : Op)

private def failRef (isa : Bool) := (Shallow.value? (project isa).development failure.key
  failure.scheme).get (by cases isa <;> lem_rfl)

-- Recover the primitive inclusion used at the failwith installation.
-- Its carrier transport is propositional. Use the symbolDefinition
-- witness to justify the constant function before reducing any folds.
private def libPart {t} (p : Lem.Standard.Prepared t) :
    Component (Library.Adapter.rules t p.types) p.rules p.types :=
  let h : p.coreRules.target = p.termRules.target := rfl
  let lib : Component (Library.Adapter.rules t p.types) p.coreRules p.types :=
    Component.left (a := Library.Adapter.rules t p.types)
      (b := (Library.Lists.rules t).union (Recursion.Source.policy t) rfl) rfl
  lib.trans ((Component.left h).trans p.expressionPart)

private def includeLib {t} (p : Lem.Standard.Prepared t) : Library.Adapter.BasisIn p.types p.rules :=
  includeThrough (p.scalars.eq_types.symm ▸ (libPart p).primitives) (Library.Adapter.ownBasis t p.types)

private def stdWorld {t} (p : Lem.Standard.Prepared t) :=
  let w := World.start p.rules p.types
  w.extend Cons.key Cons.scheme (Cons.body w)

private def definition {t} (p : Lem.Standard.Prepared t) :=
  Library.Adapter.symbolDefinition (includeLib p) (stdWorld p) rfl p.scalars.eq_types.symm failure

private def evalFail {t} (p : Lem.Standard.Prepared t) (δ : TyEnv 1) :=
  @Term.value _ p.types _ _ (stdWorld p).runtime (definition p).val δ

private theorem reference (isa : Bool) (δ : TyEnv 1) :
    (failRef isa).apply δ = evalFail (project isa).prepared δ := by cases isa <;> lem_rfl

private abbrev Fails (I : TypeModel) := (δ : TyEnv 1) → @Val _ I δ Library.Scalar.failScheme.body
private def point (I : TypeModel) : Fails I := fun δ _ => (δ 0).point

private theorem point_at {I B : TypeModel} (h : I = Library.Scalar.types B)
    {F : Fragment} (M : @Model I F) (c : F.Const Library.Scalar.failScheme)
    (ok : (h ▸ M : @Model (Library.Scalar.types B) F) _ c = point (Library.Scalar.types B)) :
    M _ c = point I := by subst I; exact ok

private theorem eval_point {t} (p : Lem.Standard.Prepared t) : evalFail p = point p.types := by
  let w := (stdWorld p).extend failure.key failure.scheme (definition p).val
  obtain ⟨hd, c, found, h⟩ := (definition p).property
  have key : w.lookup failure.key = some ⟨failure.scheme, .inr .fresh⟩ := by simp only [w, World.extend, ↓reduceIte]
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (found.symm.trans key))).2
  exact point_at hd w.runtime (.inr .fresh) (funext h)

private def saved (isa : Bool) :=
  ((finalWorld isa).bodyAt (value d isa).key).get (by cases d <;> cases isa <;> lem_rfl)

private theorem saved_scheme (isa : Bool) : (saved d isa).scheme = ⟨_, d.ty⟩ :=
  congrArg Sigma.fst (Option.some.inj ((saved d isa).found.symm.trans (value d isa).found))

private def expansion (isa : Bool) : Term (finalWorld isa).frag Fin.elim0 d.ty :=
  cast (congrArg (Elaboration.Body (finalWorld isa).frag) (saved_scheme d isa)) (saved d isa).term

private theorem agrees {w : World} {I} (h : w.types = I) {key s} (c : w.frag.Const s)
    (ks : w.lookup key = some ⟨s, c⟩) (k : SavedBody w.runtime w.lookup key) (ty : k.scheme = s) (δ : TyEnv s.arity) :
    letI := I
    w.runtimeAt h _ c δ = (cast (congrArg (Elaboration.Body w.frag) ty) k.term).value (w.runtimeAt h) δ := by
  subst I; subst s
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (k.found.symm.trans ks))).2
  exact k.agrees δ

-- Normalize only the exact resolved symbol. Positive evidence from
-- the comparator suffices even if it cannot decide other identities.
private def specialized {F I} (eq : Fragment.SymbolEq F) (M : @Model I F)
    (c : F.Const Library.Scalar.failScheme) : @Model I F :=
  fun s x =>
    if h : Library.Scalar.failScheme = s then
      if (eq s x (h ▸ c)).isSome then h ▸ point I else M s x
    else M s x

private theorem specialized_eq {F I} (eq : Fragment.SymbolEq F) (M : @Model I F)
    (c : F.Const Library.Scalar.failScheme) (h : M _ c = point I) :
    specialized eq M c = M := by
  funext s x
  unfold specialized
  split
  · subst s; split
    · rename_i yes
      have : x = c := ((eq _ x c).get yes).down
      subst x; exact h.symm
    · rfl
  · rfl

private def expanded (isa : Bool) (δ : TyEnv d.params.length) :=
  letI := types isa
  (expansion d isa).value (specialized (finalWorld isa).symbolEq (runtime isa) (failRef isa).symbol) δ

private theorem replay (isa : Bool) (δ : TyEnv d.params.length) :
    (value d isa).apply δ = expanded d isa δ := by
  have h : runtime isa _ (failRef isa).symbol = point (types isa) :=
    (funext (reference isa)).trans (eval_point _)
  unfold expanded
  rw [specialized_eq _ _ _ h]
  exact agrees _ _ (value d isa).found (saved d isa) (saved_scheme d isa) δ

local instance : TypeModel := world.types

theorem source_value (err : Failure) : (code d).Equations ((interpretation err).sum (expected d err)) := by
  cases d with
  | last =>
    lem_show (∀ (δ : TyEnv 1) (xs : List (δ 0).carrier),
      let bad := Op.last.bad err (δ 0)
      Extra.last bad xs =
      (match xs with
      | [x] => x
      | _ :: y :: ys => Extra.last bad (y :: ys)
      | [] => bad))
    rintro δ (_ | ⟨_, _ | ⟨_, _⟩⟩) <;> dsimp only <;> rw [Extra.last]
  | init =>
    lem_show (∀ (δ : TyEnv 1) (xs : List (δ 0).carrier),
      let bad := Op.init.bad err (listCarrier (δ 0))
      Extra.init bad xs =
      (match xs with
      | [_] => []
      | x :: y :: ys => x :: Extra.init bad (y :: ys)
      | [] => bad))
    rintro δ (_ | ⟨_, _ | ⟨_, _⟩⟩) <;> dsimp only <;> erw [Extra.init]
  | zip =>
    lem_show (∀ (δ : TyEnv 2) (xs : List (δ 0).carrier) (ys : List (δ 1).carrier),
      let bad := Op.zip.bad err (listCarrier (prodCarrier (δ 0) (δ 1)))
      Extra.zipSameLength bad xs ys =
      (match xs, ys with
      | x :: xt, y :: yt => (x, y) :: Extra.zipSameLength bad xt yt
      | [], [] => []
      | _, _ => bad))
    intro δ xs ys
    cases xs <;> cases ys <;> dsimp only <;> erw [Extra.zipSameLength] <;> simp

private theorem standard_interpretation : interpretation standardFailure = world.runtime := by
  funext s sym δ
  rcases sym with ((x | f) | c)
  · rfl
  · cases f; rfl
  · rfl

theorem targets (err : Failure) (f : Model (decl d.ty)) :
    (code d).original.Targets world.lists ((interpretation err).sum f) ↔ f = expected d err := by
  let M := interpretation err
  have hd : M.reduct world.data = Data.model := rfl
  have hl : M.reduct world.lists = Lists.model := rfl
  have law : (code d).Laws M := by
    cases d
    · lem_show (Constructor (F := world.frag) (.inr .fresh) M); exact fun _ => rfl
    · lem_show (Constructor (F := world.frag) (.inr .fresh) M); exact fun _ => rfl
    · lem_show True; trivial
  have sol := (code d).solution_iff _ ((compiled d).implements _ _) M hd hl law
  exact ((code d).targets_iff (M.sum f) hd hl).trans
    ((sol f).trans (by rw [(sol _).mp (source_value d err)]))

private theorem compiled_value (δ : TyEnv d.params.length) :
    ((compiled d).body world.data world.lists).value world.runtime δ = d.fn standardFailure δ := by
  have sol := (code d).solution_iff _ ((compiled d).implements _ _) world.runtime
    (world.dataLaw rfl) (world.listsLaw rfl) (code d).runtime_laws (expected d standardFailure)
  have ok := source_value d standardFailure
  rw [standard_interpretation] at ok
  exact (congrFun (congrFun (congrFun (sol.mp ok) _) (.fresh)) δ).symm

-- Kernel reduction to the same small fold expression avoids expanding
-- two independent source frames against each other. Correctness of
-- that expression comes from the checked equations above.
private abbrev Select (α R : Type) := R → (α → List α → R) → R

private def pick {α R} (xs : List α) : Select α R :=
  (xs.foldr (fun x (p : List α × Select α R) =>
    (x :: p.1, fun _ h => h x p.1)) ([], fun z _ => z)).2

private def table {α R} (z : R) (c : α → List α → R → R) (xs : List α) : R :=
  (xs.foldr (fun x (p : List α × R) => (x :: p.1, c x p.1 p.2)) ([], z)).2

private def lastTable {α} (a : α) (xs : List α) :=
  table (fun _ : List α => a) (fun x tail recu =>
    pick tail (fun _ => x) (fun _ _ _ => recu tail)) xs xs

private def initTable {α} (xs : List α) :=
  table (fun _ : List α => []) (fun x tail recu =>
    pick tail (fun _ => []) (fun _ _ _ => x :: recu tail)) xs xs

private def zipTable {α β} (xs : List α) (ys : List β) :=
  let z : List α → List β → List (α × β) := fun _ _ => []
  table (fun u v => pick v z (fun _ _ => z) u v)
    (fun x tail recu u v => pick v z (fun y yt _ _ => (x, y) :: recu tail yt) u v) xs xs ys

private def compact {I : TypeModel} : (o : Op) → (δ : TyEnv o.params.length) → @Val _ I δ o.ty
  | .last, δ => lastTable (δ (0 : Fin 1)).point
  | .init, _ => initTable
  | .zip, _ => zipTable

private theorem small_table (δ : TyEnv d.params.length) :
    ((compiled d).body world.data world.lists).value world.runtime δ = compact d δ := by
  cases d <;> lem_rfl

private theorem exported_table (isa : Bool) (δ : TyEnv d.params.length) :
    expanded d isa δ = @compact (types isa) d δ := by
  cases d <;> cases isa <;> lem_rfl

private theorem table_value {I : TypeModel} (δ : TyEnv d.params.length) :
    @compact I d δ = @Op.fn I standardFailure d δ := by
  have eq := (small_table d δ).symm.trans (compiled_value d δ)
  cases d <;> exact eq

theorem linked (isa : Bool) (δ : TyEnv d.params.length) :
    (value d isa).apply δ = @Op.fn (types isa) standardFailure d δ :=
  (replay d isa δ).trans ((exported_table d isa δ).trans (table_value d δ))

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra.Proofs
