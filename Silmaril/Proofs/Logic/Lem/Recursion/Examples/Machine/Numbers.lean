module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Meaning
import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Read the actual numeric payloads and instance factories in the PPC link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
open Core Elaboration Library
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project value

def component {t} (p : Standard.Prepared t) : Component (Adapter.rules t p.types) p.rules p.types :=
  let lib : Component (Adapter.rules t p.types) p.coreRules p.types := Component.left
    (a := Adapter.rules t p.types) (b := (Lists.rules t).union (Recursion.Source.policy t) rfl) rfl
  lib.trans ((Component.left (a := p.coreRules) (b := p.termRules) rfl).trans p.expressionPart)

variable (isa : Bool)
abbrev w := (project isa).development.world

def lib {t} (p : Standard.Prepared t) {v : World} (ext : Extension (.start p.rules p.types) v) :
    Adapter.Imports p.types v (ext.types_eq.trans p.scalars.eq_types.symm) :=
  let i : Component (Adapter.rules t p.types) p.rules (Scalar.types p.types) :=
    Eq.ndrec (motive := fun D => Component (Adapter.rules t p.types) p.rules D)
      (component p) p.scalars.eq_types.symm
  Elaboration.includeThrough (i.includes ext.rules_eq (ext.types_eq.trans p.scalars.eq_types.symm)) (Adapter.ownBasis t p.types)

def mono? (n : Nat) (k : Elaboration.Key) (ty : Ty 0) : Option (Fin 0 → Ty n) := do
  let b ← (w isa).bodyAt k
  if h : b.scheme.arity = n then
    let rs : List (Ref _ n) := h ▸ ToHOL.refs b.term
    rs.findSome? fun r =>
      if eq : r.scheme = ⟨0, ty⟩ then some (cast (congrArg (fun sc : Scheme => Fin sc.arity → Ty n) eq) r.args) else none
  else none

def instanceArgs? (cls : String) (ty : Ty 0) :=
  (project isa).development.files.jobs.findSome? fun j => do
    let .install s ⟨_, .instanceDef _ _ name ..⟩ p := j | none
    guard (s.path == ["Num"] && components name == [cls])
    mono? isa 0 (s.key (← p.metadata.head?)) ty

abbrev fromOp := Scalar.External.fromNumeral .nat
abbrev op (sub : Bool) := Scalar.External.arithmetic .nat (if sub then .minus else .add)

/-- Retain both empty substitutions as written in the saved code.
Only `take` uses subtraction. Addition and subtraction have the same
type, so distinguish their instance declarations before reading the method. -/
def args (sub lit : Bool) :=
  let ty := if lit then fromOp.ty else (op sub).ty
  let k := key (if sub then Op.take.name else Op.pos.name)
  let cls := if lit then "Numeral" else if sub then "NumMinus" else "NumAdd"
  (mono? isa 1 k (.prod ty .bool)).bind fun f => (instanceArgs? isa cls ty).map (f, ·)

theorem present (sub lit : Bool) : (args isa sub lit).isSome := by
  cases isa <;> cases sub <;> cases lit <;> lem_rfl

def assignment (δ : TyEnv 1) (sub lit : Bool) : TyEnv 0 :=
  let (f, g) := (args isa sub lit).get (present isa sub lit)
  let τ := fun i => @Ty.denote _ (types isa) δ (f i)
  fun i => @Ty.denote _ (types isa) τ (g i)

/-- Read the primitive from the final namespace and check its original source job. -/
def sym (tag : Option Bool) : Adapter.Symbol := .scalar (tag.elim fromOp op)

def publishes (e : Adapter.Symbol) : Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.key e.name = e.key ∧ p = e.publication)
  | _ => false

def get? (tag : Option Bool) := Shallow.value? (project isa).development (sym tag).key (sym tag).scheme

def Found (tag : Option Bool) : Prop :=
  (get? isa tag).map (·.key) = some (sym tag).key ∧ (project isa).development.files.jobs.any (publishes (sym tag))

instance (tag : Option Bool) : Decidable (Found isa tag) := by unfold Found; infer_instance

theorem found (tag : Option Bool) : Found isa tag := by
  have h : [none, some true, some false].all (fun x => decide (Found isa x)) = true := by cases isa <;> lem_rfl
  apply of_decide_eq_true (List.all_eq_true.mp h tag ?_)
  cases tag with
  | none => decide
  | some sub => cases sub <;> decide

def ref (tag : Option Bool) := (get? isa tag).get (by
  have h := congrArg Option.isSome (found isa tag).1
  simpa using h)

theorem reference (tag : Option Bool) (τ : TyEnv (sym tag).scheme.arity) :
    cast (congrArg (fun D => @Val _ D τ (sym tag).scheme.body) (project isa).prepared.scalars.eq_types.symm)
      ((ref isa tag).apply τ) = (sym tag).meaning (types isa) τ := by
  have h := (found isa tag).1
  have eq : some (ref isa tag) = get? isa tag := Option.some_get _
  rw [← eq] at h
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp (found isa tag).2 <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨scope, rfl⟩ := of_decide_eq_true hit
  exact Adapter.standardShallow (project isa) mem scope _ (Option.some.inj h) τ

/-- Locate the original interpretation inside the certified extension. -/
def before? {v u : World} (k : Elaboration.Key) : Extension v u → Option (Σ w, Extension v w)
  | .add y name .. => if k = name then some ⟨y, .id y⟩ else none
  | .comp f g => before? k f <|> (before? k g).map fun ⟨_, h⟩ => ⟨_, f.comp h⟩
  | _ => none

def earlier? (sub : Bool) :=
  before? (key (if sub then Op.take.name else Op.pos.name)) (project isa).development.files.extension

theorem reached (sub : Bool) : (earlier? isa sub).isSome := by cases sub <;> cases isa <;> lem_rfl

section
variable {B D : TypeModel} (e : D = Scalar.types B) {v : World} (hd : v.types = D)
  (a : Adapter.Imports B v (hd.trans e)) (τ : TyEnv 0) (f : @Val _ D τ fromOp.ty)

def convert (δ : TyEnv 1) (k : Nat) : Nat :=
  letI := Scalar.types B
  let u := (Scalar.payload (Γ := Fin.elim0) k).map a.scalar.hom
  f (@Term.eval _ D _ (v.runtimeAt hd) δ _ _ _ u (fun i => i.elim0))

theorem convert_eq (hf : cast (congrArg (fun T => @Val _ T τ fromOp.ty) e) f = fromOp.meaning B τ)
    (δ : TyEnv 1) (k : Nat) : convert e hd a τ f δ k = k := by
  cases e
  let _ := Scalar.types B
  change f = id at hf
  simp only [convert, hf, a.scalar.eval]
  rfl
end

def number (δ : TyEnv 1) (sub : Bool) (k : Nat) : Nat :=
  let e := ((earlier? isa sub).get (reached isa sub)).2
  let τ := assignment isa δ sub true
  convert (project isa).prepared.scalars.eq_types.symm e.types_eq (lib (project isa).prepared e) τ
    ((ref isa none).apply τ) δ k

def arith (δ : TyEnv 1) (sub : Bool) : Nat → Nat → Nat :=
  (ref isa (some sub)).apply (assignment isa δ sub false)

theorem number_eq (δ : TyEnv 1) (sub : Bool) (k : Nat) : number isa δ sub k = k :=
  convert_eq (project isa).prepared.scalars.eq_types.symm _ _ _ _ (reference isa none _) δ k

theorem arith_eq (δ : TyEnv 1) (sub : Bool) : arith isa δ sub = if sub then Nat.sub else Nat.add := by
  have h := reference isa (some sub) (assignment isa δ sub false)
  cases sub <;> exact h

end
end Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
