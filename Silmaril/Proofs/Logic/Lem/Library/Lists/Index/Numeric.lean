module

public import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Rows
import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! Recover the selected methods and evaluate their scalar payloads. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Index.Proofs
open Core Elaboration Structural Recursion.Spine
open Recursion (one)
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project Index.origin
variable (isa : Bool)

def eqNat :=
  (Shallow.value? (project isa).development ["Num", "natEq"] ⟨0, Ty.nat.arr (Ty.nat.arr Ty.bool)⟩).get
    (by cases isa <;> lem_rfl)

def equ :=
  (Shallow.value? (project isa).development ["Basic_classes", "unsafe_structural_equality"] Basic.Op.structural.scheme).get
    (by cases isa <;> lem_rfl)

theorem nat_eq : (eqNat isa).apply Fin.elim0 = (equ isa).apply (fun _ => ⟨Nat, 0⟩) := by
  cases isa <;> lem_rfl

def minus :=
  (Shallow.value? (project isa).development ["Num", "natMinus"] ⟨0, Ty.nat.arr (Ty.nat.arr Ty.nat)⟩).get
    (by cases isa <;> lem_rfl)

def termNum (b : Bool) :=
  let node := if b then (subparts isa).2 else (subparts isa).1
  let q := match node.val with
    | .binop _ _ r | .paren ⟨_, .binop _ _ r⟩ => r
    | _ => node
  (Shallow.success (part isa q .nat) (by cases isa <;> cases b <;> lem_rfl)).val.term

abbrev subOp : Adapter.Symbol := .scalar (.arithmetic .nat .minus)

abbrev fromOp : Adapter.Symbol := .scalar (.fromNumeral .nat)

def fromNat :=
  (Shallow.value? (project isa).development ["Num", "natFromNumeral"] fromOp.scheme).get
    (by cases isa <;> lem_rfl)

def publishes (e : Adapter.Symbol) : Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.key e.name = e.key ∧ p = e.publication)
  | _ => false

theorem scalar {t ss path} (e : Adapter.Symbol) (d : Standard.Linked t ss)
    (ref : Shallow.Value d.development path e.scheme) (key : ref.key = e.key)
    (ok : d.development.files.jobs.any (publishes e)) (τ : TyEnv e.scheme.arity) :
    cast (congrArg (fun D => @Val _ D τ e.scheme.body) d.prepared.scalars.eq_types.symm)
      (ref.apply τ) = e.meaning d.prepared.types τ := by
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp ok <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨scope, rfl⟩ := of_decide_eq_true hit
  exact Adapter.standardShallow (e := e) d mem scope ref key τ

theorem subtraction (τ : TyEnv 0) : (minus isa).apply τ = Nat.sub := by
  exact scalar subOp (project isa) (minus isa) (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) τ

def scalarPart {t} (p : Standard.Prepared t) : Component (Adapter.rules t p.types) p.rules p.types :=
  let lib : Component (Adapter.rules t p.types) p.coreRules p.types := Component.left
    (a := Adapter.rules t p.types) (b := (Lists.rules t).union (Recursion.Source.policy t) rfl) rfl
  lib.trans ((Component.left (a := p.coreRules) (b := p.termRules) rfl).trans p.expressionPart)

def lib : Adapter.Imports _ (world isa)
    ((project isa).development.files.extension.types_eq.trans (project isa).prepared.scalars.eq_types.symm) :=
  let d := project isa
  let p := d.prepared
  let ext := d.development.files.extension
  let i : Component (Adapter.rules _ p.types) p.rules (Scalar.types p.types) :=
    Eq.ndrec (motive := fun D => Component (Adapter.rules (Extra.Literal.target isa) p.types) p.rules D)
      (scalarPart p) p.scalars.eq_types.symm
  Elaboration.includeThrough (i.includes ext.rules_eq (ext.types_eq.trans p.scalars.eq_types.symm))
    (Adapter.ownBasis _ _)

def lit (b : Bool) : Term (world isa).frag ctx Scalar.numeral :=
  letI := Scalar.types (types isa)
  (Scalar.payload (if b then 1 else 0)).map (lib isa).scalar.hom

private theorem numeral_value {D B : TypeModel} (e : D = Scalar.types B)
    (w : World) (hd : w.types = D) (i : Adapter.Imports B w (hd.trans e)) (τ : TyEnv 0)
    (f : @Val _ D τ fromOp.scheme.body)
    (hf : cast (congrArg (fun T => @Val _ T τ fromOp.scheme.body) e) f = fromOp.meaning B τ)
    (δ : TyEnv 1) (ρ : @Env _ _ D δ ctx) (k : Nat) :
    letI := Scalar.types B
    let u := (Scalar.payload (Γ := ctx) k).map i.scalar.hom
    f (@Term.eval _ D _ (w.runtimeAt hd) δ _ _ _ u ρ) = k := by
  cases e
  let _ := Scalar.types B
  dsimp only
  change f = id at hf
  rw [hf, i.scalar.eval]
  rfl

/-- The two monomorphic substitutions occur at the call to the
instance factory and inside its saved method. -/
def mono? {n F} (rs : List (Ref F n)) := rs.findSome? fun r =>
  if eq : r.scheme.arity = 0 then some (show Fin 0 → Ty n from eq ▸ r.args) else none

def factoryArgs (sub : Bool) :=
  let rs := if sub then ToHOL.refs (decrement isa) else ToHOL.refs (termNum isa false)
  (mono? rs).get (by cases isa <;> cases sub <;> lem_rfl)

def methodArgs? (op : Adapter.Symbol) : Option (Fin 0 → Ty 0) :=
  (project isa).development.files.jobs.findSome? fun j => do
    let .install s _ p := j | none
    let g ← (world isa).bodyAt (s.key (← p.metadata.head?))
    if h : g.scheme.arity = 0 then
      let rs : List (Ref _ 0) := h ▸ ToHOL.refs g.term
      mono? (rs.filter (fun r => decide (r.scheme = op.scheme)))
    else none

def methodArgs (sub : Bool) :=
  (methodArgs? isa (if sub then subOp else fromOp)).get (by cases isa <;> cases sub <;> lem_rfl)

def assignment (δ : TyEnv 1) (sub : Bool) : TyEnv 0 :=
  let τ := fun i => @Ty.denote _ (types isa) δ (factoryArgs isa sub i)
  fun i => @Ty.denote _ (types isa) τ (methodArgs isa sub i)

def structuralSite : Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.path = ["Basic_classes"] ∧ p = Basic.structuralSite)
  | _ => false

theorem structural : Basic.Op.structural.Realized (world isa).frame := by
  have ok : (project isa).development.files.jobs.any structuralSite := by cases isa <;> lem_rfl
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp ok <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨scope, rfl⟩ := of_decide_eq_true hit
  exact ((project isa).structural mem scope).2

variable (δ : TyEnv 1) (ρ : @Env _ _ (types isa) δ ctx)

def number (b : Bool) : Nat := @Term.eval _ (types isa) _ (runtime isa) δ _ _ _ (termNum isa b) ρ

theorem number_eq (b : Bool) : number isa δ ρ b = if b then 1 else 0 := by
  let τ := assignment isa δ false
  have apply : number isa δ ρ b = (fromNat isa).apply τ
      (@Term.eval _ (types isa) _ (runtime isa) δ _ _ _ (lit isa b) ρ) := by
    cases isa <;> cases b <;> lem_rfl
  rw [apply]
  exact numeral_value (project isa).prepared.scalars.eq_types.symm _ _ (lib isa) τ _
    (scalar fromOp (project isa) (fromNat isa) (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) τ)
    δ ρ _

theorem condition_eq :
    @Term.eval _ (types isa) _ (runtime isa) δ _ _ _ (cond isa) ρ = true ↔ (ρ 0 : Nat) = (0 : Nat) := by
  have eq : @Term.eval _ (types isa) _ (runtime isa) δ _ _ _ (cond isa) ρ =
      (eqNat isa).apply Fin.elim0 (ρ 0) (number isa δ ρ false) := by cases isa <;> lem_rfl
  rw [eq, nat_eq, number_eq]
  exact (structural isa).shallow (equ isa) (by cases isa <;> lem_rfl) (fun _ => ⟨Nat, 0⟩) (ρ 0) (0 : Nat)

theorem decrement_eq :
    @Term.eval _ (types isa) _ (runtime isa) δ _ _ _ (decrement isa) ρ = Nat.sub (ρ 0) 1 := by
  have eq : @Term.eval _ (types isa) _ (runtime isa) δ _ _ _ (decrement isa) ρ =
      (minus isa).apply (assignment isa δ true) (ρ 0) (number isa δ ρ true) := by cases isa <;> lem_rfl
  rw [eq, number_eq, subtraction]
  rfl

end
end Silmaril.Logic.Lem.Library.Lists.Index.Proofs
