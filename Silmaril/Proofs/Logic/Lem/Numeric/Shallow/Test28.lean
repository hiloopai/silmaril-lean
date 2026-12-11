module

public import Silmaril.Logic.Lem.Numeric.Shallow.Test28.Defs
import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Numeric.Shallow.Test28.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Identify the actual installed capture and evaluate its closed class method -/

public section
namespace Silmaril.Logic.Lem.Numeric.Test28.Proofs
open scoped Shallow
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

private abbrev sig : Source.Signature := ⟨⟨["a"], ["r", "l"]⟩, profile.scheme⟩
private def capture : Source.Capture sig arg :=
  .both (.part (.lit 0) (.var 1) (Solver.sound (by decide +kernel)) (.bind "x"))
    (.both (.part (.add (.lit 0) (.var 1)) (.var 0) (Solver.sound (by decide +kernel)) (.bind "y")) .wild)

private abbrev prep := (prior ht).prepared
private abbrev w := (prior ht).development.world
private abbrev ext := (prior ht).development.files.extension
private theorem hd : (w ht).types = Vector.types (prep ht).types := (ext ht).types_eq.trans (prep ht).vectors.symm
private def reader :=
  let p := prep ht
  let n := Elaboration.publicNames (prior ht).development.exports
  let ops := p.hooks.runGroup (w ht) (ext ht).rules_eq (ext ht).types_eq
  Elaboration.checkBodyGroup 512 (w ht) ops n ⟨["a"], .nat⟩ ⟨default, .lit (.num "1" 1)⟩

private def u : Core.Term (w ht).frag Fin.elim0 (Core.Ty.nat : Core.Ty 1) :=
  (Shallow.success (reader ht) (by rcases ht with rfl | rfl <;> lem_rfl)).val.term

private def direct {F} (v : Core.Term F Fin.elim0 (Core.Ty.nat : Core.Ty 1)) : profile.scheme.Body F :=
  let z := Adapter.liftClosed (capture.scope []) (a := Ty.nat) v (fun _ _ => rfl)
  .convert (capture.lambda [] (.convert z (fun _ _ => rfl))) (fun _ _ => rfl)

private def data := (w ht).dataIncludes (ext ht).rules_eq (hd ht)
private def vec :=
  let p := prep ht
  (Adapter.operations {p.numericPart with primitives := p.vectors.symm ▸ p.numericPart.primitives}
    (w := w ht) (ext ht).rules_eq (hd ht)).vec
private def expanded := (w ht).install
  (Adapter.batch (hd ht) (data ht) (vec ht) profile.scheme (direct (u ht)) ["Basic_pats", "test28"])

-- Kernel conversion identifies the batch from checking the unmodified
-- parameter and body, including both segment projections.
private theorem world_eq : (linked ht).development.world = expanded ht := by
  rcases ht with rfl | rfl <;> lem_rfl

private abbrev symbol : Library.Adapter.Symbol := .scalar (.fromNumeral .nat)
private def fromNat :=
  (Shallow.value? (prior ht).development symbol.key symbol.scheme).get
    (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem hs : (w ht).types = Library.Scalar.types (prep ht).types :=
  (ext ht).types_eq.trans (prep ht).scalars.eq_types.symm

private def lib : Library.Adapter.Imports _ (w ht) (hs ht) :=
  let p := prep ht
  let i : Elaboration.Component (Library.Adapter.rules t p.types) p.rules (Library.Scalar.types p.types) :=
    p.scalars.eq_types.symm ▸ (p.scalarPart.trans p.expressionPart)
  Elaboration.includeThrough (i.includes (ext ht).rules_eq (hs ht)) (Library.Adapter.ownBasis t p.types)

private def payload : Core.Term (w ht).frag Fin.elim0 (Library.Scalar.numeral : Core.Ty 1) :=
  letI := Library.Scalar.types (prep ht).types
  (Library.Scalar.payload 1).map (lib ht).scalar.hom

-- Follow the two empty type substitutions into the saved instance body.
private def args {n F} (refs : List (Core.Ref F n)) : Option (Fin 0 → Core.Ty n) :=
  refs.findSome? fun r => if h : r.scheme.arity = 0 then some (h ▸ r.args) else none

private def methodArgs : Option (Fin 0 → Core.Ty 0) :=
  (prior ht).development.files.jobs.findSome? fun j => do
    let .install scope _ pub := j | none
    let g ← (w ht).bodyAt (scope.key (← pub.metadata.head?))
    if h : g.scheme.arity = 0 then
      let rs : List (Core.Ref _ 0) := h ▸ ToHOL.refs g.term
      args (rs.filter (fun r => decide (r.scheme = symbol.scheme)))
    else none

private def env (δ : Core.TyEnv 1) : Core.TyEnv 0 :=
  letI := (prep ht).types
  let f := (args (ToHOL.refs (u ht))).get (by rcases ht with rfl | rfl <;> lem_rfl)
  let g := (methodArgs ht).get (by rcases ht with rfl | rfl <;> lem_rfl)
  fun i => (g i).denote (fun j => (f j).denote δ)

-- The dictionary call reduces to the registered scalar operation.
-- Its equation follows from the standard policy at the original val.
private theorem via (δ : Core.TyEnv 1) :
    letI := (prep ht).types
    (u ht).value ((w ht).runtimeAt (ext ht).types_eq) δ =
      (fromNat ht).apply (env ht δ) ((payload ht).value ((w ht).runtimeAt (ext ht).types_eq) δ) := by
  rcases ht with rfl | rfl <;> lem_rfl
private def publishes : Elaboration.Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.key symbol.name = symbol.key ∧ p = symbol.publication)
  | _ => false

private theorem external (τ : Core.TyEnv 0) :
    cast (congrArg (fun T => @Core.Val _ T τ symbol.scheme.body) (prep ht).scalars.eq_types.symm)
      ((fromNat ht).apply τ) = symbol.meaning (prep ht).types τ := by
  have site : (prior ht).development.files.jobs.any publishes := by rcases ht with rfl | rfl <;> lem_rfl
  obtain ⟨⟨s, ⟨sp, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp site <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨owner, rfl⟩ := of_decide_eq_true hit
  exact Library.Adapter.standardShallow (e := symbol) _ mem owner _ (by rcases ht with rfl | rfl <;> lem_rfl) τ

private theorem compute {D B : Core.TypeModel} (eq : D = Library.Scalar.types B)
    (z : Elaboration.World) (hz : z.types = D) (i : Library.Adapter.Imports B z (hz.trans eq))
    (τ : Core.TyEnv 0) (f : @Core.Val _ D τ symbol.scheme.body)
    (hf : cast (congrArg (fun T => @Core.Val _ T τ symbol.scheme.body) eq) f = symbol.meaning B τ)
    (δ : Core.TyEnv 1) :
    letI := Library.Scalar.types B
    let term := (Library.Scalar.payload (Γ := Fin.elim0) 1).map i.scalar.hom
    f (@Core.Term.value _ D _ _ (z.runtimeAt hz) term δ) = (1 : Nat) := by
  cases eq
  let _ := Library.Scalar.types B
  dsimp only
  change f = id at hf
  rw [hf, Core.Term.value, i.scalar.eval]
  rfl

private theorem scalar (δ : Core.TyEnv 1) :
    @Core.Term.value _ (prep ht).types _ _ ((w ht).runtimeAt (ext ht).types_eq) (u ht) δ = (1 : Nat) := by
  refine (via ht δ).trans ?_
  exact compute (prep ht).scalars.eq_types.symm _ _ (lib ht) (env ht δ) _ (external ht _) δ

private theorem nat_at {D E : Core.TypeModel} (z : Elaboration.World)
    (h : z.types = D) (k : z.types = E) (term : Core.Term z.frag Fin.elim0 .nat) (δ : Core.TyEnv 1) :
    @Core.Term.value _ D _ _ (z.runtimeAt h) term δ = @Core.Term.value _ E _ _ (z.runtimeAt k) term δ := by
  cases h; cases k; rfl

private theorem direct_eq {F T} (M : @Core.Model (Vector.types T) F)
    (v : Core.Term F Fin.elim0 (Core.Ty.nat : Core.Ty 1)) :
    profile.scheme.denote M (direct v) = fun _ _ δ _ => @Core.Term.value _ (Vector.types T) _ _ M v δ := by
  funext ν ok δ xs
  let z := Adapter.liftClosed (capture.scope []) (a := Ty.nat) v (fun _ _ => rfl)
  let ρ := capture.extend (T := T) (s := sig) ν ok δ xs [] (fun i => i.elim0)
  change z.eval M ν ok δ ρ = _
  exact eq_of_heq (Adapter.eval_liftClosed (s := sig) (a := Ty.nat) M (capture.scope []) v _ ν ok δ ρ)

private theorem realizes (z : Elaboration.World) (same : z = expanded ht)
    (hz : z.types = Vector.types (prep ht).types) :
    ∃ i : Adapter.Realization ((w ht).runtimeAt (hd ht)) profile.scheme (direct (u ht)) (z.runtimeAt hz),
      z.familyAt ["Basic_pats", "test28"] = some i.family := by
  subst z
  exact Adapter.realizes_batch _ (data ht) (vec ht) profile.scheme (direct (u ht)) _
    (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem key : (split ht).key = ["Basic_pats", "test28"] := by rcases ht with rfl | rfl <;> lem_rfl

theorem value : (split ht).atModel (carriers ht) = (fun _ _ _ _ => (1 : Nat)) := by
  obtain ⟨i, found⟩ := realizes ht _ (world_eq ht) (carriers ht)
  refine ((split ht).realized (carriers ht) i ((key ht).symm ▸ found)).trans ((direct_eq _ _).trans ?_)
  funext ν ok δ xs
  exact (nat_at _ (hd ht) (ext ht).types_eq (u ht) δ).trans (scalar ht δ)

end Silmaril.Logic.Lem.Numeric.Test28.Proofs
