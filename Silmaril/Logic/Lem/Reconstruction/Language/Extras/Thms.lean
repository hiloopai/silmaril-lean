module

public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Lowering
public import Silmaril.Logic.Lem.Reconstruction.Language.PatternThms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Extras

/-! # Realization by the scalar, vector, record and sugar rules -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras
open Core Expression Library

variable {T D : TypeModel} {F : Fragment} {g : Store} {ns : Elaboration.Namespace}
  {ps : List String} {sizes : List (String × Nat)} {foreign : Bool} {δ : TyEnv ps.length}

/-- The only external values are the independently typed token assignments. -/
theorem Atoms.realizes {M : @Model (Scalar.types T) F} {E : TokenEnv (Scalar.types T)}
    {v : @Patterns.Ops (Scalar.types T) _ δ}
    (h : ScalarValues v) (data : @Pattern.Includes (Scalar.types T) _ _ M (@Data.model (Scalar.types T)))
    (lib : @Pattern.Includes (Scalar.types T) _ _ M (Scalar.model T))
    (ext : @Pattern.Includes (Scalar.types T) _ _ M (backendModel E g))
    (ok : Condition (Atoms g ns ps sizes foreign) F) :
    letI := Scalar.types T
    Realizes M δ (Atoms.code data.hom lib.hom ext.hom) ok (Atoms.meaning E v) :=
  Proofs.atoms h data lib ext ok

/-- Use the existing emitter for all widths, including nonconstant positions. -/
theorem Vectors.realizes {M : @Model (Numeric.Vector.types T) F} {v : @Patterns.Ops (Numeric.Vector.types T) _ δ}
    (h : Positional v) (lib : @Pattern.Includes (Numeric.Vector.types T) _ _ M (Numeric.Vector.model T))
    (ok : Condition (Vectors ps sizes) F) :
    letI := Numeric.Vector.types T
    Realizes M δ (Numeric.Source.Meaning.Vectors.code lib.hom) ok (Vectors.meaning v) :=
  Proofs.vectors h lib ok

section Records
variable {a : Ty ps.length} {r : RecordLayout ns a} {fs : Fields} (x : Supplied r fs)
  (xs : x.Values (D := D) δ) {get : Selectors (D := D) δ} {make : Constructors (D := D) δ}

/-- Each written field determines exactly its own declaration slot. -/
theorem Supplied.at_slot (i) (h : ∃ j, x.slot j = x.slot i) : x.entry xs h = xs i :=
  Proofs.at_slot x xs i h

/-- On a realized layout the selector equations characterize the introduction. -/
theorem Supplied.make_iff (all : Function.Surjective x.slot) (laws : r.Laws get make) (v : Val δ a) :
    x.Observed xs get v none ↔ v = make r (fun j => x.entry xs (all j)) :=
  Proofs.make_iff x xs all laws v

/-- Every unwritten slot must still agree with the old record. -/
theorem Supplied.replace_iff (laws : r.Laws get make) (v old : Val δ a) :
    x.Observed xs get v (some old) ↔ v = make r (x.replace xs (r.read get old)) :=
  Proofs.replace_iff x xs laws v old

end Records

section Bindings
variable [O : @Pattern.Observations D] {M : @Model D F} (L : Sugar.Library M)
  {l : Pattern.Locals ps.length} {a b : Ty ps.length} {p : Pattern.Pat M a} {ρ : Env δ l.ctx}

/-- Pattern agreement and the open induction hypothesis justify a continuation. -/
theorem Branches.of_match {f : Val δ a → Option (Env δ (p.scope l).ctx)}
    {next : Env δ (p.scope l).ctx → Val δ b} {rest : Sugar.Expr M (p.scope l) b}
    (hit : ∀ x σ, f x = some σ ↔ p.Matches δ x l ρ σ)
    (body : ∀ σ, (rest.lower L).eval M δ σ = next σ) :
    Branches p ρ rest (fun x => (f x).map next) :=
  Proofs.branches L hit body

/-- Discharge the match hypothesis on the typed source pattern, with the
same primitive algebra that interprets the enclosing expression. -/
theorem Branches.of_pattern {src bound} {v : @Patterns.Ops D _ δ}
    (pat : Patterns.Binds ns ps sizes src a bound (l.map Prod.fst) g.values g.ordinary)
    {next : Env δ (p.scope l).ctx → Val δ b} {rest : Sugar.Expr M (p.scope l) b}
    (h : Patterns.Implements v pat.tree p) (scope : bound ++ l = p.scope l)
    (body : ∀ σ, (rest.lower L).eval M δ σ = next σ) :
    Branches p ρ rest (fun x => (scope ▸ pat.match? v x l ρ).map next) :=
  Branches.of_match L (fun x σ => pat.match_iff h scope x ρ σ) body

/-- Restricted quantification ignores misses in either polarity. -/
theorem Branches.quant {all : Bool} {e : Surface.Expr} {d : Sugar.Domain M l.ctx a}
    {rest : Sugar.Expr M (p.scope l) .bool} {k : Val δ a → Option Bool}
    (branch : Branches p ρ rest k) :
    ((Sugar.Expr.quant all d p rest).lower L).eval M δ ρ =
      Query.range δ (d.mem δ ρ) (.test all e) trivial k :=
  Proofs.quant L branch

/-- Observe the internal set as a predicate at the source boundary. -/
theorem Branches.image {e pred : Surface.Expr} {d : Sugar.Domain M l.ctx a}
    {rest : Sugar.Expr M (p.scope l) (Sugar.setTy b)} {k : Val δ a → Option (Val δ (Sugar.Sets.ty b))}
    (h : Sugar.Sets.Realizes D) (branch : Branches p ρ rest (fun x => (k x).map (members δ b))) :
    ((Sugar.Expr.image d p rest).lower L).eval M δ ρ =
      members δ b (Query.range δ (d.mem δ ρ) (.image b e pred) trivial k) :=
  Proofs.image L h branch

/-- Concatenation retains the order and multiplicity of successful matches. -/
theorem Branches.collect {e pred : Surface.Expr} {ts : Term F l.ctx (.list a)}
    {rest : Sugar.Expr M (p.scope l) (.list b)} {k : Val δ a → Option (List (Val δ b))}
    (branch : Branches p ρ rest k) :
    ((Sugar.Expr.collect ts p rest).lower L).eval M δ ρ =
      Query.onList δ (ts.eval M δ ρ) (.collect b e pred) k :=
  Proofs.collect L branch

/-- A refutable do action agrees on misses if the completion is the HOL point. -/
theorem Branches.bindCase {m : Ty ps.length} (op : Term F l.ctx (.arr m (.arr (.arr a b) b)))
    (act : Term F l.ctx m) (miss : F.Const Sugar.arbitraryScheme)
    {rest : Sugar.Expr M (p.scope l) b} {k : Val δ a → Option (Val δ b)}
    (branch : Branches p ρ rest k)
    (point : M Sugar.arbitraryScheme miss (fun _ => b.denote δ) = (b.denote δ).point) :
    ((Sugar.Expr.bindCase op act p miss rest).lower L).eval M δ ρ =
      op.eval M δ ρ (act.eval M δ ρ) (fun x => (k x).getD (b.denote δ).point) :=
  Proofs.bindCase L op act miss branch point

/-- An irrefutable action requires no law on the module bind. -/
theorem Branches.bind {m : Ty ps.length} (op : Term F l.ctx (.arr m (.arr (.arr a b) b)))
    (act : Term F l.ctx m) (total : p.irrefutable = true)
    {rest : Sugar.Expr M (p.scope l) b} {k : Val δ a → Option (Val δ b)}
    (branch : Branches p ρ rest k) :
    ((Sugar.Expr.bind op act p total rest).lower L).eval M δ ρ =
      op.eval M δ ρ (act.eval M δ ρ) (fun x => (k x).getD (b.denote δ).point) :=
  Proofs.bind L op act total branch

open Classical in
/-- The element expressions denote membership in the displayed set. -/
theorem Binders.display (h : Sugar.Sets.Realizes D) (Q : Sugar.EqualityAt M a) {n : Nat}
    (ts : Fin n → Term F l.ctx a) :
    ((Sugar.Expr.set Q (List.ofFn ts)).lower L).eval M δ ρ =
      members δ a (packSet δ a (fun y => decide (∃ i, (ts i).eval M δ ρ = y))) :=
  Proofs.display L h Q ts

end Bindings

end Silmaril.Logic.Lem.Reconstruction.Language.Extras
