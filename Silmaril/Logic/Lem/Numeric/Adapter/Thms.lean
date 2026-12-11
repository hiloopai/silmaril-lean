module

public import Silmaril.Logic.Lem.Numeric.Adapter.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Result
public import Silmaril.Logic.Lem.Elaboration.Defs
public import Silmaril.Logic.Lem.Classes.Interpretation.Defs
import Silmaril.Logic.Lem.Classes.Adapter.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Numeral
import Silmaril.Proofs.Logic.Lem.Numeric.Adapter
import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Logic.Lem.Numeric.Source.Thms

/-! # Observations of linked numeric symbols -/

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration (Frame Key Namespace components)
open Core (Ctx Term TyEnv Env)

variable {w : Frame}
    {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {e : Surface.ExprNode} {a : Core.Ty ps.length} {t : Term w.frag Γ a}

/-- An ambiguous nonempty literal has one valid element key at every
position, including when the vector is never consumed by a family. -/
theorem Operations.vector_agreement {w : Elaboration.World} {ns ps ls Γ T r sp x xs hint δ go u} (o : Operations T w r)
    (h : o.hookKeys ns ps go ls Γ δ ⟨sp, .vector (x :: xs)⟩ hint = some (.ok u))
    (amb : ¬ TupleShape.clear u.1) :
    ∃ k, TupleShape.Valid k ∧ u.1 = Vector.vec (TupleShape.lower k) (x :: xs).length ∧
      ∀ i, Group w ns ps ls Γ δ ((x :: xs).get i).val k :=
  Proofs.vector_agreement o h amb

/-- The same assignment and ordinary arguments work in every environment.
Heterogeneous equality accounts for Core's carrier transport at instantiation. -/
theorem Call.denotes (h : Call w ns ps ls Γ e t) :
    letI := w.types
    ∃ p x f, e = .ident p ∧ ls.finIdxOf? p.root.val = none ∧
      ns.Resolves (components p) x ∧ w.familyAt x = some f ∧
      ∃ (ν : Assignment f.lengths) (ok : Satisfies f.scheme.ranges ν) (τ : Fin f.arity → Core.Ty ps.length),
        a = (f.scheme.body.erase ν).subst τ ∧
        ∀ (δ : TyEnv ps.length) (ρ : Env δ Γ),
          HEq (t.eval w.runtime δ ρ) (w.runtime _ (f.symbol ν ok) (fun i => (τ i).denote δ)) := by
  cases h with
  | instanceOf ν ok τ free resolved found =>
    exact ⟨_, _, _, rfl, free, resolved, found, ν, ok, τ, rfl, fun _ _ => cast_heq _ _⟩

/-- Use a client's interpretation of a particular canonical family, possibly
on the retained carriers of a preceding world. -/
theorem Imported.atKey {v : Elaboration.World} {path : Surface.Path} {sizes : List Nat}
    {args : List (Core.Ty 0)} {a : Core.Ty 0} {D : Core.TypeModel} {k : Key} {f : Family v.frag}
    (u : Imported v ns path sizes args a) (hd : v.types = D)
    (key : ns.Resolves (components path) k) (found : v.familyAt k = some f) :
    InstanceValue (v.runtimeAt hd) f sizes args u.term :=
  Proofs.atKey u hd key found

/-- A later file extension keeps the original lexical derivation and its
entire family of meanings, irrespective of subsequent visible shadowing. -/
theorem Defines.later {T : Core.TypeModel} {s : Elaboration.Scope} {x : String} {rhs : Surface.Expr}
    {v u : Elaboration.World} (e : Elaboration.Extension v u) (h : Defines T w s x rhs v.frame) :
    Defines T w s x rhs u.frame := Proofs.later e h

/-- The imported value agrees with the original symbolic body at the exact
client arguments. Use `Defines.later` first for an import after further files. -/
theorem Defines.eval_import {T : Core.TypeModel} {v : Elaboration.World} {s : Elaboration.Scope}
    {x : String} {rhs : Surface.Expr} {path : Surface.Path} {sizes : List Nat}
    {args : List (Core.Ty 0)} {a : Core.Ty 0}
    (h : Defines T w s x rhs v.frame) (key : ns.Resolves (components path) (s.key x))
    (u : Imported v ns path sizes args a) :
    ∃ (b : Body w s.visible rhs (s.familySpecs.lookup x)) (hd : w.types = Vector.types T)
      (hv : v.types = Vector.types T) (hs : b.sig.params.sizes.length = sizes.length)
      (ht : b.sig.params.types.length = args.length),
      letI := Vector.types T
      let ν := fun i => sizes.get (Fin.cast hs i)
      let τ := fun i => args.get (Fin.cast ht i)
      agreesWithSpec s x b.sig ∧ ∃ ok : Satisfies b.sig.scheme.ranges ν,
        a = (b.sig.scheme.body.erase ν).subst τ ∧
        HEq (u.term.value (v.runtimeAt hv) Fin.elim0)
          (b.checked.term.eval (w.runtimeAt hd) ν ok (fun i => (τ i).denote Fin.elim0) (fun i => i.elim0)) :=
  Proofs.eval_import h key u

open Elaboration

variable {T : Core.TypeModel} {t : Surface.Target} {fs : List Surface.File}
    (dev : DevelopmentWith (rules t T) (Vector.types T) fs)
    {s : Scope} {sp : Surface.Span} {p : Publication}

/-- Under the numeric policy an installed plain binding comes from an
active input and realizes its checked symbolic body in the final world. -/
theorem linked_definition {ts b}
    (h : Job.install s ⟨sp, .value (.plain ts b)⟩ p ∈ dev.files.jobs) :
    InSources fs s.path (.value (.plain ts b)) ∧ selected t ts = true ∧
      ∃ x rhs, bindingRhs b = some (x, rhs) ∧ p = {families := [x.val]} ∧
        ∃ w, Defines T w s x.val rhs dev.world.frame :=
  Proofs.linked_definition dev h

/-- The exported signature comes from its frozen lexical environment.
The final family retains both arities, all ranges and the entire type. -/
theorem linked_spec {k ns ty} (h : dev.familySpec k = some (ns, ty)) :
    ∃ (sig : Source.Signature) (f : Family dev.world.frag), Source.SpecifiesIn ns ty sig ∧
      dev.world.familyAt k = some f ∧ sig.profile = f.profile :=
  Proofs.linked_spec dev h

section Imports

variable {r : Rules} {k : Key} {p : Surface.Path} {ns : Namespace}
    {sizes : List Nat} {args : List (Core.Ty 0)} {a : Core.Ty 0}
    {t : Surface.Target} {T D : Core.TypeModel} {fs : List Surface.File}
    (inc : (rules t T).Included r) (b : DevelopmentWith r D fs)

/-- The explicit Core import is complete for the public families of any
policy containing the numeric rule. No inference or witness search is needed. -/
theorem specialize_iff (p : Surface.Path) (sizes : List Nat) (args : List (Core.Ty 0)) (a : Core.Ty 0) :
    (∃ u, specialize inc b p sizes args a = .ok u) ↔
      ∃ k f, (publicNames b.exports).Resolves (components p) k ∧ b.world.familyAt k = some f ∧
        InstanceType f.profile sizes args a :=
  Proofs.specialize_iff inc b p sizes args a

/-- Once the spelling resolves, only the installed profile determines
acceptance. This includes constructor families and their aliases. -/
theorem specialize_at {f : Family b.world.frag} (key : (publicNames b.exports).Resolves (components p) k)
    (found : b.world.familyAt k = some f) :
    (∃ u, specialize inc b p sizes args a = .ok u) ↔ InstanceType f.profile sizes args a :=
  Proofs.specialize_at inc b key found

/-- A registration in a linked file suffices. Its original profile
determines acceptance even for a later public spelling of the key. -/
theorem specialize_pending {s d pub x ascii sig} (job : Elaboration.Job.install s d pub ∈ b.files.jobs)
    (pending : pub.pendingFamily = some (x, ascii, sig))
    (key : (publicNames b.exports).Resolves (components p) (s.key x)) :
    (∃ u, specialize inc b p sizes args a = .ok u) ↔ InstanceType sig.profile sizes args a := by
  obtain ⟨_, found, eq⟩ := b.pendingFamily job pending
  rw [eq, specialize_at inc b key found]

/-- In declaration order the admission test means precisely the
written ranges and the instantiated type from the defining namespace. -/
theorem instanceType_source {ty sig} (formed : Source.SpecifiesIn ns ty sig)
    (env : String → Nat) (tys : String → Core.Ty 0) :
    InstanceType sig.profile (sig.params.sizes.map env) (sig.params.types.map tys) a ↔
      (∀ c ∈ (ty.quant.getD ⟨[], [], []⟩).ranges, Source.rangeHolds env c) ∧
      a = (sig.scheme.body.erase (fun j => env (sig.params.sizes.get j))).subst
        (fun j => tys (sig.params.types.get j)) := by
  rw [← formed.2.2.2.2.1.holds_iff env]
  simp [InstanceType, Source.Signature.profile]

/-- Recover the lexical signature and characterize all its explicit
imports using the original source ranges under a named assignment. -/
theorem specialize_source (dev : DevelopmentWith (rules t T) (Vector.types T) fs)
    {ty} (spec : dev.familySpec k = some (ns, ty))
    (key : (publicNames dev.exports).Resolves (components p) k) :
    ∃ sig, Source.SpecifiesIn ns ty sig ∧
      ∀ (env : String → Nat) (tys : String → Core.Ty 0) a,
        (∃ u, specialize (Elaboration.Component.refl (D := Vector.types T) _).rules dev p
          (sig.params.sizes.map env) (sig.params.types.map tys) a = .ok u) ↔
          (∀ c ∈ (ty.quant.getD ⟨[], [], []⟩).ranges, Source.rangeHolds env c) ∧
          a = (sig.scheme.body.erase (fun j => env (sig.params.sizes.get j))).subst
            (fun j => tys (sig.params.types.get j)) := by
  obtain ⟨sig, f, formed, found, eq⟩ := linked_spec dev spec
  refine ⟨sig, formed, fun env tys a => ?_⟩
  rw [specialize_at _ dev key found, ← eq, instanceType_source formed]

/-- After a conservative extension, a spelling of the same key
can be imported at the same arguments and has the same value. -/
theorem specialize_after {w : World} (e : Extension w b.world) {q : Surface.Path}
    (u : Imported w ns q sizes args a)
    (before : ns.Resolves (components q) k) (after : (publicNames b.exports).Resolves (components p) k) :
    ∃ z, specialize inc b p sizes args a = .ok z ∧
      @Core.Term.value _ w.types _ _ (b.world.runtimeAt e.types_eq) z.term Fin.elim0 =
        @Core.Term.value _ w.types _ _ w.runtime u.term Fin.elim0 :=
  Proofs.specialize_after inc b e u before after

end Imports

section Numerals

open Core (TypeModel Model Fragment TyEnv Env Term Val)
open Classes.Adapter (numeralClass conversion)
variable {T : TypeModel} {F : Fragment} {s : Source.Signature} {a : s.params.Ty} {b : Core.Ty s.params.types.length}

/-- No user binder or size assignment can capture the closed conversion. -/
theorem eval_liftClosed (M : @Model (Vector.types T) F) (ls : Source.Locals s)
    (u : Term F Fin.elim0 b) (same : ∀ ν, Satisfies s.scheme.ranges ν → b = a.erase ν)
    (ν : Assignment _) (ok : Satisfies s.scheme.ranges ν) (δ : TyEnv _)
    (ρ : @Env _ _ (Vector.types T) δ (Source.ctx ls ν)) :
    letI := Vector.types T
    HEq ((liftClosed ls u same).eval M ν ok δ ρ) (u.value M δ) :=
  Proofs.eval_liftClosed M ls u same ν ok δ ρ

/-- All admitted assignments and lexical environments share one closed
term. Decode its dictionary with `Numeral.denotes`. -/
theorem Lifted.denotes {w : Frame} {ns ls raw k u}
    (h : Lifted w ns (s := s) ls raw k a u) (hd : w.types = Vector.types T) :
    letI := Vector.types T
    ∃ (b : Core.Ty s.params.types.length) (v : Term w.frag Fin.elim0 b),
      Numeral w ns s.params.types raw k b v ∧
      ∀ ν (ok : Satisfies s.scheme.ranges ν), b = a.erase ν ∧
        ∀ δ ρ, HEq (u.eval (w.runtimeAt hd) ν ok δ ρ) (v.value (w.runtimeAt hd) δ) := by
  cases h with
  | @mk b u same valid =>
    exact ⟨b, u, valid, fun ν ok => ⟨same ν ok, eval_liftClosed (w.runtimeAt hd) ls u same ν ok⟩⟩

/-- The class rule supplies selected evidence, interpreted with no implicit
inputs. Different instances need not return the raw natural number. -/
theorem Numeral.denotes {w : Elaboration.Frame} {ns ps raw k a u} (h : Numeral w ns ps raw k a u) :
    ∃ (base : TypeModel) (hd : w.types = Library.Scalar.types base)
      (rs : List (Classes.Entry w.frag)) (p : Classes.Evidence w.frag ⟨numeralClass, a⟩),
      letI := Library.Scalar.types base
      Classes.Selected rs p ∧ ∀ δ, ∃ v : Val δ (numeralClass.dict a),
        p.interpret (w.runtimeAt hd) δ (fun _ => none) = some v ∧
        u.value (w.runtimeAt hd) δ = (Classes.Dictionary.get δ v conversion : Nat → Val δ a) k := by
  cases h with
  | @mk policy base w hr m hd lib ns ps raw k a u low conv =>
    obtain ⟨rs, _, p, hp, meaning⟩ := conv.denotes (by simp [hr])
    exact ⟨base, hd, rs, p, hp, fun δ => meaning δ (fun i => i.elim0)⟩

end Numerals

end Silmaril.Logic.Lem.Numeric.Adapter
