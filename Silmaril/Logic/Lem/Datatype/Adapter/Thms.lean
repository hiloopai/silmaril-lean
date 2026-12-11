module

public import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Regular
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Declared

/-! # Datatype guarantees after further linked files -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration
variable (P : Prepared)

/-- The source occurrence supplies existence. Uniqueness at its original
path and ordered member names identifies the carriers and all exports. -/
theorem Declared.regular {P : Prepared} {v : World} {ds} {S : Schema}
    (src : Declared P v S.header.modulePath ds)
    (names : (Source.inductives ds).map (·.name.val) = S.header.names)
    (same : UniqueAt P S) :
    ∃ h : S.group.Realizes v.types,
      ∀ i c x, (S.group.body i).constructorName c = some x → Exports v.frame h i c x :=
  Proofs.regular src names same

/-- For an abbreviation at any position in a regular or indexed group,
recover the preceding scope, the ordinary formation and its original
tuple grouping. The allocation ledger, local name and exports all
retain precisely this entry. -/
theorem Assigned.abbreviation {P : Prepared} {s : Scope} {ds : List Surface.TypeDef} (a : Assigned P s ds) {pre d post rhs}
    (pos : ds = pre ++ d :: post) (src : d.body = .abbrev rhs) :
    let p := Source.profile d.params
    let out := s.install a.pub (.types ds)
    ∃ (F : Source.Env) (t : p.Ty) (saved : Option (TupleShape.Symbolic.Key t)),
      let entry := Source.Entry.mk p t saved
      Source.DeclaresAll s.path (environment a.batch.before s.visible ds) pre F ∧
      Source.Forms F p rhs.val (.ty t) ∧ Source.Frozen F p rhs.val t saved ∧
      P.ledger.visible.lookup (s.key d.name.val) = some entry ∧
      out.visible.typeBindingAt [d.name.val] = some entry ∧
      out.exports.typeBindingAt [d.name.val] = some entry :=
  Proofs.abbreviation a pos src

/-- A use of an installed type specializes the original body by
simultaneous substitution in its separate numeric and ordinary slots. -/
theorem Assigned.instantiates {P : Prepared} {s : Scope} {ds : List Surface.TypeDef}
    (a : Assigned P s ds) {d : Surface.TypeDef} (mem : d ∈ ds) {e : Source.Entry}
    (binding : a.batch.scope.visible.lookup (s.key d.name.val) = some e)
    {ps : List String} {ts : List Surface.Ty} {args : List (Source.Arg (rigidProfile ps))}
    (children : TypeArgs (s.install a.pub (.types ds)).visible ps ts args)
    (ok : Source.Arg.Fits args e.params) :
    TypeIn (s.install a.pub (.types ds)).visible ps (.app ⟨d.name, []⟩ ts)
      (bindingType e args ok) := by
  obtain ⟨_, _, same, lookup, _⟩ := a.binding d mem
  cases Option.some.inj (same.symm.trans binding)
  exact TypeIn.binding lookup children ok

theorem Allocation.instantiates {P : Prepared} {s : Scope} {ds : List Surface.TypeDef}
    (a : Allocation P s ds) {d : Surface.TypeDef} (mem : d ∈ ds) {e : Source.Entry}
    (binding : a.batch.scope.visible.lookup (s.key d.name.val) = some e)
    {ps : List String} {ts : List Surface.Ty} {args : List (Source.Arg (rigidProfile ps))}
    (children : TypeArgs (s.install (publication a.batch) (.types ds)).visible ps ts args)
    (ok : Source.Arg.Fits args e.params) :
    TypeIn (s.install (publication a.batch) (.types ds)).visible ps (.app ⟨d.name, []⟩ ts)
      (bindingType e args ok) :=
  (Assigned.regular a).instantiates mem binding children ok

variable {P} {w v : World} (e : Extension w v) {H : Header} {G : Group H}

/-- A public constructor retains both its canonical identity and its
runtime equation through the extension of any number of files. -/
theorem Exposes.after {h : G.Realizes w.types} {i : H.Index} {c : G.Tag i} {name : String}
    (hc : Exposes w.frame h i c name) :
    letI := w.types
    ∃ z : v.frag.Const (scheme G i c), v.lookup (H.modulePath ++ [name]) = some ⟨_, z⟩ ∧
      ∀ δ xs, Curried.uncurry δ _ _ (v.runtimeAt e.types_eq _ z δ) xs = h.make anchor δ i c xs := by
  obtain ⟨z, k, eq⟩ := hc
  refine ⟨e.hom _ z, e.lookup k, fun δ xs => ?_⟩
  exact (congrArg (fun (M : @Model w.types w.frag) => @Curried.uncurry _ w.types δ _ _ _ (M _ z δ) xs)
    e.runtime_reduct).trans (eq δ xs)

/-- Transport the entire family through any subsequent file extensions.
The specialization at each width still computes the tagged introduction. -/
theorem family_after {D : TypeModel} (hd : w.types = D) (h : G.Realizes D)
    (f : Pattern.Includes (w.runtimeAt hd) h.model) (i : H.Index) (c : G.Tag i)
    (ν : Sizes H.lengths) (ok : Numeric.Satisfies (G.ctorScheme i c).ranges ν) (δ : TyEnv H.params) :
    HEq ((v.runtimeAt (e.types_eq.trans hd)) _
      ((((G.ctorFamily i c).map f.hom).map e.hom).symbol ν ok) δ)
      (Curried.curry δ _ _ (h.make ν δ i c)) := by
  let g := e.includes hd f
  exact (heq_of_eq ((G.ctorFamily i c).eval_map g.hom _ _ g.agrees ν ok δ)).trans
    (G.ctorFamily_eval i c h ν ok δ)

/-- The canonical family survives later imports at *all* numeric assignments.
Its symbols denote the corresponding curried injections. -/
theorem ExposesFamily.after {h : G.Realizes w.types} {i : H.Index} {c : G.Tag i} {name : String}
    (hc : ExposesFamily w.frame h i c name) :
    letI := w.types
    ∃ f : Pattern.Includes (v.runtimeAt e.types_eq) h.model,
      v.familyAt (H.modulePath ++ [name]) = some ((G.ctorFamily i c).map f.hom) ∧
      ∀ ν ok δ, HEq (v.runtimeAt e.types_eq _ (((G.ctorFamily i c).map f.hom).symbol ν ok) δ)
        (Curried.curry δ _ _ (h.make ν δ i c)) := by
  obtain ⟨f, found⟩ := hc
  exact ⟨e.includes rfl f, e.family found, family_after e rfl h f i c⟩

namespace Mixed.Exports
variable {heads : H.Index → TypeCtor} {L : Indexed.Labels G heads} {h : L.Realizes w.types}
  {i : H.Index} {c : G.Tag i} {x : String}

/-- The published ordinary symbol computes the curried tree injection
at every assignment of the parameters of this member. -/
theorem ordinary (hc : Mixed.Exports w.frame h i c x) (plain : (heads i).numArity = 0) :
    letI := w.types
    ∃ z : w.frag.Const ⟨_, L.ctorTy i c anchor⟩, w.lookup (H.modulePath ++ [x]) = some ⟨_, z⟩ ∧
      ∀ δ, w.runtime _ z δ = Curried.curry δ _ _ (h.make i (anchor, δ) c) := by
  obtain ⟨f, found⟩ := hc
  let _ := w.types; rw [ite_eq_left plain] at found
  exact ⟨f.hom _ (.ctor i c anchor), found, fun δ => congrFun (congrFun (congrFun f.agrees _) _) δ⟩

/-- A sized member's actual family implements the injection at every width. -/
theorem family (hc : Mixed.Exports w.frame h i c x) (sized : (heads i).numArity ≠ 0) :
    letI := w.types
    ∃ f : Pattern.Includes w.runtime h.model,
      w.familyAt (H.modulePath ++ [x]) = some ((L.ctorFamily i c).map f.hom) ∧
      ∀ ν ok δ, HEq (w.runtime _ (((L.ctorFamily i c).map f.hom).symbol ν ok) δ)
        (Curried.curry δ _ _ (h.make i (ν, δ) c)) := by
  obtain ⟨f, found⟩ := hc
  let _ := w.types; rw [ite_eq_right sized] at found
  exact ⟨f, found, fun ν ok δ => (heq_of_eq ((L.ctorFamily i c).eval_map f.hom _ _ f.agrees ν ok δ)).trans
    (L.ctorFamily_eval i c ν h δ ok)⟩

end Mixed.Exports

variable {ps ls : List String} {Γ : Ctx ps.length ls.length} {ns : Namespace} {fs : Fields}
  {R : Record P w.types ps.length} {base : Option (Child w.frag Γ R.branch.self)}

theorem Inputs.observe_after (xs : Inputs R ns fs base)
    (f : @Pattern.Includes w.types _ _ w.runtime R.branch.law.model)
    (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) (j : R.branch.Slot) :
    letI := w.types
    R.branch.project δ (((xs.emit f).map e.hom).eval (v.runtimeAt e.types_eq) δ ρ) j =
      (xs.slots j).meaning w.runtime δ ρ := by
  let _ := w.types
  rw [Term.eval_map, e.runtime_reduct]
  exact xs.observe f δ ρ j

variable {ds : List Surface.TypeDef} {r q : Rules} {t : Surface.Target}
  {inputs : List Surface.File} {path : Key} {D : TypeModel}

/-- A client that has already recovered a declaration rule can move
its entire postcondition to the final world without any policy premises. -/
theorem Declaration.after (e : Extension w v) {before : Frame} {s d pub}
    (rule : Declaration P before s d pub w.frame) : Declaration P before s d pub v.frame :=
  Proofs.after e rule

theorem governed (P : Prepared) (t : Surface.Target) (ds : List Surface.TypeDef) :
    Governed P (P.rules t) ds :=
  fun _ _ _ _ _ h => h.resolve_right fun ⟨_, bad⟩ => bad

theorem Governed.union (l : Governed P r ds) (h : Governed P q ds)
    (eq : r.target = q.target) : Governed P (r.union q eq) ds :=
  Proofs.governed_union l h eq

theorem Governed.patterns (profile : Pattern.Linker.Profile) (t : Surface.Target) (D : TypeModel) :
    Governed P (Pattern.Linker.rulesWith profile t D) ds :=
  Proofs.pattern_governed profile t D

/-- Every source type group reaches the final world, including nested modules
and typed imports. In a union, rule inversion is needed only for this group. -/
theorem declaredIn (b : DevelopmentWith r D inputs) (owns : Governed P r ds)
    (src : InSources inputs path (.types ds)) : Declared P b.world path ds :=
  Proofs.declaredIn b owns src

theorem declared (b : DevelopmentWith (P.rules t) P.types inputs)
    (src : InSources inputs path (.types ds)) : Declared P b.world path ds :=
  declaredIn b (governed P t ds) src

theorem declaredWithPatterns
    (b : DevelopmentWith ((P.rules t).union (Pattern.Linker.rulesWith P.patternProfile t P.types) rfl)
      P.types inputs)
    (src : InSources inputs path (.types ds)) : Declared P b.world path ds :=
  declaredIn b ((governed P t ds).union (.patterns P.patternProfile t P.types) rfl) src

end Silmaril.Logic.Lem.Datatype.Adapter
