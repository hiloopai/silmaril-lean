module

public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.Directives.Linker.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Presentation
public import Silmaril.Logic.Lem.Directives.Linker.Use
public import Silmaril.Logic.Lem.Elaboration.Thms
public import Silmaril.Logic.Lem.ToHOL.Defs
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Comparison
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Transport
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Source
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Publication
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Ordinary
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Use

/-! # Directive correctness at the declaration site and after further linking -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Core Elaboration
variable {w u v : World} {k : Key} {sig : Signature} {t : Surface.Target}

/-- Exact typed syntax, including only the symbols at actual occurrences.
No decision procedure is required for the rest of the fragment. -/
theorem sameSyntaxWith_iff {F : Fragment} {n d} {Γ : Ctx n d} {a} (cmp : SymbolEq F)
    (x y : Term F Γ a) :
    (sameSyntaxWith cmp x.erase y.erase).isSome ↔
      x = y ∧ ∀ r ∈ ToHOL.refs x, (cmp r.scheme r.sym r.sym).isSome :=
  Proofs.syntax_iff cmp x y

/-- Exact acceptance after one beta pass. The returned certificate
proves denotational equality of the original bodies in every model. -/
theorem compareBodiesWith_iff {F : Fragment} {s : Scheme} (cmp : SymbolEq F) (x y : Body F s) :
    (compareBodiesWith cmp x y).isSome ↔
      beta x = beta y ∧ ∀ r ∈ ToHOL.refs (beta x), (cmp r.scheme r.sym r.sym).isSome :=
  Proofs.compare_iff cmp x y

/-- The default syntactic check compares the full result spine after
one beta pass. Opaque symbols can still prevent acceptance. -/
theorem compareFunctionsWith_iff {F : Fragment} {s : Scheme} (cmp : SymbolEq F) (x y : Body F s) :
    (compareFunctionsWith cmp x y).isSome ↔
      beta (Inline.eta x) = beta (Inline.eta y) ∧
        ∀ r ∈ ToHOL.refs (beta (Inline.eta x)), (cmp r.scheme r.sym r.sym).isSome := by
  simpa only [compareFunctionsWith, Option.isSome_map] using
    compareBodiesWith_iff (s := s) cmp (Inline.eta x) (Inline.eta y)

theorem Preserves.frame_eq {s d p before after} (h : Preserves t before s d p after) :
    after = before := by cases h <;> rfl

theorem Preserves.not_template {s d p before after} (h : Preserves t before s d p after) :
    isTemplate t d.val = false := Proofs.preserves_not_template h

/-- An empty RHS supplies no body, even on its own target. -/
theorem undefined_not_template (t dst : Surface.Target) (p : Surface.Path)
    (xs : List Surface.Name) :
    isTemplate t (.directive (.termRep dst .function p xs .undefined)) = false := rfl

/-- An explicit representation locks the canonical key for this target,
including an empty RHS and references through other visible spellings. -/
theorem representation_locked {ns p q xs rhs}
    (site : .directive (.termRep t .function q xs rhs) ∈ sources ns p k) :
    locked t ns p k := by
  have selected : (t == t) = true := by cases t <;> rfl
  exact List.any_eq_true.mpr ⟨_, site, selected⟩

/-- A type-only key cannot supply a saved expansion. -/
theorem no_inline_of_no_symbol (absent : w.lookup k = none) : w.inlineAt k = none := by
  cases w.inlineAt k with
  | none => rfl
  | some b => cases absent.symm.trans b.found

/-- Adding the unavailable-signature rules cannot bypass a template equation. -/
theorem Accounts.unavailable {node} (mark : isTemplate t node) :
    Accounts t (Unavailable.rules t) node := by
  refine ⟨?_, False.elim⟩
  intro _ _ _ _ _ h
  cases h.1 <;> contradiction

/-- A grouping promised by an ASCII specification is justified by the written type. -/
theorem Preserves.promised_shape {t w s l x y src p v b}
    (h : Preserves t w s ⟨l, .spec x (some y) src⟩ p v)
    (found : (s.install p (.spec x (some y) src)).promisedKey x.val = some b) :
    ∃ sig, SpecifiesIn s.visible src sig ∧ ∃ key : Shape.Scheme sig.scheme,
      Shape.TypeOf s.visible sig.params src.body.val key.val ∧ b = ⟨sig.scheme, key⟩ :=
  Proofs.promised_shape h found

/-- The ASCII spelling denotes the original key in both namespaces. -/
theorem published_alias (s : Scope) (d : Surface.DeclNode) (sym : Subject) (x : String) :
    let out := s.install (adminPub s sym (.ascii x true)) d
    out.visible.values.lookup x = some sym.key ∧ out.exports.values.lookup x = some sym.key :=
  Proofs.published_alias s d sym x

/-- Recover the spellings and exact discharge from an original source
occurrence, including an ASCII directive between a val and its definition.
For the standalone policy use `Accounts.self`. -/
theorem linked_ascii {r : Rules} {D : Core.TypeModel} {inputs owner p name}
    (b : DevelopmentWith r D inputs)
    (covers : Accounts r.target r (.directive (.asciiRep .all .function p name)))
    (src : InSources inputs owner (.directive (.asciiRep .all .function p name))) :
    LinkedAlias b.world owner p name :=
  Proofs.linked_ascii b covers src

/-- With the unavailable policy first, each unrestricted spelling refers
to either a realized symbol or a type-only key absent from both runtimes.
Successful source links and continuations check registry separation. -/
theorem linked_ascii_or_unavailable {r : Rules} {D : Core.TypeModel} {inputs owner p name}
    (b : DevelopmentWith ((Unavailable.rules r.target).union r rfl) D inputs) (checked : b.separated)
    (covers : Accounts r.target r (.directive (.asciiRep .all .function p name)))
    (src : InSources inputs owner (.directive (.asciiRep .all .function p name))) :
    LinkedAlias b.world owner p name ∨ UnavailableAlias b.world owner p name :=
  Proofs.linked_ascii_or_unavailable b checked covers src

/-- Readback sees the new operation first and preserves the previous ones. -/
theorem Metadata.published {s d sym op} (m : Metadata s d sym op) (on : installs t d) :
    operations (s.install (adminPub s sym op) (.directive d)).visible t sym =
      op :: operations s.visible t sym :=
  Proofs.published_metadata m on

theorem Denotes.map {b : Body w.frag sig.scheme} (h : Denotes w.frame u.frame k sig b)
    (e : Extension w u) (f : Extension u v) :
    Denotes v.frame v.frame k sig (b.map (e.comp f).hom) :=
  Proofs.denotes_map e f h

/-- The *same* canonical symbol works at every use site, including
open terms under further binders. -/
theorem Denotes.instances {b : Body v.frag sig.scheme} (h : Denotes v.frame v.frame k sig b) :
    ∃ c : v.frag.Const sig.scheme, v.lookup k = some ⟨sig.scheme, c⟩ ∧
      ∀ {n d} (Γ : Ctx n d) (args : Fin sig.scheme.arity → Ty n),
        let ref : Ref v.frag n := ⟨sig.scheme, c, args⟩
        Same v.frame (insertBody (Γ := Γ) ref b) (.global ref) := by
  obtain ⟨_, c, hc, eq⟩ := h
  exact ⟨c, hc, fun _ args => eval_insertBody v.runtime ⟨sig.scheme, c, args⟩ b eq.symm⟩

theorem Installs.realized {s d p cs} (h : Installs t w.frame s d p u.frame cs)
    (ok : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c)
    (e : Extension w u) (f : Extension u v) : Realized t s d.val p v :=
  Proofs.realized e f h ok

/-- A function replacement publishing a name checks its curried
source at the preceding signature. Later jobs preserve the equation. -/
theorem Installs.definesPromise {s l dst id xs e p cs x}
    (h : Installs t w.frame s ⟨l, .directive (.termRep dst .function id xs (.replacement e))⟩ p u.frame cs)
    (key : p.values = [x]) (ok : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c)
    (first : Extension w u) (rest : Extension u v) :
    DefinesPromise t dst s x id xs e v :=
  Proofs.definesPromise first rest h key ok

/-- Every active directive in the input of a checked development is
accounted for by preservation or by a source equation in the final world. -/
theorem linked_directive {D : TypeModel} {inputs : List Surface.File} {dir : Surface.Directive}
    (b : DevelopmentWith (rules t) D inputs) (src : InSources inputs k (.directive dir))
    (on : active t (.directive dir)) :
    ∃ (s : Scope) (span : Surface.Span) (p : Publication), s.path = k ∧ p.valid s ∧
      ((∃ a, Preserves t a s ⟨span, .directive dir⟩ p a) ∨ Realized t s (.directive dir) p b.world) :=
  Proofs.linked_effect b .self src on rfl

/-- A selected term template, inline or transformation cannot be
classified as administrative. No equation is assumed by the caller. -/
theorem linked_template {D : TypeModel} {inputs : List Surface.File} {node}
    (b : DevelopmentWith (rules t) D inputs) (src : InSources inputs k node)
    (marked : isTemplate t node) :
    ∃ s p, s.path = k ∧ p.valid s ∧ Realized t s node p b.world :=
  Proofs.linked_template b .self src marked

/-- Invert the declaration rules of a shared policy on this particular
node. Inclusion alone is insufficient if other rules can authorize it. -/
theorem linked_template_of {r : Rules} {D : TypeModel} {inputs : List Surface.File} {node}
    (b : DevelopmentWith r D inputs) (covers : Accounts r.target r node)
    (src : InSources inputs k node) (marked : isTemplate r.target node) :
    ∃ s p, s.path = k ∧ p.valid s ∧ Realized r.target s node p b.world :=
  Proofs.linked_template b covers src marked

/-- Standalone directive rules cannot authorize a foreign expression. -/
theorem no_quote {ns ps ls Γ text a b} (hr : w.rules = some (rules t)) :
    ¬ Lowers w ns ps ls Γ (.backend text) a b :=
  Proofs.no_quote hr

/-- A checked development with an active backend import needs another
adapter. This also applies inside a nested module. -/
theorem no_backend_import {D : TypeModel} {inputs : List Surface.File} {act ts xs}
    (src : InSources inputs k (.backendModules act ts xs)) (on : selected t ts) :
    IsEmpty (DevelopmentWith (rules t) D inputs) :=
  ⟨fun b => Proofs.no_backend_import b src on⟩

theorem Same.map {n d : Nat} {Γ : Ctx n d} {a : Ty n} {b c : Term w.frag Γ a}
    (eq : Same w.frame b c) (f : Extension w v) :
    Same v.frame (b.map f.hom) (c.map f.hom) :=
  Proofs.same_map f eq

variable {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {e : Surface.ExprNode} {a : Ty ps.length} {b : Term w.frame.frag Γ a}

/-- The entire resolved application, including hidden type instances,
must have a unique elaboration consistent with the expected result. -/
theorem applicationTypes_iff {F : Fragment} {n d} {ctx : Ctx n d} {u : Inference.Expr F d}
    {hint dom cod} :
    applicationTypes ctx u hint = some (dom, cod) ↔ DeterminedApplication ctx u hint dom cod :=
  Proofs.applicationTypes_iff

/-- Both children resolve at this scope. The hint uniquely types the
ordinary application before either child is checked for expansion. -/
theorem arrowHint_sound {f x : Surface.Expr} {hint dom cod}
    (h : arrowHint w ns ps ls Γ f x hint = some (dom, cod)) :
    ∃ u v, Resolved (ordinaryWorld w) ns ls f.val u ∧ Resolved (ordinaryWorld w) ns ls x.val v ∧
      DeterminedApplication Γ (.app u v) hint dom cod :=
  Proofs.arrowHint_sound h

/-- The same source expression has an adapter-free derivation at the
same type and with the same value in every local environment. There is
no premise about the result of running the checker or expander. -/
theorem ordinary (hr : w.rules = some (rules t)) (h : Lowers w ns ps ls Γ e a b.erase) :
    ∃ y : Term w.frag Γ a, Lowers (ordinaryWorld w) ns ps ls Γ e a y.erase ∧ Same w.frame b y :=
  Proofs.ordinary hr h

/-- The unexpanded reference has a derivation by the ordinary global rule
and the same denotation at every assignment and local environment. -/
theorem Unfold.ordinary (h : Unfold t w.frame ns ps ls Γ e a b) :
    ∃ (r : Ref w.frag ps.length) (hr : r.type = a), Lowers w ns ps ls Γ e a (.global r) ∧
      Same w.frame b (r.term hr) := by
  cases h with
  | global r _ hl hk _ found eq => exact ⟨r, rfl, .global r hl hk found, eq⟩

/-- The two required judgments suffice to derive an ordinary application,
including when a different adapter checked an argument. -/
theorem Apply.ordinary {cs} (h : Apply t w.frame ns ps ls Γ e a b cs)
    (checked : ∀ c ∈ cs, Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase) :
    ∃ (dom : Ty ps.length) (fn : Term w.frag Γ (.arr dom a)) (arg : Term w.frag Γ dom),
      Lowers w ns ps ls Γ e a (.app fn.erase arg.erase) ∧ Same w.frame b (.app fn arg) := by
  cases h with
  | app fn arg _ _ eq =>
    exact ⟨_, fn, arg, .app (checked _ (.head _)) (checked _ (.tail _ (.head _))), eq⟩

end Silmaril.Logic.Lem.Directives.Linker
