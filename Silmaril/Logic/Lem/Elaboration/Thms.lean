module

public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Core.Institution.Thms
import Silmaril.Proofs.Logic.Lem.Elaboration.Formals
import Silmaril.Proofs.Logic.Lem.Elaboration.FormalInputs
import Silmaril.Proofs.Logic.Lem.Elaboration.Source
import Silmaril.Proofs.Logic.Lem.Elaboration.Block
import Silmaril.Proofs.Logic.Lem.Elaboration.Aliases

/-! # Source elaboration, conservative linking and internal HOL proof transfer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core
variable {D : TypeModel}

variable {w v : World} {ns : Namespace} {ps ls : List String}
variable {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {e : Surface.ExprNode}
variable {l : Linked w.frag ps.length ls.length}

/-- An instance of the exported type determines the substitution for
all its parameters, even under nominal type constructors. -/
theorem Signature.UsesParams.unique_args {sig : Signature} (h : sig.UsesParams) {n : Nat}
    {σ τ : Fin sig.params.length → Ty n} (eq : sig.result.subst σ = sig.result.subst τ) : σ = τ :=
  Proofs.unique_args h eq

/-- A whole hole on a variable admits exactly the same domains as
that variable with no annotation. -/
theorem domainIn_wild_iff (s u t : Surface.Span) (x : Surface.Name) (y : String) :
    DomainIn ns ps ⟨s, .typed ⟨u, .app ⟨x, []⟩ []⟩ ⟨t, .wild⟩⟩ y a ↔
      DomainIn ns ps ⟨u, .app ⟨x, []⟩ []⟩ y a := Iff.rfl

/-- Every anonymous argument, including one nested under an alias,
is determined by the checked domain at this template. -/
theorem PartialDomain.Forms.unique_args {t : Surface.Ty} {sig : Signature} (h : PartialDomain.Forms ns t sig)
    {n : Nat} {σ τ : Fin sig.params.length → Ty n} (eq : sig.result.subst σ = sig.result.subst τ) : σ = τ :=
  h.1.unique_args eq

/-- Preserve the anonymous-only relation in every enclosing scope. -/
theorem PartialDomain.fits_closed {t : Surface.Ty} (h : PartialDomain.written t = []) :
    PartialDomain.FitsIn ns ps t a ↔ PartialDomain.Fits ns t a :=
  Proofs.fits_closed a h

namespace PartialDomain.Template
variable {t : Surface.Ty} (u : Template ns ps t)

/-- A rigid slot refers to the same name in the surrounding signature. -/
theorem rigid_name (i : Fin u.sig.params.length) (h : i.val < (written t).length) :
    ps.get (u.rigid i h) = u.sig.params.get i :=
  (List.finIdxOf?_eq_some_iff.mp (Option.some_get (u.bound i h)).symm).1

/-- The constraints admit precisely the instances that respect the
written parameters. The whole domain determines the substitution. -/
theorem instances (start : Nat) (a : Ty ps.length) :
    (∃ ρ, Inference.Pattern.decode Ty.param ρ (u.pattern start) = a) ↔
      ∃! σ, u.Fixed σ ∧ u.sig.result.subst σ = a :=
  (Proofs.template_instances u start a).trans
    ⟨fun ⟨σ, h, eq⟩ => ⟨σ, ⟨h, eq⟩, fun _ h' => u.formed.1.unique_args (h'.2.trans eq.symm)⟩,
      ExistsUnique.exists⟩

/-- Exactly this fresh block matters. No hole may be hidden even by an alias. -/
theorem holes_eq (start : Nat) (ρ τ : Nat → Ty ps.length) :
    Inference.Pattern.decode Ty.param ρ (u.pattern start) = Inference.Pattern.decode Ty.param τ (u.pattern start) ↔
      ∀ i : Fin u.holes, ρ (start + i.val) = τ (start + i.val) :=
  Proofs.holes_eq u start ρ τ

end PartialDomain.Template

namespace Annotation

/-- If numbering cannot introduce a hole, the ordinary formation
judgment is necessary as well as sufficient. -/
theorem fits_complete {t : Surface.Ty}
    (h : ∀ u k, PartialDomain.numberWith (PartialDomain.written t) t 0 = some (u, k) → k = 0) :
    Fits ns ps t a ↔ TypeIn ns ps t.val a := by
  refine ⟨fun ok => ok.resolve_right ?_, Or.inl⟩
  rintro ⟨_, _, v, _⟩; obtain ⟨u, k, run, nz, _⟩ := v.formed.2
  exact nz (h u k run)

theorem slot_context {n} {ts : List (Ty n)} {a : Ty n} {i}
    (h : ascriptionSlot ts (withAscriptions ls ts).length a = some i) :
    constraintContext ls ts i = Inference.Pattern.encode Inference.Pattern.rigid (.arr a a) :=
  Proofs.slot_context h

/-- A site in the partial-annotation proposal constrains the child
and result to the same pattern from that source position. -/
theorem inner_context {n} {ts : List (Nat × Inference.Pattern n)} {pos} {i}
    (h : ascriptionSlot (ts.map Prod.fst) (withAscriptions ls ts).length pos = some i) :
    ∃ a, (pos, a) ∈ ts ∧ slotContext ls ts Prod.snd i = Inference.Pattern.arrow a a :=
  Proofs.inner_context h

section
open Inference.Pattern (decode)

/-- Before unification, the domains retain every fresh binder slot,
even an ignored component of a nested tuple. No other slot affects them. -/
theorem formal_block {n m} (δ : Fin n → Ty m) (ρ τ : Nat → Ty m) {fuel : Nat}
    {args : List Surface.Pattern} {s e : FormalSlots n} {xs : List (Inference.Pattern n)}
    (run : args.mapM (formalDomain fuel) s = some (xs, e)) :
    s.names.length ≤ e.names.length ∧
      (xs.map (decode δ ρ) = xs.map (decode δ τ) ↔ ∀ i, s.names.length ≤ i → i < e.names.length → ρ i = τ i) :=
  Proofs.formal_block δ ρ τ fuel args run

/-- The exact range of unknowns on which the entire list of site
instances depends. Every index in the range is observable. -/
theorem inner_block {ts : List Surface.Ty} {start stop fuel : Nat}
    {slots : List (Nat × Inference.Pattern ps.length)}
    (run : innerConstraints ns ps fuel ts start = some (slots, stop)) :
    start ≤ stop ∧ slots.map Prod.fst = ts.map (·.span.start.offset) ∧
      ∀ ρ τ : Nat → Ty ps.length,
        slots.map (fun s => decode Ty.param ρ s.2) = slots.map (fun s => decode Ty.param τ s.2) ↔
        ∀ i, start ≤ i → i < stop → ρ i = τ i :=
  Proofs.inner_block run

/-- Before imposing the body constraints, the instances of any
prefix and suffix of the annotations can be chosen independently.
The witness uses the two supplied assignments, with no default. -/
theorem inner_independent {xs ys : List Surface.Ty} {start stop fuel : Nat}
    {slots : List (Nat × Inference.Pattern ps.length)}
    (run : innerConstraints ns ps fuel (xs ++ ys) start = some (slots, stop)) :
    ∃ us vs mid, innerConstraints ns ps fuel xs start = some (us, mid) ∧
        innerConstraints ns ps fuel ys mid = some (vs, stop) ∧ slots = us ++ vs ∧
        ∀ ρ τ : Nat → Ty ps.length, ∃ σ, slots.map (fun s => decode Ty.param σ s.2) =
          us.map (fun s => decode Ty.param ρ s.2) ++ vs.map (fun s => decode Ty.param τ s.2) :=
  Proofs.inner_independent run

end

theorem slot_push {α : Type} [BEq α] {d} {ts : List α} {a : α} {i : Fin d}
    (h : ascriptionSlot ts d a = some i) :
    ascriptionSlot ts (d+1) a = some i.succ :=
  Proofs.slot_push h

/-- In the temporary scope the application enforces the ascription
on both the result and its child. No runtime implementation is needed. -/
theorem ascribed_iff {F : Fragment} {n d} (Γ : Ctx n d) (i : Fin d) (u : Inference.Expr F d)
    (a b : Ty n) (typed : Γ i = .arr a a) :
    (∃ l, Inference.forget l = .app (.var i) u ∧ HasType F Γ l b) ↔
      b = a ∧ ∃ l, Inference.forget l = u ∧ HasType F Γ l a :=
  Proofs.ascribed_iff Γ i u a b typed

end Annotation

theorem Annotated.unique_args {sig : Signature} (h : Annotated e sig) {n : Nat}
    {σ τ : Fin sig.params.length → Ty n} (eq : sig.result.subst σ = sig.result.subst τ) : σ = τ :=
  h.2.unique_args eq

/-- At any fixed interpretation of the written slots, quantifying the
residuals gives exactly the types obtained from solutions of the equations.
This concerns the constraint problem, independent of source hook selection. -/
theorem Annotation.formal_instances {m} (ps : List String) (p : Inference.Pattern ps.length)
    (δ : Fin ps.length → Ty m) {eqs : Inference.Equations (@Inference.Head.arity ps.length)} {μ}
    (h : Inference.solve eqs = some μ) (t : Ty m) :
    let a := p.subst μ
    let xs := a.vars.eraseDups
    (∃ σ, (∀ i, σ (Annotation.writtenSlot ps xs.length i) = δ i) ∧
      (Annotation.quantifyFormals ps a xs).subst σ = t) ↔
      ∃ τ ρ, Inference.Solves τ eqs ∧ Inference.Pattern.decode δ ρ (p.subst τ) = t :=
  Proofs.formal_instances ps p δ h t

/-- Even the implicitly generalized slots are determined by the instance. -/
theorem InferredFormals.unique_args {sig : Signature} (h : InferredFormals w ns e sig) {n : Nat}
    {σ τ : Fin sig.params.length → Ty n} (eq : sig.result.subst σ = sig.result.subst τ) : σ = τ :=
  h.used.unique_args eq

/-- An annotated proposal has a uniquely grouped scheme. Every written
type forms before introducing the scheme's parameters. -/
theorem Proposed.ground_binding {sig : Signature} {b : Body w.frag sig.scheme}
    (h : Proposed w ns e sig b) (written : Annotation.Source.node e ≠ []) :
    Annotation.GroundBinding ns e ∧ TupleShape.clear sig.result :=
  h.annotations.resolve_left written

theorem Proposed.unique_args {sig : Signature} {b : Body w.frag sig.scheme}
    (h : Proposed w ns e sig b) {n : Nat} {σ τ : Fin sig.params.length → Ty n}
    (eq : sig.result.subst σ = sig.result.subst τ) : σ = τ :=
  h.used.unique_args eq

theorem Extension.injective (f : Extension w v) (s : Scheme) :
    Function.Injective (f.hom s) := Proofs.injective f s

theorem Extension.lookup (f : Extension w v) {k : Key} {c : Entry w.frag}
    (h : w.lookup k = some c) : v.lookup k = some (c.map f.hom) :=
  Proofs.lookup f k c h

/-- Reexports, including installations and inline replacements, cannot
alter a bound identity's inferred grouping. -/
theorem Extension.inferred_lookup (f : Extension w v) {k : Key} {c : Entry w.frag}
    (found : w.lookup k = some c) : v.inferred.lookup k = w.inferred.lookup k :=
  Proofs.inferred_lookup f found

theorem Extension.inferred_bound (f : Extension w v) (h : w.inferredBound) : v.inferredBound :=
  Proofs.inferred_bound f h

theorem World.initial_inferredBound : World.initial.inferredBound := by
  intro k b h
  cases h

theorem World.start_inferredBound (r : Rules) (T : TypeModel) : (World.start r T).inferredBound := by
  intro k b h
  cases h

/-- Partial inverse for canonical identities. Fresh primitive batches
have no computable inverse in general, so omit their new slots. -/
abbrev World.Identities (w : World) :=
  ∀ s (c : w.frag.Const s), Option {k : Key // w.lookup k = some ⟨s, c⟩}

def Extension.moveKey (e : Extension w v) (ids : w.Identities) (s : Scheme) (c : w.frag.Const s) :
    Option {k : Key // v.lookup k = some ⟨s, e.hom s c⟩} :=
  (ids s c).map fun ⟨k, h⟩ => ⟨k, e.lookup h⟩

def Extension.trackKeys {w v : World} : Extension w v → w.Identities → v.Identities
  | .id _, ids => ids
  | .note _ _, ids => ids
  | .replace _ _ _, ids => ids
  | .comp f g, ids => g.trackKeys (f.trackKeys ids)
  | .add w k s t fresh g, ids =>
      fun
      | _, .inl c => (Extension.add w k s t fresh g).moveKey ids _ c
      | _, .inr .fresh => some ⟨k, by simp [World.extend]⟩
  | .install w p h, ids =>
      fun
      | _, .inl c => (Extension.install w p h).moveKey ids _ c
      | _, .inr _ => none

theorem Extension.reduct (f : Extension w v) :
    @Model.reduct D _ _ f.hom (@v.model D) = @w.model D := @Proofs.reduct _ _ D f

/-- Declarative derivations typecheck independently of the elaborator. -/
theorem Lowers.hasType (h : Lowers w ns ps ls Γ e a l) : HasType w.frag Γ l a :=
  Proofs.typed h

/-- Scope is frozen at the declaration. Only the global symbols move. -/
theorem Lowers.map (f : Extension w v) (h : Lowers w ns ps ls Γ e a l) :
    Lowers v ns ps ls Γ e a (l.map f.hom) := Proofs.transport f h

theorem Checked.check_erase (b : Checked w ns ps ls Γ e a) :
    b.term.erase.check Γ a = some b.term :=
  (Linked.check_eq_some_iff b.term).mpr rfl

/-- A closed term has empty contexts. A schema closes over every
pointed type assignment and every local environment. -/
def ClaimBody.sentence : ClaimBody w ns e → Sentence w.frag
  | .concrete t => t.term.close
  | .schema _ _ _ _ t => t.term.close

def Obligation.sentence (c : Obligation v) : Sentence v.frag :=
  c.body.sentence.map c.extension.hom

theorem Claim.obligation_sentence (c : Claim v) :
    c.obligation.sentence = c.term.close := rfl

theorem Obligation.sentence_map (c : Obligation w) (f : Extension w v) :
    (c.map f).sentence = c.sentence.map f.hom := by
  exact congrArg Term.close (Term.map_comp c.extension.hom f.hom c.body.sentence.body)

theorem Claim.lowers (c : Claim v) :
    Lowers v c.scope [] [] Fin.elim0 c.source.val .bool c.term.erase := by
  rw [Claim.term, Term.erase_map]
  exact c.checked.lowers.map c.extension

theorem Claim.value_origin (c : Claim v) :
    @Claim.value _ D c = @Term.value _ D _ _ (@c.origin.model D) c.checked.term Fin.elim0 := by
  simp only [Claim.value, Claim.term, Term.value, Term.eval_map, Extension.reduct]
  rfl

theorem Claim.run_at (c : Claim v) (h : v.types = D) :
    c.run = @Term.value _ D _ _ (v.runtimeAt h) c.term Fin.elim0 := by cases h; rfl

theorem Claim.run_origin (c : Claim v) :
    c.run = @Term.value _ c.origin.types _ _ c.origin.runtime c.checked.term Fin.elim0 := by
  rw [c.run_at c.extension.types_eq]
  simp only [Claim.term, Term.value, Term.eval_map, Extension.runtime_reduct]
  rfl

theorem Claim.run_map (f : Extension w v) (c : Claim w) : (c.map f).run = c.run := by
  rw [Claim.run_origin, Claim.run_origin]
  rfl

theorem Claim.value_map (f : Extension w v) (c : Claim w) :
    @Claim.value _ D (c.map f) = @Claim.value _ D c := by
  rw [Claim.value_origin, Claim.value_origin]
  rfl

variable {t : Surface.Target} {inputs : List Surface.File}

/-- Initial file visibility consists exactly of registered exports reachable
from a full file import or that interface's resolved requirements. -/
theorem mem_startScope_iff {reg : Registry} {f : Surface.File} {name x : String} {m : Namespace} :
    (x, m) ∈ (startScope reg f name).visible.modules ↔
      (∃ i, (x, i) ∈ reg ∧ i.exports = m) ∧
      ∃ p ∈ f.imports, ∃ i, p.rest = [] ∧ reg.lookup p.root.val = some i ∧
        (x = p.root.val ∨ x ∈ i.requires) :=
  Proofs.visible_files

variable {reg : Registry}

theorem Build.ordered (b : Build t reg w inputs) :
    inputs.Perm b.order ∧ Ordered (reg.map Prod.fst) b.order := ⟨b.perm, Proofs.ordered b.files⟩

theorem DevelopmentWith.key_injective {r} (b : DevelopmentWith r D inputs)
    {x y : Key} {c : Entry b.world.frag}
    (hx : b.world.lookup x = some c) (hy : b.world.lookup y = some c) : x = y :=
  Proofs.keys b.files.extension (fun _ => rfl) hx hy

/-- Family keys are unique, well formed and disjoint from ordinary values
throughout certified imports, including private slots. -/
theorem DevelopmentWith.validFamilies {r} (b : DevelopmentWith r D inputs) : b.world.validFamilies :=
  Proofs.files_valid b.files rfl

theorem DevelopmentWith.family_key {r} (b : DevelopmentWith r D inputs) {k f}
    (found : b.world.familyAt k = some f) : validKey k ∧ b.world.lookup k = none :=
  World.family_key b.validFamilies found

theorem Build.installed (b : Build t reg w inputs) {s d p}
    (h : Job.install s d p ∈ b.files.jobs) : Installed b.world s d p := Proofs.installs b.files h

/-- Every installation originates at an active declaration in its own lexical block. -/
theorem Build.install_origin (b : Build t reg w inputs) {s d p}
    (h : Job.install s d p ∈ b.files.jobs) :
    InSources inputs s.path d.val ∧ active t d.val ∧ p.valid s ∧ p.matchesSpec d.val :=
  Proofs.install_origin b h

/-- A signature registered by an adapter must be discharged in the
same lexical block and survive linking at its exact lowered scheme. -/
theorem Build.pending (b : Build t reg w inputs) {s d p x ascii sig}
    (h : Job.install s d p ∈ b.files.jobs) (pending : p.pending = some (x, ascii, sig)) :
    ∃ c, b.world.lookup (s.key x) = some ⟨sig.scheme, c⟩ :=
  Proofs.adapter_pending b h pending

/-- A registered numeric scheme survives at both arities, with its
exact constraints and open body. No representative size is chosen. -/
theorem Build.pendingFamily (b : Build t reg w inputs) {s d p x ascii sig}
    (h : Job.install s d p ∈ b.files.jobs) (pending : p.pendingFamily = some (x, ascii, sig)) :
    ∃ a, b.world.familyAt (s.key x) = some a ∧ sig.profile = a.profile :=
  Proofs.family_pending b h pending

/-- Only the original file block has the root path. -/
theorem BlockIn.at_root {root path ds block} (h : BlockIn root ds path block) (eq : path = root) :
    block = ds := Proofs.at_root h eq

/-- The remaining siblings identify an exact occurrence, even when spans
or declarations repeat. Their layout resumes in the post-installation
scope, and its jobs are part of the same completed build. -/
theorem Build.install_site (b : Build t reg w inputs) {s d p} (job : Job.install s d p ∈ b.files.jobs) :
    ∃ f ∈ inputs, ∃ n, moduleName f = some n ∧ s.sourceFile = some f ∧
      BlockIn [n] f.decls s.path s.block ∧
      ∃ before rest out js, s.block = before ++ d :: rest ∧ s.remaining = d :: rest ∧
        Layout t (s.install p d.val) rest out js ∧ js ⊆ b.files.jobs :=
  Proofs.install_site b job

theorem Build.install_block (b : Build t reg w inputs) {s d p} (job : Job.install s d p ∈ b.files.jobs) :
    ∃ f ∈ inputs, ∃ n, moduleName f = some n ∧ s.sourceFile = some f ∧
      BlockIn [n] f.decls s.path s.block ∧ ∃ span, ⟨span, d.val⟩ ∈ s.block := by
  obtain ⟨f, hf, n, name, file, src, pre, _, _, _, eq, _⟩ := b.install_site job
  exact ⟨f, hf, n, name, file, src, d.span, eq.symm ▸ List.mem_append_right pre (List.mem_cons_self ..)⟩

theorem Build.install_sourceFile (b : Build t reg w inputs) {s d p} (job : Job.install s d p ∈ b.files.jobs) :
    s.sourceFile.toList ⊆ inputs := by
  obtain ⟨f, hf, _, _, file, _⟩ := b.install_site job
  simpa [file] using hf

/-- A forward alias points to a genuine local promise. Its eventual
realization has exactly the preceding scheme or numeric profile. -/
theorem Build.pendingAlias (b : Build t reg w inputs) {s d p y x}
    (job : Job.install s d p ∈ b.files.jobs) (mem : (y, x) ∈ p.pendingAliases) :
    (∃ sig c, s.pending.lookup x = some sig ∧ b.world.lookup (s.key x) = some ⟨sig.scheme, c⟩) ∨
    (∃ sig f, s.pendingFamilies.lookup x = some sig ∧
      b.world.familyAt (s.key x) = some f ∧ sig.profile = f.profile) :=
  Proofs.pending_alias b job mem

/-- An ordinary forward alias cannot stand in for a type-only alias. -/
theorem Build.pendingAlias_available (b : Build t reg w inputs) (checked : b.separated) {s d p y x sig}
    (job : Job.install s d p ∈ b.files.jobs) (mem : (y, x) ∈ p.pendingAliases) :
    (s.key x, sig) ∉ b.exports.unavailable := by
  intro missing
  have ⟨h, g⟩ := b.noImplementation checked missing (.id _)
  simpa [h, g] using b.pendingAlias job mem

/-- Both kinds of executable alias reserve the spelling and publish the
advertised identity in both tables, even in a multi-name publication. -/
theorem Publication.alias_names {s : Scope} {p : Publication} {d y k} (valid : p.valid s)
    (mem : (y, k) ∈ p.aliases ∨ ∃ x, (y, x) ∈ p.pendingAliases ∧ k = s.key x) :
    let out := s.install p d
    y ∈ out.aliases ∧ out.visible.values.lookup y = some k ∧ out.exports.values.lookup y = some k :=
  Proofs.alias_names valid mem

/-- An imported homonym or a shadowed spelling cannot stand in for a
local signature in the inactive plain-binding rule. -/
theorem Scope.specAlias_iff {s : Scope} {y} : s.specAlias y ↔
    y ∈ s.aliases ∧ ∃ x, s.visible.values.lookup y = some (s.key x) ∧
      s.exports.values.lookup y = some (s.key x) ∧
      ((s.pending.lookup x).isSome ∨ (s.pendingFamilies.lookup x).isSome ∨
        (s.visible.unavailableAt (s.key x)).isSome) :=
  Proofs.spec_alias_iff

/-- An unselected declaration with resolved reservations can only
advance its original scope. No installer or expression job can intervene. -/
theorem Action.inactive_effect {s d xs u js} (a : Action t s d u js)
    (off : active t d = false) (names : reservations s d = some xs) :
    u = s.skip d xs ∧ js = [] :=
  Proofs.inactive_effect off names a

/-- An inactive definition at this alias only advances the source cursor.
It cannot discharge a promise, shadow the key or supply an implementation. -/
theorem Action.inactive_specAlias {s u : Scope} {ts b n rhs jobs}
    (off : selected t ts = false) (body : bindingRhs b = some (n, rhs)) (name : s.specAlias n.val) :
    Action t s (.value (.plain ts b)) u jobs ↔ u = s.advance s ∧ jobs = [] :=
  Proofs.inactive_spec_alias off body name

/-- Public family metadata comes from a val at its original key and
namespace, with its advertised profile realized in the final world. -/
theorem Build.familySpec_origin (b : Build t reg w inputs) {k ns ty} (found : b.familySpec k = some (ns, ty)) :
    ∃ s n ascii p span sig f, InSources inputs s.path (.spec n ascii ty) ∧
      Job.install s ⟨span, .spec n ascii ty⟩ p ∈ b.files.jobs ∧
      s.visible = ns ∧ s.key n.val = k ∧ p.pendingFamily = some (n.val, ascii, sig) ∧
      b.world.familyAt k = some f ∧ sig.profile = f.profile :=
  Proofs.familySpec_origin b found

/-- The job for an extension-only source occurrence, for clients
that need to track obligations discharged by subsequent jobs. -/
theorem Build.adaptedJob (b : Build t reg w inputs) {k d} (h : InSources inputs k d)
    (on : active t d = true) (needs : requiresAdapter d = true) :
    ∃ s span p, s.path = k ∧ p.valid s ∧ Job.install s ⟨span, d⟩ p ∈ b.files.jobs :=
  Proofs.adapter_job b h on needs

/-- Active declarations from extension-only families reach a justified installation. -/
theorem Build.adapted (b : Build t reg w inputs) {k d} (h : InSources inputs k d)
    (on : active t d = true) (needs : requiresAdapter d = true) : Adapted b.world k d :=
  Proofs.source_adapter b h on needs

/-- A signature is either checked in scope and discharged at its exact scheme
or receives a derivation from the selected declaration policy. -/
theorem Build.specified (b : Build t reg w inputs) {k n ascii ty}
    (h : InSources inputs k (.spec n ascii ty)) :
    (∃ ns sig c, SpecifiesIn ns ty sig ∧ b.world.lookup (k ++ [n.val]) = some ⟨sig.scheme, c⟩) ∨
      Adapted b.world k (.spec n ascii ty) := Proofs.scoped_spec b h

theorem Build.defined (b : Build t reg w inputs) {k ts binding}
    (h : InSources inputs k (.value (.plain ts binding))) (ht : selected t ts = true) :
    (∃ n e ns spec, bindingRhs binding = some (n, e) ∧ Defines b.world (k ++ [n.val]) ns spec e) ∨
      Adapted b.world k (.value (.plain ts binding)) := Proofs.scoped_value b h ht

/-- Every dependency precedes its user. Module names are distinct. -/
theorem Development.ordered (b : Development t inputs) :
    inputs.Perm b.order ∧ Ordered [] b.order := ⟨b.perm, Proofs.ordered b.files⟩

/-- Distinct canonical keys cannot share a typed symbol. Source aliases
instead resolve to the same canonical key. -/
theorem Development.key_injective (b : Development t inputs) {x y : Key} {c : Entry b.world.frag}
    (hx : b.world.lookup x = some c) (hy : b.world.lookup y = some c) : x = y :=
  Proofs.keys b.files.extension (fun _ => rfl) hx hy

/-- Every definition obligation has its required type, correct lowering and
the same denotation after all files have been linked. -/
theorem Build.defines (b : Build t reg w inputs) {k : Key} {spec : Option Signature}
    {rhs : Surface.Expr} (h : Job.definition k ns spec rhs ∈ b.files.jobs) :
    Defines b.world k ns spec rhs := Proofs.definitions b.files h

/-- A canonical grouping retained for an ordinary unsigned job comes
from the original typed body, under its own rigid parameters and with
no locals. The incoming invariant holds at startup and survives linking. -/
theorem Build.inferred_origin (b : Build t reg w inputs) (ok : w.inferredBound) {k : Key}
    {rhs : Surface.Expr} (job : Job.definition k ns none rhs ∈ b.files.jobs) {x : Shape.Binding}
    (stored : b.world.inferred.lookup k = some x) : Shape.InferredOrigin b.world k ns rhs x :=
  Proofs.inferred_files b.files ok job stored

theorem Development.defines (b : Development t inputs) {k : Key} {spec : Option Signature}
    {rhs : Surface.Expr} (h : Job.definition k ns spec rhs ∈ b.files.jobs) :
    Defines b.world k ns spec rhs := Proofs.definitions b.files h

/-- The exact list of claims, including labels, kinds, bodies, order and scope. -/
theorem Build.obligations_eq (b : Build t reg w inputs) :
    b.obligations.map Obligation.job = b.files.jobs.filter Job.isClaim :=
  Proofs.obligations b.files

theorem Development.obligations_eq (b : Development t inputs) :
    b.obligations.map Obligation.job = b.files.jobs.filter Job.isClaim :=
  Proofs.obligations b.files

/-- No specification can disappear, including one in a nested module. -/
theorem Development.specified (b : Development t inputs) {k n ascii ty}
    (h : InSources inputs k (.spec n ascii ty)) :
    ∃ sig ns e, Specifies ty sig ∧ Defines b.world (k ++ [n.val]) ns (some sig) e :=
  Proofs.source_spec b h

/-- An active binding denotes its own elaborated right-hand side. -/
theorem Development.defined (b : Development t inputs) {k ts binding}
    (h : InSources inputs k (.value (.plain ts binding))) (ht : selected t ts = true) :
    ∃ n e ns spec, bindingRhs binding = some (n, e) ∧ Defines b.world (k ++ [n.val]) ns spec e :=
  Proofs.source_value b h ht

/-- Claim coverage and provenance before choosing the representation of the typed matrix. -/
theorem Layout.claimed {s ds u jobs k kind ts n e} (block : Layout t s ds u jobs)
    (h : Occurs (.claim kind ts n e) s.path ds k) (ht : selected t (claimTargets kind ts) = true) :
    ∃ ns, Job.claim (k ++ [n.val]) ns kind e ∈ jobs :=
  Proofs.layout_claim block h ht

theorem Layout.claim_origin {s ds u jobs k ns kind e} (block : Layout t s ds u jobs)
    (h : Job.claim k ns kind e ∈ jobs) :
    ∃ path ts n, Occurs (.claim kind ts n e) s.path ds path ∧
      k = path ++ [n.val] ∧ selected t (claimTargets kind ts) = true :=
  Proofs.layout_origin block h

/-- A selected source claim reaches the final fragment with its body intact. -/
theorem Build.claimed (b : Build t reg w inputs) {k kind ts n e}
    (h : InSources inputs k (.claim kind ts n e)) (ht : selected t (claimTargets kind ts) = true) :
    ∃ c ∈ b.obligations, c.key = k ++ [n.val] ∧ c.kind = kind ∧ c.source = e :=
  Proofs.source_claim b h ht

theorem Development.claimed (b : Development t inputs) {k kind ts n e}
    (h : InSources inputs k (.claim kind ts n e)) (ht : selected t (claimTargets kind ts) = true) :
    ∃ c ∈ b.obligations, c.key = k ++ [n.val] ∧ c.kind = kind ∧ c.source = e :=
  Proofs.source_claim b h ht

/-- Conversely, every linked claim comes from an active source declaration. -/
theorem Build.obligation_origin (b : Build t reg w inputs) {c : Obligation b.world}
    (h : c ∈ b.obligations) :
    ∃ path ts n, InSources inputs path (.claim c.kind ts n c.source) ∧
      c.key = path ++ [n.val] ∧ selected t (claimTargets c.kind ts) = true :=
  Proofs.obligation_origin b h

theorem Build.claims_eq (b : Build t reg w inputs) :
    b.claims = b.obligations.filterMap Obligation.concrete? := Proofs.concrete_claims b.files

theorem Build.obligation_mem (b : Build t reg w inputs) {c : Claim b.world} (h : c ∈ b.claims) :
    c.obligation ∈ b.obligations := Proofs.obligation_mem b.files h

theorem Build.claim_origin (b : Build t reg w inputs) {c : Claim b.world}
    (h : c ∈ b.claims) :
    ∃ path ts n, InSources inputs path (.claim c.kind ts n c.source) ∧
      c.key = path ++ [n.val] ∧ selected t (claimTargets c.kind ts) = true :=
  Build.obligation_origin b (Build.obligation_mem b h)

theorem Development.claim_origin (b : Development t inputs) {c : Claim b.world}
    (h : c ∈ b.claims) :
    ∃ path ts n, InSources inputs path (.claim c.kind ts n c.source) ∧
      c.key = path ++ [n.val] ∧ selected t (claimTargets c.kind ts) = true :=
  Build.obligation_origin b (Build.obligation_mem b h)

theorem linkSources_ok {ss : Sources} {b : Development t inputs}
    (p : parseSources ss = .ok inputs) (h : linkFiles t inputs = .ok b) :
    linkSources t ss = .ok ⟨inputs, p, b⟩ := Proofs.linkSources_ok p h

/-- A certificate over exactly the translated premises and conclusion. -/
abbrev Certificate (premises : List (Claim v)) (q : Claim v) :=
  HOL.Proves (ToHOL.ctx v.frag (Fin.elim0 : Ctx 0 0))
    ((premises.map Claim.term).map fun p => ToHOL.term p.erase) (ToHOL.term q.term.erase)

variable {premises : List (Claim v)} {q : Claim v}

/-- Institutional consequence in all interpretations of the linked fragment. -/
theorem Certificate.entails (proof : Certificate premises q) :
    Silmaril.Inst.Institution.Entails institution (S := v.frag)
      {p | p ∈ (premises.map Claim.term).map Term.close} q.term.close :=
  ToHOL.entails_of_proves proof

/-- In the model constructed from definitions, a certificate and true
premises suffice. A source label alone supplies neither. -/
theorem Certificate.sound (proof : Certificate premises q)
    (h : ∀ c ∈ premises, @Claim.value _ D c = true) : @Claim.value _ D q = true := by
  let _ := D
  apply ToHOL.sound proof v.model Fin.elim0 (fun i => i.elim0)
  exact List.forall_mem_map.mpr h

/-- Internal HOL transfer in the designated runtime, including adapter symbols. -/
theorem Certificate.run_sound (proof : Certificate premises q)
    (h : ∀ c ∈ premises, c.run = true) : q.run = true := by
  let _ := v.types
  apply ToHOL.sound proof v.runtime Fin.elim0 (fun i => i.elim0)
  exact List.forall_mem_map.mpr h

end Silmaril.Logic.Lem.Elaboration
