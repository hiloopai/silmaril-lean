module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Specification
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Thms

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Proofs
open Core Elaboration CrossTarget.Scheduled
open Lem.Reconstruction.Whole (Contract Installation Covered Plan)
open Development (installs InstallPolicy)
open Standard.Denotation.Whole (Meaning inputLaw wrappers description)

variable {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel} {inc : Component (Adapter.rules t) r D}
  {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}
  {Q : Classes.Reconstruction.Whole.Profile r D} {k : Plan d}

public theorem declaration_kind (h : contract inc f s d pub k) :
    (d.val matches .classDef .. | .instanceDef ..) = true := by
  obtain ⟨_, a | b, _⟩ := h
  · have spec := a.source; generalize d.val = n, a.original = a' at spec ⊢; cases spec; rfl
  · have spec := b.source; generalize d.val = n, b.original = b' at spec ⊢; cases spec; rfl

public theorem not_qualified (h : contract inc f s d pub k) :
    ¬ Classes.Reconstruction.Whole.contractWith inc Q f s d pub k := by
  rintro ⟨a, _⟩
  have tag := declaration_kind h
  have kind := a.written
  generalize d.val = n at tag kind
  cases kind <;> cases tag

public theorem input_iff (P : InstallPolicy) (i : Installation (contract inc) f s d pub) :
    inputLaw P (interpretation inc) i ↔ law inc i := by
  rw [Standard.Denotation.Whole.input_iff]
  constructor
  · intro all
    let C := Development.fixed w
    have ok : Covered (contract inc) f s d pub := (Lem.Reconstruction.Whole.covered_iff f).mpr ⟨i⟩
    obtain ⟨N, _⟩ := (bijective P C ok).2 ⟨Development.runtime w, rfl, fun _ h => h.elim⟩
    obtain ⟨hr, g, hx, _⟩ := all C N.val N.property
    exact ⟨hr, g, hx⟩
  · exact fun h C _ ok => interprets P C h ok

public theorem not_values {g : Datatype.Adapter.Prepared} (h : contract inc f s d pub k) :
    ¬ Contract.union (wrappers.union (description g)) (Classes.Reconstruction.Whole.contract inc) f s d pub k := by
  have tag := declaration_kind h
  rintro ((wrap | desc) | val)
  · obtain ⟨b⟩ := wrap
    have spec := b.spec
    generalize d.val = n at spec tag
    cases spec; cases tag
  · have spec := desc.1
    generalize d.val = n at spec tag
    cases spec; cases tag
  · exact not_qualified h val

public theorem not_signed (h : contract inc f s d pub k) :
    ¬ Contract.union (Classes.Reconstruction.Whole.Specification.contract inc)
      (Classes.Reconstruction.Whole.contractWith inc Q) f s d pub k := by
  rintro (spec | val)
  · obtain ⟨a⟩ := spec
    have tag := declaration_kind h
    rw [a.written] at tag
    cases tag
  · exact not_qualified h val

public theorem combined (P : InstallPolicy) {R : Meaning (Classes.Reconstruction.Whole.contractWith inc Q)}
    (i : Installation (Contract.union (contract inc) (Classes.Reconstruction.Whole.contractWith inc Q)) f s d pub)
    (qualified : ∀ x : Installation (Classes.Reconstruction.Whole.contractWith inc Q) f s d pub,
      inputLaw P R x ↔ Classes.Reconstruction.Whole.lawWith inc Q x) :
    inputLaw P (Meaning.union (interpretation inc) R) i ↔
      Contract.Law.union (law inc) (Classes.Reconstruction.Whole.lawWith inc Q) i := by
  rw [Standard.Denotation.Whole.union_iff]
  constructor
  · rintro ⟨l, r⟩
    rcases i.authorized with a | b
    · exact .inl ⟨⟨_, a, _⟩, rfl, (input_iff P _).mp (l a)⟩
    · exact .inr ⟨⟨_, b, _⟩, rfl, (qualified _).mp (r b)⟩
  · rintro (⟨a, rfl, h⟩ | ⟨b, rfl, h⟩)
    · exact ⟨fun _ => (input_iff P a).mpr h, fun e => (not_qualified a.authorized e).elim⟩
    · exact ⟨fun e => (not_qualified e b.authorized).elim, fun _ => (qualified b).mpr h⟩

private theorem code_pure {js z} (b : Code w js v) (tail : Extension v z)
    (h : ∀ a ∈ codeSites tail b, installs a.install.extension = false) : installs b.extension = false := by
  induction b with
  | done => rfl
  | claim _ _ ih => exact ih tail h
  | defn _ _ _ _ rest ih => simpa [Code.extension, installs] using ih tail h
  | install i ok rest ih =>
    have one : installs i.extension = false := h _ (List.mem_cons_self ..)
    have more := ih tail (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp [Code.extension, installs, one, more]

private theorem files_pure {reg fs out target} (b : Files target reg w fs out v)
    (h : ∀ a ∈ sites b, installs a.install.extension = false) : installs b.extension = false := by
  induction b with
  | nil => rfl
  | cons file tail ih =>
    have front := code_pure file.code tail.extension (fun a ha => h a (List.mem_append_left _ ha))
    have back := ih (fun a ha => h a (List.mem_append_right _ ha))
    simp [Files.extension, installs, front, back]

public theorem no_batches {reg fs out target} (b : Files target reg w fs out v)
    (h : ∀ a ∈ sites b, Covered (Contract.union (contract inc) (Classes.Reconstruction.Whole.contractWith inc Q))
      a.install.extension a.scope a.decl a.pub) : installs b.extension = false := by
  apply files_pure b
  intro a ha
  obtain ⟨_, ⟨_, g, _⟩ | ⟨_, b, _⟩, _⟩ := h a ha
  · exact g.no_primitives
  · exact b.added.noBatch

public theorem signed_no_batches {reg fs out target} (b : Files target reg w fs out v)
    (h : ∀ a ∈ sites b, Covered (Contract.union (contract inc)
      (Contract.union (Classes.Reconstruction.Whole.Specification.contract inc)
        (Classes.Reconstruction.Whole.contractWith inc Q))) a.install.extension a.scope a.decl a.pub) :
    Development.installs b.extension = false := by
  apply files_pure b
  intro a ha
  obtain ⟨_, ⟨_, g, _⟩ | sig | ⟨_, body, _⟩, _⟩ := h a ha
  · exact g.no_primitives
  · obtain ⟨x⟩ := sig
    exact x.posted.preserves.1
  · exact body.added.noBatch

open Development.Target
universe u₁ u₂
variable {B : Silmaril.Inst.Institution.{u₁, u₂, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}

public theorem runtime_target {target reg fs} {b : Build target reg w fs} {φ : Lem.Reconstruction.Whole.Profile}
    {A : Lem.Reconstruction.Whole.Alignment φ} {R : Meaning φ.install}
    (E : EquationCompiler c) (expands : c.ModelExpansive)
    (ok : Standard.Denotation.Whole.Justified A R b Development.pinned)
    (bij : Function.Bijective (Development.inclusion Development.pinned b.files.extension (Development.fixed w)).reduct) :
    ∃ X : B.Mod (c.sig b.world.frag),
      let N : Interpretation b.world.frag := c.mod _ X
      E.Solves b.files.extension X ∧ N = Development.runtime b.world ∧
      ∀ a ∈ sites b.files,
        ∃ x : Installation φ.install a.install.extension a.scope a.decl a.pub,
          A.install x ∧ R x (N.reduct a.suffix.hom) ∧
          ∀ on (g : Evidence inc on a.install.extension a.scope a.decl a.pub),
            g.Agrees (N.reduct a.suffix.hom) := by
  let C := Development.fixed w
  let M : (Development.Signature.mk w C).Model := ⟨Development.runtime w, rfl, fun _ h => h.elim⟩
  obtain ⟨I, ⟨hi, _, X, hs, inputs, all⟩, _⟩ := ok.joint E expands C bij M
  have mem := (E.admitted_iff Development.pinned b.files.extension C X).mpr ⟨hs, inputs.symm ▸ hi⟩
  have eq : c.mod _ X = Development.runtime b.world :=
    Set.mem_singleton_iff.mp ((Set.ext_iff.mp
      (Development.pinned_models b.files.extension C (Development.no_laws _)) _).mp mem)
  refine ⟨X, hs, eq, fun a ha => ?_⟩
  obtain ⟨x, matchLaw, means⟩ := all a ha
  refine ⟨x, matchLaw, means, fun on g => ?_⟩
  rw [eq, Development.runtime_reduct]
  exact g.designated

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Proofs
