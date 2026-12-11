module

public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Transfer
import Silmaril.Proofs.Logic.Lem.Directives.Readback.Provenance.Origins

/-! # From a selected replacement to an observed, declared instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback.Provenance
open Core Elaboration Standard.VerifiedTargets.Emitted
variable {F G H : Fragment} {t : Surface.Target} {ss} {d : Standard.Linked t ss}
  {T : ClaimTable d.development.world F} {p : Profile t G}
  {rows fields : List Fields} (b : Batch T p rows fields)

include b in
theorem Batch.route {text A k} (h : p.names.term t text A = some k) :
    ∃ x, (text, x) ∈ p.terms ∧ p.identity x = (k, A) ∧ p.termFields text x ∈ rows :=
  Proofs.route b h

include b in
/-- One typed key identifies the token, scheme and entire substitution. -/
theorem Batch.unique_query {x y : String × Ref G 0} (hx : x ∈ p.terms) (hy : y ∈ p.terms)
    (eq : p.identity x.2 = p.identity y.2) : x = y :=
  List.inj_on_of_nodup_map b.valid.2.2.2.2.2.2.1 hx hy eq

/-- An original type site at the *queried* instance. The checked tag
alone need not identify the type operator or its arity. -/
structure Carrier.Use (a : Carrier) (p : Profile t G) {reg w fs} (b : Build t reg w fs) (A : Ty 0) where
  site : TypeUse p.names b A a.type (typeFields a.type)
  owner : site.site.scope.path = p.owner
  query : a ∈ p.types
  token : site.text = a.text
  count : site.head.arity = a.arity

include b in
theorem Batch.carrier {a A} (u : Carrier.Use a p d.development A) :
    u.site.tag = a.tag ∧ p.carrierFields a ∈ rows ∧ a.type ∈ (uses T b.consumers).map Prod.snd := by
  obtain ⟨v, hv, txt, eq, row⟩ := Proofs.carrier b u.site.name
  cases List.inj_on_of_nodup_map b.valid.2.2.2.1 hv u.query (txt.trans u.token)
  exact ⟨eq.symm, row, b.seen.2 _ u.query⟩

/-- Recover every quoted reference, including those under formals.
Keep the original scope distinct from the native theory in the header. -/
theorem Batch.replacement {A B} {v : Term F Fin.elim0 B} (u : TermUse p.names T.names d.development A v)
    (here : u.site.scope.path = p.owner) :
    (p.owner, u.site.decl) ∈ sites d.source.inputs (· == t) ∧ ∀ r ∈ ToHOL.refs v, b.origin r :=
  ⟨here ▸ u.site.original, Proofs.replacement b u⟩

variable {b} {r s : Ref F 0}

theorem Batch.repeated (hr : b.origin r) (hs : b.origin s) (e : T.names.key r = T.names.key s) : r = s := by
  obtain ⟨_, _, _, _, _, a, _⟩ := hr; obtain ⟨_, _, _, _, _, v, _⟩ := hs
  obtain ⟨k, ty⟩ := Prod.mk.inj e; rw [k, ty, v] at a
  exact (Option.some.inj a).symm

theorem Batch.imported (hr : b.origin r) : r ∈ T.names.instances := by
  obtain ⟨_, _, _, _, _, _, c, _, hit⟩ := hr
  exact (Subject.claim c.subject).uses c.read.checked.decoded hit

/-- Exact coverage also excludes invented entries that never occur. -/
theorem Batch.origin_iff : b.origin r ↔ r ∈ T.names.instances :=
  ⟨Batch.imported, Proofs.origin b⟩

theorem Batch.placed {J : ImportsTable H} (place : T.names.Placement J) (h : b.origin r) :
    r.map place.map ∈ J.instances ∧ J.key (r.map place.map) = T.names.key r :=
  ⟨place.mem r (Batch.imported h), place.key_eq (Batch.imported h)⟩

open HOL4.FromLem in
theorem Batch.declared {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
    {α : Type} {A : α → Ty 0} {T : ClaimTable d.development.world (Ground.fragment A)}
    {b : Batch T p rows fields} {r : Ref (Ground.fragment A) 0}
    {g : Globals B (Ground.fragment A) S 0} {base} (named : Ground.Named g T.names base)
    (h : b.origin r) (external : r ∉ base) :
    ∃ x : T.names.Declared B S r, ∀ Δ, g Δ r = x.term Δ :=
  named r (Batch.imported h) external

variable (b) {x : Ref F 0} (c : Import (q := p.names) d T x) (K : @Model d.development.world.types F)

/-- Agreement is required only on actual occurrences. Import.row and
Expanded.ordered can now use this site in any consumer. -/
theorem Batch.agrees (here : c.printer.site.scope.path = p.owner)
    (same : ∀ a ∈ b.consumers, ∀ z ∈ a.refs T, AgreesAt K T.model z) :
    c.printer.Agrees d.development.world.runtime K := by
  apply c.of_agrees K
  intro z hz; obtain ⟨_, _, _, _, _, _, a, ha, hit⟩ := (b.replacement c.printer here).2 z hz
  exact same a ha z hit

/-- Transport a whole checked proposition. The hypotheses refer to
the instances justified by the signature and the batch, under one
interpretation of the carriers. -/
theorem Batch.value (a : Consumer T) (same : ∀ r, b.origin r → AgreesAt K T.model r) :
    letI := d.development.world.types
    a.read.checked.term.value K Fin.elim0 = a.subject.claim.run := by
  have h := eval_expansions (l := Term.global) (r := Term.global) a.read.checked.term
    (fun x hx => same x (b.origin_iff.mpr ((Subject.claim a.subject).uses a.read.checked.decoded hx))) (fun i => i.elim0)
  exact (Linker.eval_beta K _ _ _).symm.trans (h.trans ((Linker.eval_beta _ _ _ _).trans (T.value _ a.read)))

end Silmaril.Logic.Lem.Directives.Readback.Provenance
