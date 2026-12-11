module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Syntax
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Typing
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Matching

/-! # Exact source and positional coverage of an entire Lem development -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration
variable {P : Profile} {t : Surface.Target} {s u : Scope} {ds : List Surface.Decl} {js : List Job}
  {w v : World} {reg out : Registry} {f : Surface.File} {fs : List Surface.File}

/-- Initial file and child scopes have the original block at the cursor.
This condition forces even the outer span of an installed declaration. -/
theorem block_iff (cursor : s.remaining = ds) :
    Layout t s ds u js ↔ Nonempty (Block t s ds u js) :=
  ⟨fun h => Proofs.block h cursor, fun ⟨b⟩ => Proofs.layout b⟩

theorem Block.erase_eq (b : Block t s ds u js) : b.erase = ds := Proofs.erase b

theorem Block.jobs_eq (b : Block t s ds u js) : b.schedule.map Prod.snd = js := Proofs.jobs b

/-- Exact lists preserve order and multiplicity, including equal source terms. -/
theorem Block.operands_eq (b : Block t s ds u js) :
    b.schedule.flatMap (fun r => operands r.1.val) = selectedOperands t ds :=
  Proofs.sites b

theorem Block.routed (b : Block t s ds u js) {d j} (h : (d, j) ∈ b.schedule) :
    ∃ sc, Route t sc d [j] :=
  Proofs.routed b h

theorem Plan.typed_iff {s d} (q : Plan d) : q.Typed w s ↔ Nonempty (q.Trees w s) :=
  Proofs.plan q

theorem covered_iff {C : Contract} {s d p} (f : Extension w v) :
    Covered C f s d p ↔ Nonempty (Installation C f s d p) :=
  Proofs.covered f

theorem Row.typed_iff {j} (x : Row j) : x.Typed P ↔ Nonempty (x.Tree P) :=
  Proofs.typed_row x

theorem allTyped_iff (a : Script w js v) : AllTyped P a ↔ Nonempty (Trees P a) :=
  Proofs.all_typed a

theorem fileTyped_iff (a : File w v) : FileTyped P t reg f a ↔ Nonempty (FileTree P t reg f a) :=
  Proofs.file a

theorem chainTyped_iff (a : Chain reg w fs out v) : ChainTyped P t a ↔ Nonempty (ChainTree P t a) :=
  Proofs.chain a

theorem batchTyped_iff (b : Batch reg w) : BatchTyped P t fs b ↔ Nonempty (BatchTree P t fs b) :=
  Proofs.batch b

/-- A declaration with no operands still needs authorization. This
necessary condition also applies when the emitted equation list is empty. -/
theorem BatchTyped.installation {b : Batch reg w} {sc d p} (h : BatchTyped P t fs b)
    (job : Job.install sc d p ∈ b.chain.jobs) :
    ∃ (u z : World) (e : Extension u z), Covered P.install e sc d p :=
  Proofs.require_install b.chain h.2 job

theorem FileTree.erase_eq {a : File w v} (x : FileTree P t reg f a) : x.erase = f :=
  Proofs.erase_file x

theorem ChainTree.erase_eq (a : Chain reg w fs out v) (x : ChainTree P t a) : ChainTree.erase a x = fs :=
  Proofs.erase_chain a x

theorem ChainTree.jobs_eq (a : Chain reg w fs out v) (x : ChainTree P t a) :
    (ChainTree.schedule a x).map Prod.snd = a.jobs :=
  Proofs.jobs_chain a x

theorem ChainTree.operands_eq (a : Chain reg w fs out v) (x : ChainTree P t a) :
    (ChainTree.schedule a x).flatMap (fun r => operands r.1.val) =
      fs.flatMap (fun f => selectedOperands t f.decls) :=
  Proofs.sites_chain a x

theorem chainTyped_append {mid u xs ys} (a : Chain reg w xs mid u) (b : Chain mid u ys out v) :
    ChainTyped P t (a.append b) ↔ ChainTyped P t a ∧ ChainTyped P t b :=
  Proofs.append a b

theorem BatchTree.input_permutation {b : Batch reg w} (x : BatchTree P t fs b) :
    fs.Perm (ChainTree.erase b.chain x.files) := by
  rw [ChainTree.erase_eq]; exact x.perm

/-- Recover the declaration at this index even if another job has
the same name, source, type or lowered body. -/
theorem Block.position (b : Block t s ds u js) (i : Fin js.length) :
    ∃ d sc, b.schedule[i.val]? = some (d, js.get i) ∧ Route t sc d [js.get i] :=
  Proofs.position b i

variable {A : Alignment P}

theorem ChainTree.matches_get (a : Chain reg w fs out v) (x : ChainTree P t a) :
    ChainTree.Matches A a x ↔ ∀ i, (ChainTree.get a x i).syntaxTree.Matches A :=
  Proofs.match_get a x

/-- The routed declaration, checked elaboration and matching tree belong
to the same job index. In a schema this includes the original closure. -/
theorem FileTree.position {a : File w v} (x : FileTree P t reg f a) (h : x.Matches A) (i : Fin a.jobs.length) :
    ∃ d sc, x.block.schedule[i.val]? = some (d, a.jobs.get i) ∧ Route t sc d [a.jobs.get i] ∧
      (row a.script i).Checked ∧ (row a.script i).Matches A (x.trees i) := by
  obtain ⟨d, sc, idx, rt⟩ := x.block.position i
  exact ⟨d, sc, idx, rt, Proofs.row_checked a.script x.checked.typed i, h i⟩

theorem file_ready_iff (a : File w v) :
    a.Typed t reg f ∧ Ready A a.script ↔ ∃ x : FileTree P t reg f a, x.Matches A :=
  Proofs.file_ready a

/-- Local certificates may be obtained independently, but all matching
and semantic obligations must hold on the *same* trees. -/
theorem batch_ready_iff (b : Batch reg w) :
    b.Typed t fs ∧ ChainReady A b.chain ↔ ∃ x : BatchTree P t fs b, x.Matches A :=
  Proofs.batch_ready b

theorem build_ready_iff (a : Build t reg w fs) :
    ChainReady A (eraseBuild a).chain ↔ ∃ x : BatchTree P t fs (eraseBuild a), x.Matches A :=
  ⟨fun h => (batch_ready_iff _).mp ⟨build_typed a, h⟩, fun h => ((batch_ready_iff _).mpr h).2⟩

theorem BatchTree.matches_append {xs ys} {a : Batch reg w} {b : Batch a.exports a.world}
    (x : BatchTree P t xs a) (y : BatchTree P t ys b) :
    (x.append y).Matches A ↔ x.Matches A ∧ y.Matches A :=
  Proofs.match_append a.chain b.chain x.files y.files

open Core Expression
variable {b : Saved w} {u : b.Tree P} {c : b.site.Code w.frag}

theorem Saved.ofResult (same : c.erase = b.linked)
    (r : Read.Result w b.ns (A.code w b.ns b.params) (A.ok w b.ns b.params)
      b.site.locals b.site.ctx b.site.node c) : b.Matches A r.tree :=
  ⟨(congrArg Term.erase r.emits).trans same, r.meets⟩

theorem Saved.Matches.emits (m : b.Matches A u) (same : c.erase = b.linked) :
    u.emit (A.code w b.ns b.params) = c :=
  Term.erase_injective (m.1.trans same.symm)

/-- The issued term can be interpreted in *any* later model, including
one reinterpreting globals. The laws concern its lexical reduct. -/
theorem Saved.Matches.linked_eval {D : TypeModel} (m : b.Matches A u) (same : c.erase = b.linked)
    (i : Extension w v) :
    letI := D
    ∀ (M : Model v.frag) (δ : TyEnv b.params.length)
    (μ : Handler (P.forms w b.ns b.params) (Site.Value δ))
    (_ : (M.reduct i.hom).reduct w.data = Data.model)
    (_ : (M.reduct i.hom).reduct w.lists = Lists.model)
    (_ : Realizes (M.reduct i.hom) δ (A.code w b.ns b.params) (A.ok w b.ns b.params) μ)
    (ρ : Env δ b.site.ctx),
    (c.map i.hom).eval M δ ρ = u.denote (M.reduct i.hom) δ μ ρ := by
  let _ := D; intro M δ μ data lists law ρ
  rw [← m.emits same]
  exact u.linked_eval i M δ μ data lists law m.2 ρ

end Silmaril.Logic.Lem.Reconstruction.Whole
