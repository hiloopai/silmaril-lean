module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Classes
public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

import Silmaril.Proofs.Logic.Lem.Classes.Reconstruction.Whole.Assignment

/-! # Nonempty typed sites and model expansion at a Lem class definition -/

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole
open Core Elaboration Lem.Reconstruction.Expression
open CrossTarget.Scheduled (Stored)
open Development (installs follow)

variable {w v : World} {f : Extension w v} {k : Key} {a : Scheme} {u : Elaboration.Body w.frag a}

theorem Adds.noBatch (h : Adds w k a u f) : installs f = false :=
  Proofs.noBatch h

theorem Adds.stored (h : Adds w k a u f) :
    w.lookup k = none ∧ (∃ c, v.lookup k = some ⟨a, c⟩) ∧ Stored v k (u.map f.hom) :=
  Proofs.stored h

variable {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel} {inc : Component (Adapter.rules t) r D}
    {s : Scope} {d : Surface.Decl} {p : Publication} {P : Profile r D} {x : Header inc f s d p}
    (b : Body P x) (I : Development.InstallPolicy) (C : Development.Contract w.frag)

theorem Body.covered (b : Body P x) : Lem.Reconstruction.Whole.Covered (contractWith inc P) f s d p :=
  (Lem.Reconstruction.Whole.covered_iff f).mpr ⟨b.installation⟩

theorem covered_iff :
    Lem.Reconstruction.Whole.Covered (contractWith inc P) f s d p ↔ Nonempty (Certificate inc f s d p P) :=
  ⟨fun ⟨_, ⟨x, b, _⟩, _⟩ => ⟨⟨x, b⟩⟩, fun ⟨_, b⟩ => b.covered⟩

theorem matched_iff :
    (∃ i : Lem.Reconstruction.Whole.Installation (contractWith inc P) f s d p, lawWith inc P i) ↔
      Nonempty (Certificate inc f s d p P) :=
  ⟨fun ⟨_, x, b, _⟩ => ⟨⟨x, b⟩⟩, fun ⟨_, b⟩ => ⟨b.installation, b.matches⟩⟩

theorem Header.count (x : Header inc f s d p) : (Lem.Reconstruction.Whole.operands d.val).length = 1 :=
  congrArg List.length x.written.sites

theorem Body.lowers : Lowers w s.visible x.sig.params b.focus.body.locals b.focus.body.ctx x.binding.body.val
    b.focus.body.type (b.focus.body.tree.emit (x.expr P).code).erase :=
  b.focus.lowers (x.expr P).licensed b.result.meets

/-- The written expression has the indicated meaning at every assignment
of its lexical variables, including dictionaries and pattern variables. -/
theorem Body.eval {T : TypeModel} {M : @Model T w.frag} {δ : TyEnv x.sig.params.length}
    {m : Handler (x.expr P).forms (Site.Value δ)} (hd : M.reduct w.data = Data.model)
    (hl : M.reduct w.lists = Lists.model) (hm : Realizes M δ (x.expr P).code (x.expr P).ready m) :
    (b.focus.body.tree.emit (x.expr P).code).eval M δ = b.focus.body.tree.denote M δ m :=
  b.focus.eval hd hl hm b.result.meets

/-- All preexisting primitive assignments survive. No primitive table is
supplied by this job. Even open import contracts expand uniquely. -/
theorem expands (h : Lem.Reconstruction.Whole.Covered (contractWith inc P) f s d p)
    (M : Interpretation w.frag) (hm : M ∈ C.admitted) :
    ∃! N ∈ (follow I f C).admitted, N.reduct f.hom = M :=
  Proofs.expands I C h M hm

/-- Evaluate the original symbol, applying its ordered dictionary
arguments. The model need only realize the chosen source operations. -/
theorem Body.admitted {N : Interpretation v.frag} (h : N ∈ (follow I f C).admitted)
    {c : v.frag.Const x.q.lower} (hc : v.lookup x.key = some ⟨x.q.lower, c⟩)
    (δ : TyEnv x.sig.params.length) :
    letI := N.types
    let M := N.terms.reduct f.hom
    ∀ m : Handler (x.expr P).forms (Site.Value δ), M.reduct w.data = Data.model →
      M.reduct w.lists = Lists.model → Realizes M δ (x.expr P).code (x.expr P).ready m →
      ∀ xs : Env δ (x.q.domains Ty.param),
        Curried.uncurry δ _ x.sig.result (N.terms _ c δ) xs =
          b.result.tree.denote M δ m (Linked.namedValues x.q xs) :=
  Proofs.admitted b I C h hc δ

/-- The designated runtime supplies the imports, data, and list laws. -/
theorem Body.denotes {c : v.frag.Const x.q.lower} (hc : v.lookup x.key = some ⟨x.q.lower, c⟩)
    (δ : TyEnv x.sig.params.length) :
    letI := w.types
    ∀ m : Handler (x.expr P).forms (Site.Value δ), Realizes w.runtime δ (x.expr P).code (x.expr P).ready m →
      ∀ xs : Env δ (x.q.domains Ty.param),
        Curried.uncurry δ _ x.sig.result (v.runtimeAt f.types_eq _ c δ) xs =
          b.result.tree.denote w.runtime δ m (Linked.namedValues x.q xs) :=
  Proofs.denotes b hc δ

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole
