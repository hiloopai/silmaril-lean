module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Classes
public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Proofs
open Core Elaboration Lem.Reconstruction.Expression
open CrossTarget.Scheduled (Stored)
open Development (installs follow inclusion)

variable {w v : World} {f : Extension w v} {k : Key} {a : Scheme} {u : Elaboration.Body w.frag a}

private theorem metadata (h : Notes f) : installs f = false := by
  induction h with
  | one => rfl
  | comp _ _ ih jh => simp [installs, ih, jh]

theorem noBatch (h : Adds w k a u f) : installs f = false := by
  cases h with
  | mk fresh g h => simp [installs, metadata h]

theorem stored (h : Adds w k a u f) :
    w.lookup k = none ∧ (∃ c, v.lookup k = some ⟨a, c⟩) ∧ Stored v k (u.map f.hom) := by
  cases h with
  | mk fresh g _ =>
    have name : (w.extend k a u).lookup k = some ⟨a, .inr .fresh⟩ := by simp [World.extend]
    have saved : Stored (w.extend k a u) k (u.map Hom.left) := w.saves k a u
    refine ⟨fresh, ⟨_, g.lookup name⟩, ?_⟩
    exact (Term.map_comp Hom.left g.hom u) ▸ saved.map g

variable {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel} {inc : Component (Adapter.rules t) r D}
    {s : Scope} {d : Surface.Decl} {p : Publication} {P : Profile r D} {x : Header inc f s d p}
    (b : Body P x) (I : Development.InstallPolicy) (C : Development.Contract w.frag)

theorem expands (h : Lem.Reconstruction.Whole.Covered (contractWith inc P) f s d p)
    (M : Interpretation w.frag) (hm : M ∈ C.admitted) :
    ∃! N ∈ (follow I f C).admitted, N.reduct f.hom = M := by
  obtain ⟨_, ⟨_, b, _⟩, _⟩ := h
  have bij := Development.no_install_bijective I f C (noBatch b.added)
  obtain ⟨N, hn⟩ := bij.2 ⟨M, hm⟩
  rw [← Development.inclusion_hom I f C]
  exact ⟨N.val, ⟨N.property, congrArg Subtype.val hn⟩, fun Z z =>
    congrArg Subtype.val (bij.1 (a₁ := ⟨Z, z.1⟩) (Subtype.ext z.2 |>.trans hn.symm))⟩

theorem admitted {N : Interpretation v.frag} (h : N ∈ (follow I f C).admitted)
    {c : v.frag.Const x.q.lower} (hc : v.lookup x.key = some ⟨x.q.lower, c⟩)
    (δ : TyEnv x.sig.params.length) :
    letI := N.types
    let M := N.terms.reduct f.hom
    ∀ m : Handler (x.expr P).forms (Site.Value δ), M.reduct w.data = Data.model →
      M.reduct w.lists = Lists.model → Realizes M δ (x.expr P).code (x.expr P).ready m →
      ∀ xs : Env δ (x.q.domains Ty.param),
        Curried.uncurry δ _ x.sig.result (N.terms _ c δ) xs =
          b.result.tree.denote M δ m (Linked.namedValues x.q xs) := by
  let _ := N.types
  intro M m hd hl hm xs
  obtain ⟨fresh, _, hs⟩ := stored b.added
  have eq := Standard.Denotation.stored I f C fresh hc hs h
  let u : Elaboration.Body w.frag x.q.lower := abstractArgs (x.q.domains Ty.param) b.term
  have hδ := (congrFun eq δ).trans (Term.eval_map f.hom N.terms δ u _)
  refine (congrArg (fun z => Curried.uncurry δ _ x.sig.result z xs) hδ).trans ?_
  exact (eval_abstractArgs M δ b.term _ xs).trans
    ((Linked.namedTerm_eval x.q b.term M δ xs).symm.trans (congrFun (b.result.eval hd hl hm) _))

private theorem runtimeAt {A : TypeModel} (eq : v.types = A) :
    (⟨A, v.runtimeAt eq⟩ : Interpretation v.frag) = Development.runtime v := by cases eq; rfl

theorem denotes {c : v.frag.Const x.q.lower} (hc : v.lookup x.key = some ⟨x.q.lower, c⟩)
    (δ : TyEnv x.sig.params.length) :
    letI := w.types
    ∀ m : Handler (x.expr P).forms (Site.Value δ), Realizes w.runtime δ (x.expr P).code (x.expr P).ready m →
      ∀ xs : Env δ (x.q.domains Ty.param),
        Curried.uncurry δ _ x.sig.result (v.runtimeAt f.types_eq _ c δ) xs =
          b.result.tree.denote w.runtime δ m (Linked.namedValues x.q xs) := by
  let _ := w.types
  let N : Interpretation v.frag := ⟨w.types, v.runtimeAt f.types_eq⟩
  have h : N ∈ (follow Development.pinned f (Development.fixed w)).admitted := by
    rw [show N = _ from runtimeAt f.types_eq, Development.runtime_admitted]
    exact ⟨rfl, fun _ he => he.elim⟩
  have eq := admitted b _ _ h hc δ
  dsimp only [N] at eq
  rw [f.runtime_reduct] at eq
  exact fun m hm => eq m (w.dataLaw (by simp [x.on])) (w.listsLaw (by simp [x.on])) hm

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Proofs
