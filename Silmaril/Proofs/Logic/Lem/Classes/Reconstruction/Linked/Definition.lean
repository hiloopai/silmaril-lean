module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Proofs
open Core Lem.Reconstruction.Expression Indreln.Binders
open Elaboration (World Key)
open CrossTarget.Scheduled (Stored)

private theorem eval_reindex {n k l : Nat} {T : TypeModel} {F : Fragment}
    {Γ : Ctx n k} {a : Ty n} (M : @Model T F) (δ : TyEnv n)
    (v : Term F Γ a) (ρ : Env δ Γ) (e : k = l) :
    (e.rec (motive := fun _ h => Term F (h ▸ Γ) a) v).eval M δ
      (e.rec (motive := fun _ h => Env δ (h ▸ Γ)) ρ) = v.eval M δ ρ := by cases e; rfl

private theorem stored_cast {F : Fragment} {w : World} {k : Key} {q p : Qualified}
    (b : Elaboration.Body F q.lower) (f : Hom F w.frag) (e : q = p) (h : Stored w k (b.map f)) :
    Stored w k ((e ▸ b : Elaboration.Body F p.lower).map f) := by cases e; exact h

theorem namedTerm_eval {F : Fragment} {T : TypeModel} (q : Qualified) (t : Term F q.ctx q.plain.body)
    (M : @Model T F) (δ : TyEnv q.plain.arity) (xs : Env δ (q.domains Ty.param)) :
    (namedTerm q t).eval M δ (namedValues q xs) = t.eval M δ (extend (fun i => i.elim0) xs) :=
  eval_reindex M δ t _ (slots_depth q)

variable {t : Surface.Target} {ss : Elaboration.Sources} {d : CrossTarget.Spine t ss}
    {path : Key} {sig : Elaboration.Signature} {needs : List (Requirement sig.params.length)}
    (u : Source d path sig needs)

theorem stored : Stored d.world u.value.key (u.term.map u.origin.site.through.hom) :=
  stored_cast u.job.body.term _ u.scheme u.job.survives

theorem saved (h : (d.world.bodyAt u.value.key).isSome) :
    u.value.saved h = u.term.map u.origin.site.through.hom := by
  let v := (d.world.bodyAt u.value.key).get h
  obtain ⟨c, hc, eq⟩ := stored u
  have e : v = c := Option.some.inj ((Option.some_get h).trans hc)
  subst c
  have pair := Sigma.mk.inj eq
  exact eq_of_heq ((eqRec_heq pair.1 v.term).trans pair.2)

variable {u} {X : Forms sig.params} {code : Handler X (Site.Code u.world.frag)}
    {ok : Condition X u.world.frag} (v : Definition u code ok)
    {T : TypeModel} {δ : TyEnv sig.params.length}

theorem eval {M : @Model T u.world.frag} {m : Handler X (Site.Value δ)}
    (hd : M.reduct u.world.data = Data.model) (hl : M.reduct u.world.lists = Lists.model)
    (hm : Realizes M δ code ok m) (xs : Env δ ((qualified sig needs).domains Ty.param)) :
    Curried.uncurry δ _ sig.result (u.term.value M δ) xs =
      v.result.tree.denote M δ m (namedValues (qualified sig needs) xs) := by
  refine (eval_open _ _ v.opened M δ _ xs).trans ?_
  exact (namedTerm_eval (qualified sig needs) v.opened.val M δ xs).symm.trans (congrFun (v.result.eval hd hl hm) _)

theorem admitted {P : Development.InstallPolicy} {C : Development.Contract (World.start d.policy d.types).frag}
    (N : (Development.linked d.development P C).Model) (δ : TyEnv sig.params.length) :
    letI := N.val.types
    let M := N.val.terms.reduct u.origin.site.through.hom
    ∀ m : Handler X (Site.Value δ), M.reduct u.world.data = Data.model →
      M.reduct u.world.lists = Lists.model → Realizes M δ code ok m →
      ∀ xs : Env δ ((qualified sig needs).domains Ty.param),
        Curried.uncurry δ _ sig.result (N.val.terms _ u.value.symbol δ) xs =
          v.result.tree.denote M δ m (namedValues (qualified sig needs) xs) := by
  let _ := N.val.types
  intro M m hd hl hm xs
  have h := Standard.Denotation.stored P d.development.files.extension C rfl u.value.found (stored u) N.property
  have eq := (congrFun h δ).trans (Term.eval_map u.origin.site.through.hom N.val.terms δ u.term _)
  exact (congrArg (fun f => Curried.uncurry δ _ sig.result f xs) eq).trans (eval v hd hl hm xs)

theorem denotes (δ : TyEnv sig.params.length) :
    letI := d.types
    let M := u.world.runtimeAt u.origin.site.types
    ∀ m : Handler X (Site.Value δ), M.reduct u.world.data = Data.model →
      M.reduct u.world.lists = Lists.model → Realizes M δ code ok m →
      ∀ xs : Env δ ((qualified sig needs).domains Ty.param),
        Curried.uncurry δ _ sig.result (u.value.apply δ) xs =
          v.result.tree.denote M δ m (namedValues (qualified sig needs) xs) := by
  let _ := d.types
  intro M m hd hl hm xs
  obtain ⟨c, hc, _⟩ := stored u
  have h : (d.world.bodyAt u.value.key).isSome := by rw [hc]; rfl
  have he := (u.value.saved_eq h δ).symm
  erw [saved u, Term.value, Term.eval_map, u.origin.site.through.runtimeAt_reduct u.origin.site.types] at he
  exact (congrArg (fun f => Curried.uncurry δ _ sig.result f xs) he).trans (eval v hd hl hm xs)

end Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Proofs
