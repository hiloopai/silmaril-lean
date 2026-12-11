module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Reconstruction.Linked.Definition

/-! # Meanings of a public definition at its original site -/

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Linked
open Core Lem.Reconstruction.Expression Indreln.Binders
open Elaboration (World Key)
open CrossTarget.Scheduled (Stored)

theorem namedTerm_eval {F : Fragment} {T : TypeModel} (q : Qualified) (t : Term F q.ctx q.plain.body)
    (M : @Model T F) (δ : TyEnv q.plain.arity) (xs : Env δ (q.domains Ty.param)) :
    (namedTerm q t).eval M δ (namedValues q xs) = t.eval M δ (extend (fun i => i.elim0) xs) :=
  Proofs.namedTerm_eval q t M δ xs

variable {t : Surface.Target} {ss : Elaboration.Sources} {d : CrossTarget.Spine t ss}
    {path : Key} {sig : Elaboration.Signature} {needs : List (Requirement sig.params.length)}
    (u : Source d path sig needs)

theorem Source.stored : Stored d.world u.value.key (u.term.map u.origin.site.through.hom) :=
  Proofs.stored u

theorem Source.available : (d.world.bodyAt u.value.key).isSome := by
  obtain ⟨_, h, _⟩ := u.stored
  rw [h]; rfl

theorem Source.saved (h : (d.world.bodyAt u.value.key).isSome) :
    u.value.saved h = u.term.map u.origin.site.through.hom :=
  Proofs.saved u h

variable {u} {X : Forms sig.params} {code : Handler X (Site.Code u.world.frag)}
    {ok : Condition X u.world.frag} (v : Definition u code ok)
    {T : TypeModel} {δ : TyEnv sig.params.length}

theorem Definition.eval {M : @Model T u.world.frag} {m : Handler X (Site.Value δ)}
    (hd : M.reduct u.world.data = Data.model) (hl : M.reduct u.world.lists = Lists.model)
    (hm : Realizes M δ code ok m) (xs : Env δ ((qualified sig needs).domains Ty.param)) :
    Curried.uncurry δ _ sig.result (u.term.value M δ) xs =
      v.result.tree.denote M δ m (namedValues (qualified sig needs) xs) :=
  Proofs.eval v hd hl hm xs

theorem Definition.admitted {P : Development.InstallPolicy} {C : Development.Contract (World.start d.policy d.types).frag}
    (N : (Development.linked d.development P C).Model) (δ : TyEnv sig.params.length) :
    letI := N.val.types
    let M := N.val.terms.reduct u.origin.site.through.hom
    ∀ m : Handler X (Site.Value δ), M.reduct u.world.data = Data.model →
      M.reduct u.world.lists = Lists.model → Realizes M δ code ok m →
      ∀ xs : Env δ ((qualified sig needs).domains Ty.param),
        Curried.uncurry δ _ sig.result (N.val.terms _ u.value.symbol δ) xs =
          v.result.tree.denote M δ m (namedValues (qualified sig needs) xs) :=
  Proofs.admitted v N δ

theorem Definition.denotes (δ : TyEnv sig.params.length) :
    letI := d.types
    let M := u.world.runtimeAt u.origin.site.types
    ∀ m : Handler X (Site.Value δ), M.reduct u.world.data = Data.model →
      M.reduct u.world.lists = Lists.model → Realizes M δ code ok m →
      ∀ xs : Env δ ((qualified sig needs).domains Ty.param),
        Curried.uncurry δ _ sig.result (u.value.apply δ) xs =
          v.result.tree.denote M δ m (namedValues (qualified sig needs) xs) :=
  Proofs.denotes v δ

end Silmaril.Logic.Lem.Classes.Reconstruction.Linked
