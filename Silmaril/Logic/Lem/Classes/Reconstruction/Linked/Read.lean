module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read

/-! # Public readings with the two class forms at the original installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Linked
open Core Lem.Reconstruction.Expression
open Elaboration (Key World)
open CrossTarget (Spine)

variable {t : Surface.Target} {ss : Elaboration.Sources} {d : Spine t ss}
    {path : Key} {sig : Elaboration.Signature} {needs : List (Requirement sig.params.length)}

namespace Source
variable (u : Source d path sig needs)

def forms : Forms sig.params :=
  Forms.sum (Form u.world u.context u.ns sig.params) (Indexed.Form u.world u.context u.ns sig.params)

def code : Handler u.forms (Site.Code u.world.frag) := Handler.sum Reconstruction.code Indexed.code
def ready : Condition u.forms u.world.frag := Condition.sum Reconstruction.ready Indexed.ready

def proposer (fuel : Nat) : Read.Proposer u.world u.code u.ready :=
  (Reconstruction.proposer u.world u.context u.ns fuel).sum (Indexed.proposer u.world u.context u.ns fuel)

def meaning {T : TypeModel} (M : @Model T u.world.frag) (δ : TyEnv sig.params.length) :
    Handler u.forms (Site.Value δ) :=
  Handler.sum (Reconstruction.meaning M δ) (Indexed.meaning M δ)

theorem licensed : Licensed u.world u.ns u.code u.ready :=
  Licensed.sum (Reconstruction.licensed d.classes u.origin.site.rules rfl)
    (Indexed.licensed d.classes u.origin.site.rules rfl)

theorem realizes {T : TypeModel} (M : @Model T u.world.frag) (δ : TyEnv sig.params.length)
    (hd : M.reduct u.world.data = Data.model) :
    Realizes M δ u.code u.ready (u.meaning M δ) :=
  Realizes.sum (Reconstruction.realizes M δ hd) (Indexed.realizes M δ hd)

end Source

structure Certificate (d : Spine t ss) (path : Key) (sig : Elaboration.Signature)
    (needs : List (Requirement sig.params.length)) where
  source : Source d path sig needs
  body : Definition source source.code source.ready

/-- Use `Spine.standard` on a Standard link. Clients with additional
forms can sum their proposals with `Source.proposer` in `Source.read?`. -/
def definition? (d : Spine t ss) (path : Key) (sig : Elaboration.Signature)
    (needs : List (Requirement sig.params.length)) (fuel := 256) :
    Option (Certificate d path sig needs) := do
  let u ← source? d path sig needs fuel
  let v ← u.read? u.code u.ready (u.proposer fuel).step fuel
  return ⟨u, v⟩

namespace Certificate
variable (v : Certificate d path sig needs) (δ : TyEnv sig.params.length)

theorem lowers : Elaboration.Lowers v.source.world v.source.ns sig.params (Adapter.slots (qualified sig needs))
    (locals (qualified sig needs)) v.source.rhs.val sig.result (namedTerm (qualified sig needs) v.body.opened.val).erase :=
  v.body.result.lowers v.source.licensed

def denote (xs : @Env _ _ d.types δ ((qualified sig needs).domains Ty.param)) : @Val _ d.types δ sig.result :=
  letI := d.types
  let M := v.source.world.runtimeAt v.source.origin.site.types
  v.body.result.tree.denote M δ (v.source.meaning M δ) (namedValues (qualified sig needs) xs)

private theorem primitives {D r} (w : World) (h : w.types = D) (hr : w.rules = some r) :
    letI := D
    (w.runtimeAt h).reduct w.data = Data.model ∧ (w.runtimeAt h).reduct w.lists = Lists.model := by
  cases h
  exact ⟨w.dataLaw (by simp [hr]), w.listsLaw (by simp [hr])⟩

theorem denotes (xs : @Env _ _ d.types δ ((qualified sig needs).domains Ty.param)) :
    letI := d.types
    Curried.uncurry δ _ sig.result (v.source.value.apply δ) xs = v.denote δ xs :=
  let h := primitives v.source.world v.source.origin.site.types v.source.origin.site.rules
  v.body.denotes δ _ h.1 h.2 (v.source.realizes _ δ h.1) xs

theorem hol4 (V : HOL4.FromLem.Family.Vocabulary sig.params.length) (stem : String)
    (xs : @Env _ _ d.types δ ((qualified sig needs).domains Ty.param)) :
    letI := d.types
    Curried.uncurry δ _ sig.result (v.source.value.readHOL4 v.source.available V stem δ) xs = v.denote δ xs := by
  erw [v.source.value.readHOL4_eq]
  exact v.denotes δ xs

theorem isabelle (xs : @Env _ _ d.types δ ((qualified sig needs).domains Ty.param)) :
    letI := d.types
    Curried.uncurry δ _ sig.result (v.source.value.readIsabelle v.source.available δ) xs = v.denote δ xs := by
  erw [v.source.value.readIsabelle_eq]
  exact v.denotes δ xs

theorem admitted {P : Development.InstallPolicy} {C : Development.Contract (World.start d.policy d.types).frag}
    (N : (Development.linked d.development P C).Model) :
    letI := N.val.types
    let M := N.val.terms.reduct v.source.origin.site.through.hom
    M.reduct v.source.world.data = Data.model → M.reduct v.source.world.lists = Lists.model →
    ∀ xs : Env δ ((qualified sig needs).domains Ty.param),
      Curried.uncurry δ _ sig.result (N.val.terms _ v.source.value.symbol δ) xs =
        v.body.result.tree.denote M δ (v.source.meaning M δ) (namedValues (qualified sig needs) xs) := by
  intro M hd hl xs
  exact v.body.admitted N δ _ hd hl (v.source.realizes M δ hd) xs

end Certificate
end Silmaril.Logic.Lem.Classes.Reconstruction.Linked
