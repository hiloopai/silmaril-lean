module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Grouping.Scoped.Reselection.Choices
import Silmaril.Proofs.Logic.Lem.Classes.Grouping.Scoped.Reselection.Denotation

/-! # Preservation and displacement at an original Lem call -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection
open Core Lem.Reconstruction.Expression
open Classes.Reconstruction.Indexed (Call)
open CrossTarget (Spine)
open CrossTarget.Scheduled (Site)

variable {F : Fragment} {n : Nat} {g : Goal n} {cmp : F.SymbolEq} {p q : Evidence F g}

theorem sameTree_sound (h : sameTree cmp p q) : p = q := eq_of_heq (Proofs.same rfl h)

/-- Unknown symbol equality cannot refute retention. Check reflexivity
on the actual tree before treating a failed comparison as inequality. -/
theorem sameTree_iff (known : sameTree cmp p p) : sameTree cmp p q ↔ p = q :=
  ⟨sameTree_sound, fun e => e ▸ known⟩

variable {t : Surface.Target} {ss : Elaboration.Sources} {d : Spine t ss} {a : Site d.world}
    {ps ls : List String} {Γ : Ctx ps.length ls.length} {f x : Surface.Expr} {b : Ty ps.length}
    {ys : Final d} {c : Call a.before a.prior.context a.scope.visible ps ls Γ f x b}

/-- The old witnesses come from the actual call. Check viability in
the entire final indexed table, including previously blocked entries. -/
theorem retained_iff {ts} (r : Table ys.val ts) : Retained a ys c ↔ ¬ Displaced a c ts :=
  Proofs.retained_iff r

/-- In any final model the unique new dictionary at each position is
the actual earlier choice interpreted at the reduct. Local slots stay
in their original scope. No factory body or method law is assumed. -/
theorem Retained.supplies (ok : Retained a ys c) {D : TypeModel} (N : @Model D d.world.frag)
    (δ : TyEnv ps.length) (ρ : Env δ Γ) (i : Fin c.ref.symbol.needs.length) (v) :
    Adapter.ValueAt N δ ρ (Adapter.dictionaries ls Γ).env ys.val (c.ref.symbol.signature.goals c.ref.args i)
      (c.inst.args (c.ref.symbol.needs.get i).param) v ↔ v = c.ref.dicts.values (N.reduct a.through.hom) δ ρ i :=
  Proofs.supplies ok N δ ρ i v

variable {path : Elaboration.Key} {sig : Elaboration.Signature} {needs : List (Requirement sig.params.length)}

theorem preserved_iff (v : Installed d path sig needs) (ys : Final d) :
    Preserved v ↔ v.body.result.tree.Meets code (condition v.source.origin.site ys) :=
  ⟨fun ⟨zs, h⟩ => (Subtype.ext (zs.property.unique ys.property) : zs = ys) ▸ h, fun h => ⟨ys, h⟩⟩

open Classes.Reconstruction.Linked (qualified namedValues)
variable {v : Installed d path sig needs}

/-- Existence and uniqueness after re-selection for the entire original
tree. All unchanged symbols use the final interpretation at the reduct. -/
theorem Preserved.reading (ok : Preserved v) (δ : TyEnv sig.params.length) {D : TypeModel} (N : @Model D d.world.frag)
    (xs : Env δ ((qualified sig needs).domains Ty.param)) (z : Val δ sig.result) :
    let M := N.reduct v.source.origin.site.through.hom
    Denotes v N δ xs z ↔ z = v.body.result.tree.denote M δ (meaning M δ) (namedValues (qualified sig needs) xs) :=
  Proofs.reading N ok δ xs z

/-- No interpretation laws are needed from the caller at the linked runtime. -/
theorem Preserved.denotes_iff (ok : Preserved v) (δ : TyEnv sig.params.length)
    (xs : @Env _ _ d.types δ ((qualified sig needs).domains Ty.param)) (z : @Val _ d.types δ sig.result) :
    letI := d.types
    Denotes v (d.world.runtimeAt d.development.files.extension.types_eq) δ xs z ↔
      z = Curried.uncurry δ _ sig.result (v.source.value.apply δ) xs := by
  rw [v.denotes δ xs, Installed.denote, ← v.source.origin.site.through.runtimeAt_reduct v.source.origin.site.types]
  exact ok.reading δ _ xs z

/-- Valid also at every admitted expansion realizing the original
conditional, product and list operations. -/
theorem Preserved.admitted_iff (ok : Preserved v) (δ : TyEnv sig.params.length) {P : Development.InstallPolicy}
    {C : Development.Contract (Elaboration.World.start d.policy d.types).frag}
    (N : (Development.linked d.development P C).Model) :
    letI := N.val.types
    let M := N.val.terms.reduct v.source.origin.site.through.hom
    M.reduct v.source.world.data = Data.model → M.reduct v.source.world.lists = Lists.model →
    ∀ (xs : Env δ ((qualified sig needs).domains Ty.param)) (z : Val δ sig.result),
      Denotes v N.val.terms δ xs z ↔ z = Curried.uncurry δ _ sig.result (N.val.terms _ v.source.value.symbol δ) xs := by
  intro M hd hl xs z
  rw [v.body.admitted N δ _ hd hl (realizes M δ hd) xs]
  exact ok.reading δ _ xs z

end Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection
