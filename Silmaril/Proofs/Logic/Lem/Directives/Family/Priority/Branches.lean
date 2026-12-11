module

public import Silmaril.Logic.Lem.Directives.Family.Priority.Branches
public import Silmaril.Logic.Lem.Directives.Family.Semantics
public import Silmaril.Logic.Lem.Pattern.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Family.Priority.Proofs
open Core Elaboration Pattern
variable {ns names ty t z pats} {col : Column ns names ty pats}
  {hist : List (CrossTarget.Scheduled.Site z)} (a : Winner col t hist)
  {n : Nat} (σ : Fin a.checked.params.length → Ty n) {r : Ty n} {l : Locals n}
  {bs : ∀ i, Term z.frag l.ctx ((a.layout σ).branch r i)}
  {alt : Layout.Default a.checked.exhaustive (Term z.frag l.ctx r)}
  {D : TypeModel} {O : @Observations D} {M : Model z.frag}
  {cs : List (Clause M l (a.layout σ).carrier r)}
  (rows : a.Branches σ bs alt cs) (δ : TyEnv n) (ρ : Env δ l.ctx)
  (sep : (a.layout σ).Separates δ (a.checked.make σ (M.reduct a.site.through.hom) δ))
  (x : Val δ (a.layout σ).carrier)

include rows sep in
theorem rows_iff (y : Val δ r) :
    (a.layout σ).Result δ (a.checked.make σ (M.reduct a.site.through.hom) δ) x
      (fun i => (bs i).eval M δ ρ) (fun h => (alt h).eval M δ ρ) y ↔ ∃ i, First δ ρ x cs i y := by
  let L := a.layout σ
  let make := a.checked.make σ (M.reduct a.site.through.hom) δ
  let B := fun i => (bs i).eval M δ ρ
  let A := fun h => (alt h).eval M δ ρ
  have forward : ∀ y, L.Result δ make x B A y → ∃ i, First δ ρ x cs i y := by
    rintro _ (⟨p, rfl, rfl⟩ | ⟨h, miss, rfl⟩)
    · exact (rows δ ρ).1 p
    · exact (rows δ ρ).2 h _ miss
  refine ⟨forward y, ?_⟩
  rintro ⟨i, hi⟩
  obtain ⟨v, hv, _⟩ := L.unique_result δ make sep x B A
  obtain ⟨j, hj⟩ := forward v hv
  exact (First.unique δ hj hi).2 ▸ hv

end Silmaril.Logic.Lem.Directives.Family.Priority.Proofs
