module

public import Silmaril.Logic.Lem.Reconstruction.Language.Symbols

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Proofs
open Core Elaboration Expression

theorem lookup (g : Store) (k : Key) (s : Scheme) :
    registered g.lookup k s ↔ g.known k s := by
  simp [registered, Store.lookup, Store.known, Option.map_map]

theorem symbol {g : Store} {s : Scheme} (z : g.frag.Const s) :
    g.lookup z.val = some ⟨s, z⟩ := by
  obtain ⟨k, hk⟩ := z
  exact Option.map_eq_some_iff.mpr ⟨⟨s, hk⟩, by simp; exact hk, rfl⟩

theorem supplies {F} {dst : Lookup F} {g : Store}
    (h : ∀ k s, g.known k s → registered dst k s) :
    ∃ f, g.lookup.Preserves dst f := by
  have found (s : Scheme) (z : g.frag.Const s) : ∃ c, dst z.val = some ⟨s, c⟩ := by
    obtain ⟨⟨u, c⟩, eq, e⟩ := Option.map_eq_some_iff.mp (h z.val s z.property)
    change u = s at e
    subst u
    exact ⟨c, eq⟩
  refine ⟨fun s z => (found s z).choose, ?_⟩
  intro k c hk
  obtain ⟨⟨s, h⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hk
  exact (found s ⟨k, h⟩).choose_spec

theorem unique {F} {dst : Lookup F} {g : Store} {i j : Hom g.frag F}
    (hi : g.lookup.Preserves dst i) (hj : g.lookup.Preserves dst j) : i = j := by
  funext s z
  have e := Option.some.inj ((hi (symbol z)).symm.trans (hj (symbol z)))
  exact eq_of_heq (Sigma.mk.inj e).2

theorem denote {D : TypeModel} {ps ls : List String} {F G : Fragment} {ns : Namespace}
    {X : Forms ps} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}
    {src : Lookup F} {dst : Lookup G} {f : Hom F G} (hmap : src.Preserves dst f)
    (t : Tree src ns ps X ls Γ e a) (M : @Model D G) (δ : TyEnv ps.length)
    (h : Handler X (@Site.Value _ D δ)) :
    (t.linkSymbols hmap).denote M δ h = t.denote (M.reduct f) δ h := by
  induction t
  case form op _ ih => exact congrArg (h op) (funext ih)
  case ite _ _ _ i j k =>
    funext ρ
    simp only [Tree.linkSymbols, Tree.denote, j, k]
    rw [i]
  case global => rfl
  all_goals funext ρ; simp_all only [Tree.linkSymbols, Tree.denote]
  all_goals rfl

end Silmaril.Logic.Lem.Reconstruction.Language.Proofs
