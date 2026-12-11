module

public import Silmaril.Logic.Lem.Reconstruction.Language.Symbols
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Symbols

/-! # From a scheme table to an arbitrary extension of its interpretation -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration Expression
variable {g : Store} {F G : Fragment} {w v : World} {dst : Lookup F}

theorem Store.registered (g : Store) : Expression.registered g.lookup = g.known :=
  funext fun k => funext fun s => propext (Proofs.lookup g k s)

theorem Store.symbol {s} (z : g.frag.Const s) : g.lookup z.val = some ⟨s, z⟩ :=
  Proofs.symbol z

/-- There is no semantic choice of symbol once the corresponding
canonical keys and schemes are supplied. -/
theorem Store.supplies (h : ∀ k s, g.known k s → Expression.registered dst k s) :
    ∃! f, g.lookup.Preserves dst f := by
  obtain ⟨f, hf⟩ := Proofs.supplies h
  exact ⟨f, hf, fun _ hi => Proofs.unique hi hf⟩

variable {ps ls : List String} {ns : Namespace} {X : Forms ps}
    {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

theorem Store.typed_iff :
    Typed g.known ns ps X ls Γ e a ↔ Nonempty (Tree g.lookup ns ps X ls Γ e a) := by
  rw [← Store.registered]
  exact ⟨fun t => t.intrinsic (fun _ _ h => h), fun ⟨t⟩ => t.typing⟩

theorem preserves_after {src : Lookup F} {f : Hom F w.frag}
    (h : src.Preserves w.lookup f) (i : Extension w v) :
    src.Preserves v.lookup (f.comp i.hom) := fun hx => i.lookup (h hx)

/-- The two terms use the same open interpretation of the source forms. -/
theorem link_denote {D : TypeModel} {src : Lookup G} {f : Hom G F}
    (h : src.Preserves dst f) (t : Tree src ns ps X ls Γ e a)
    (M : @Model D F) (δ : TyEnv ps.length) (μ : Handler X (Site.Value δ)) :
    (t.linkSymbols h).denote M δ μ = t.denote (M.reduct f) δ μ :=
  Proofs.denote h t M δ μ

end Silmaril.Logic.Lem.Reconstruction.Language
