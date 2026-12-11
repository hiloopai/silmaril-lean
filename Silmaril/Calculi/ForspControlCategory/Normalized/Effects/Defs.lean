module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Institution.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Institution.Thms

/-! # Interpreting primitives through a faithful Elgot embedding -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat.Normalization
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open Silmaril.Elgot (Embedding Iterate)

universe u v
variable {κ σ : Type (u + 1)} [AtomValues κ] {P : FlatInstitution.Signature.{u, v} κ}
  {m : Type (u + 1) → Type (u + 1)} [Monad m] [Iterate m]

/-- Map just the primitive layer. Preservation of pure and bind transports
typing and the purity requirement on bottom-effect instructions. -/
def embed (e : Embedding m (May σ)) (M : Institution.Model m P) : Institution.Model (May σ) P where
  raw f x := e.map (M.raw f x)
  realizes f := by
    obtain ⟨k, enc, pureOp⟩ := M.realizes f
    refine ⟨fun x => e.map (k x), fun x => by simp only [enc, e.map_bind, e.map_pure], ?_⟩
    intro hf; obtain ⟨g, hg⟩ := pureOp hf; exact ⟨g, fun x => by simp only [hg, e.map_pure]⟩

end Silmaril.Calculi.ForspControlCategory.Normalized
