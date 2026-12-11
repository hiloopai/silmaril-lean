module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Thms
import Silmaril.Proofs.Logic.Lem.Sugar.Examples.PPC.Guarded

/-! # First-row success of the guarded optional projection -/

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Guarded
open Core Elaboration Pattern Pattern.Partial Pattern.Partial.Linked

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F}
  (i : Image.Inputs (O := O) M) (δ : TyEnv 2) (σ : Env δ Image.scope.ctx)

/-- The winner is the payload of the allocated unary constructor. -/
theorem projection_iff (x : Val δ Image.Opt) (y : Val δ Image.B) :
    First δ σ x [Image.projection i] 0 y ↔ x = i.just.1.value M δ y :=
  Proofs.projection_iff i δ σ x y

/-- The filter accepts precisely when the partial projection succeeds.
A payload equal to the result type's point still counts as a hit. -/
theorem guard_iff_hit :
    (Image.keep i).eval M δ σ = true ↔
      First δ σ (Image.arg.eval M δ σ) [Image.projection i] 0 ((Image.project i).eval M δ σ) :=
  Proofs.guard_iff_hit i δ σ

/-- Any completion agreeing with first-hit semantics has the same
value on a retained input, even for an environment-dependent miss. -/
theorem project_on_guard (g : (Image.keep i).eval M δ σ = true)
    {miss y : Val δ Image.B} (h : Returns δ σ (Image.arg.eval M δ σ) [Image.projection i] miss y) :
    y = (Image.project i).eval M δ σ :=
  h.hit ((guard_iff_hit i δ σ).mp g)

/-- The partial observation distinguishes failure from any payload,
independently of the fallback supplied to the compiled projection. -/
theorem projection_run (fallback : Term F Image.scope.ctx Image.B) :
    (Pattern.compile i.resolver.data Image.arg fallback [Image.projection i]).run M δ σ =
      if (show Bool from (Image.keep i).eval M δ σ) then some ((Image.project i).eval M δ σ) else none :=
  Proofs.projection_run i δ σ fallback

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {fs : List Surface.File} {b : DevelopmentWith r p.types fs} (c : Verified p inc b)

/-- A member of the actual qualified export is witnessed by a winning
projection in the comprehension's lexical environment, and conversely. -/
theorem Verified.mem_first (d : Bool) (f : @Val 2 b.world.types δ Image.A → @Val 2 b.world.types δ Image.Opt)
    (xs : @Val 2 b.world.types δ (Sets.ty Image.A)) (y : @Val 2 b.world.types δ Image.B) :
    letI := b.world.types
    letI : @Observations b.world.types := (views p inc b).2.observations
    let i := c.inputs.val
    let ρ : Env δ Image.l.ctx := Fin.cases xs (Fin.cases f (fun j => j.elim0))
    i.codec.members δ Image.B (b.world.runtime _ c.code.ref.symbol δ d f xs) y = true ↔
      ∃ x, i.codec.members δ Image.A xs x = true ∧
        First (M := b.world.runtime) (l := Image.scope) δ (ρ.push x) (f x) [Image.projection i] 0 y :=
  (c.mem δ d f xs y).trans (exists_congr fun x =>
    and_congr_right fun _ => (projection_iff c.inputs.val δ _ (f x) y).symm)

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Guarded
