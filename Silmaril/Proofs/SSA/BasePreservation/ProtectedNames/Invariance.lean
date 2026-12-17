module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Fence
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.ReadOnly

/-! To replay read-only invariance, first protect only the argument.
A partial identity bounds it while restoring all three effect predicates.
Invariance itself then protects the heap. -/

public section
namespace SSA.BasePreservation.ProtectedNames.Proofs.Fence
open Ref SSA.Std Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {H : Guard N} {m : Mode} (g : Fence H Γ) (nb : Bool) (L : LTyR (model N) Γ l)

private noncomputable def args : {k : sig.LTy} → LTyR (model N) Γ k → LTyR (model N) Γ k
  | _, .top => .top
  | _, .prod X Y => .prod (args X) (args Y)
  | _, .arr A P _ => .arr A (P.and (.pure g.lift.allow g.lift.closed)) .one

private theorem restricts : ExitGuard.Restricts (g.args L) (L.set .one) := by
  induction L with
  | top => exact trivial
  | arr => exact ⟨rfl, fun _ _ h => h.1, ExitGuard.separates_pure _ _ _⟩
  | prod _ _ a b => exact ⟨a, b⟩

private theorem widen : SubD (g.args L) (g.lab nb L) := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ h => ⟨h.1, h.2.1⟩) (Fx.one_le _)
  | prod _ _ a b => exact .prod a b

private theorem narrow (G F : Assn (model N) Γ) :
    SubD (g.lab nb ((L.and G).star F)) ((((g.args L).and (g.cut G)).star (g.cut F)).seq (grade nb)) := by
  induction L with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr =>
    refine .arr ?_ ⟨And.right, And.right, And.right⟩
    rintro ⟨γ, a⟩ _ ⟨p, f, ⟨⟨hp, e⟩, hg, _, hs⟩, ⟨hf, _, ht⟩, j⟩
    exact ⟨⟨p, f, ⟨hp, hg⟩, hf, j⟩, e, (H.join _ j).mpr ⟨hs, ht⟩⟩

theorem invariant {S : Specs (model N)} {P : Assn (model N) Γ} {r : RTm (model N) Γ l .reg} {ε : Fx}
    (d : Der S (HeapTypicality.effects N) (.reg m L r P ε)) (ro : ε.ro) (G F : Assn (model N) Γ) (δ : Fx)
    (h : Der S (HeapTypicality.effects N) (.reg m (g.lab nb L) r (g.cut P) (grade nb))) :
    Der S (HeapTypicality.effects N) (.reg m (g.lab nb (((L.and G).star F).seq δ))
      r (g.cut ((P.and G).star F)) (grade nb)) := by
  have a := Der.narrowReg h (g.widen nb L)
  have b := Der.conseq (P' := g.cut P) (readOnly L d ro) (fun _ _ hw => hw.1)
  have c := ExitGuard.region_of (g.restricts L) a b
  have u := Der.roInv c trivial (g.cut G) (g.cut F) (grade nb)
  rw [g.seq, g.star]
  refine .subEffectReg (.conseq (.narrowReg u (g.narrow nb L G F)) ?_) ?_
  · rintro γ w ⟨p, f, ⟨⟨hp, hg⟩, e, hs⟩, hf, j⟩
    exact ⟨p, f, ⟨⟨hp, e, hs⟩, hg, e, hs⟩, hf, j⟩
  · exact ⟨fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩⟩

end SSA.BasePreservation.ProtectedNames.Proofs.Fence
