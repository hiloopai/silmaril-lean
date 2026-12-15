module

public import Silmaril.SSA.Krishnaswami.Seg.Wait.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Wait.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Wait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a s l u

namespace SSA.Seg

open Nom

variable {S : Type s} {L : Type l}

variable {mv : S → Bool → S → Prop}

theorem Moves.trans {m m' : Mark} {p p₁ p₂ : S} (h : Moves mv m p p₁) (h' : Moves mv m' p₁ p₂) :
    Moves mv (m * m') p p₂ :=
  Moves.proof_trans h h'

theorem MInf.unfold {p : S} (h : MInf mv p) :
    ∃ m p', Moves mv m p p' ∧ m.marked = true ∧ MInf mv p' :=
  MInf.proof_unfold h

theorem MInf.of_moves {m : Mark} {p p₁ : S} (hr : Moves mv m p p₁) (h : MInf mv p₁) :
    MInf mv p :=
  MInf.proof_of_moves hr h

variable {U : Type u}

/-- Waiting twice is waiting. -/
theorem wait_wait (st : S → L) (mv : S → Bool → S → Prop) (u : U) :
    StObs.bind (wait st mv u) (fun _ => wait st mv u) = wait st mv u :=
  proof_wait_wait st mv u

/-- The segments beside an environment that makes no names: the families over the positions that
are unchanged by waiting on each side.  They are a complete Elgot monad. -/
def segPlain (𝔸 : Type a) [DecidableEq 𝔸] [Nominal 𝔸 U] (st : S → L)
    (mv : S → Bool → S → Prop) (u : U) : ElgotMonad.{a, u, max s l u} 𝔸 :=
  (stObs 𝔸 (divAt st)).fix (wait st mv u) (wait_wait st mv u)

/-- Sequencing of segments is monotone for inclusion. -/
theorem segPlain_bind_mono (𝔸 : Type a) [DecidableEq 𝔸] [Nominal 𝔸 U] (st : S → L)
    (mv : S → Bool → S → Prop) (u : U) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {m m' : (segPlain 𝔸 st mv u).T X} {f g : X → (segPlain 𝔸 st mv u).T Y}
    (h : StObs.Le m.1 m'.1) (h' : ∀ x, StObs.Le (f x).1 (g x).1) :
    StObs.Le ((segPlain 𝔸 st mv u).bind m f).1 ((segPlain 𝔸 st mv u).bind m' g).1 :=
  (stObs 𝔸 (divAt st)).f_bind_mono (wait st mv u) (wait_wait st mv u)
    (fun a b => StObs.Le a b) (fun _ _ h h' => StObs.bind_mono h h') trivial trivial h h'

/-- Iteration of segments is monotone for inclusion. -/
theorem segPlain_dagger_mono (𝔸 : Type a) [DecidableEq 𝔸] [Nominal 𝔸 U] (st : S → L)
    (mv : S → Bool → S → Prop) (u : U) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {f g : X → (segPlain 𝔸 st mv u).T (Y ⊕ X)} (h : ∀ x, StObs.Le (f x).1 (g x).1) (x : X) :
    StObs.Le ((segPlain 𝔸 st mv u).dagger f x).1 ((segPlain 𝔸 st mv u).dagger g x).1 :=
  (stObs 𝔸 (divAt st)).f_dagger_mono (wait st mv u) (wait_wait st mv u)
    (fun a b => StObs.Le a b) (fun _ _ h x => StObs.dagger_mono h x) trivial trivial h x

end SSA.Seg
