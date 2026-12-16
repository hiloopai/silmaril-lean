module

public import Silmaril.SSA.Krishnaswami.Ref.Par.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostOnly.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Mach.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The machine of threads (notes/concurrent/model.md 5.8)

* `Model.Mt`: the machine of the model with the ghost steps of typed terms.  An `exhale` of a family
  that is not determinate, or an `observe` of one that is not functional, faults.
* `Model.mt_sub`: it is the machine `I.M` wherever it does not fault.
* `Model.mt_equivariant`, `Model.mt_noInvent`; `Model.mt_persAct`: every action keeps the frame, if
  the actions of the model are local.
* `Model.tAct_tStep`, `Model.safe_mt`: a tree of the actions of a thread that is safe in `I.M` is safe
  in `I.Mt`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace Model

variable (I : Model 𝔸 S W)

/-- The machine of threads: the machine of the model, with the ghost steps of typed terms. -/
noncomputable abbrev Mt : Machine 𝔸 I.sig W := I.mach.withGhostT (TyDen I.base)

theorem mt_sub : I.Mt.Sub I.M := Machine.withGhostT_sub _

variable {I}

theorem mt_equivariant (hE : I.mach.Equivariant) : I.Mt.Equivariant :=
  Machine.withGhostT_equivariant hE

theorem mt_noInvent (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) : I.Mt.NoInvent :=
  Machine.withGhostT_noInvent hI hW1

/-- Every action of the machine of threads keeps the frame. -/
theorem mt_persAct (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) (a : I.sig.Act) :
    I.Mt.PersAct a :=
  Machine.withGhostT_persAct hL hW1 a

/-- An action of a thread is a step of a typed term. -/
theorem tAct_tStep {a : I.sig.Act} (h : I.TAct a) :
    Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W a := by
  rcases h with h | rfl
  · exact h.tStep
  · trivial

/-- A tree of the actions of a thread that is safe in `I.M` is safe in the machine of threads. -/
theorem safe_mt {X : Type} [Nominal 𝔸 X] {J : Set W} {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸}
    {c : I.T X} {h : W} (hA : Machine.Acts I.TAct c) (hs : I.M.Safe J D c h Q) :
    I.Mt.Safe J D c h Q :=
  Machine.Safe.only (hA.mono fun _ h => tAct_tStep h) hs

end Model

end Ref

end SSA
