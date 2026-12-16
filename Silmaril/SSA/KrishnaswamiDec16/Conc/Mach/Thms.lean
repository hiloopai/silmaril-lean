module

public import Silmaril.SSA.Krishnaswami.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Par.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostOnly.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Mach.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace ModelD16

variable (I : ModelD16 𝔸 S W)

/-- The machine of threads: the machine of the model, with the ghost steps of typed terms. -/
noncomputable abbrev Mt : Machine 𝔸 I.sig W := I.mach.withGhostTD16 (TyDen I.base)

theorem mt_sub : I.Mt.Sub I.M := Machine.withGhostT_subD16 _

variable {I}

theorem mt_equivariant (hE : I.mach.Equivariant) : I.Mt.Equivariant :=
  Machine.withGhostT_equivariantD16 hE

theorem mt_noInvent (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) : I.Mt.NoInvent :=
  Machine.withGhostT_noInventD16 hI hW1

/-- Every action of the machine of threads keeps the frame. -/
theorem mt_persAct (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) (a : I.sig.Act) :
    I.Mt.PersAct a :=
  Machine.withGhostT_persActD16 hL hW1 a

/-- **Every action of the machine of threads is local**, if the actions of the model are. -/
theorem mt_localAct (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) (a : I.sig.Act) :
    I.Mt.LocalAct a :=
  Machine.withGhostT_localAct hL hW1 a

/-- **(A1) Typed trees are local**: in the machine of threads every tree is local from a part from
which it does not fault, if the actions of the model are local. -/
theorem mt_localInv (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] : I.Mt.LocalInv (fun (c : I.T X) (h : W) => ¬ I.Mt.Faults c h) :=
  Machine.withGhostT_localInv hL hW1

/-- A tree of the local steps of typed terms that is safe in `I.M` is safe in the machine of
threads. -/
theorem safe_mt {X : Type} [Nominal 𝔸 X] {J : Set W} {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸}
    {c : I.T X} {h : W}
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach) c)
    (hs : I.M.Safe J D c h Q) : I.Mt.Safe J D c h Q :=
  Machine.Safe.only (hA.mono fun _ h => h.2) hs

end ModelD16

end Ref

end SSA
