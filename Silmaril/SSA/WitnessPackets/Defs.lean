module

public import Silmaril.SSA.RecordSaturation.Names.Defs

/-!
# Retaining the argument while hiding an SSA witness

New definitions for Neel Krishnaswami's *ssa-v2*, refined base theory §1.9.
See [the guide](README.md) and `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public noncomputable section

namespace SSA.WitnessPackets

open Ref Nom SSA.Std RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Z Y : sig.Ty}

/-- Exchange the last two components of the environment. -/
def swap (Q : Assn (model N) (A :: Z :: Γ)) : Assn (model N) (Z :: A :: Γ) :=
  Q.map (fun δ => ((δ.1.1, δ.2), δ.1.2)) (fun _ _ => rfl)

/-- Additional owned heap carrying an argument of sort `A` under a key of sort `Z`.
The writer can place it beside any frame. Given the key and a whole heap,
all valid splittings agree on both the argument and the remainder. -/
structure Packet (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A Z : sig.Ty) where
  store : Assn (model N) (A :: Z :: Γ)
  available : (swap store).Avail
  determinate : ∀ δ, (store.fam δ).Determinate

/-- On any admitted input and for *every* compatible packet, some admissible
witness exposes the key. It can use a smaller footprint of the original input.
Neither the witness nor its footprint need be chosen by a program. -/
def Packet.Covers (q : Packet N Γ A Z) (P : Assn (model N) (A :: Y :: Γ)) : Prop :=
  ∀ γ x w, w ∈ (hidden P).sat (γ, x) →
    ∀ z p t, p ∈ q.store.sat ((γ, z), x) → SepAlg.Join p w t →
      ∃ y : (model N).ty Y, supp (𝔸 := N) z ⊆ supp (γ, y) ∧ w ∈ (P.star .top).sat ((γ, y), x)

/-- Entrywise condition. Each arrow can use its own key sort and packet. -/
def Covered : {k : sig.LTy} → LTyR (model N) (Y :: Γ) k → Prop
  | _, .top => True
  | _, .prod B C => Covered B ∧ Covered C
  | _, .arr A P _ => ∃ Z, ∃ q : Packet N Γ A Z, q.Covers P

end SSA.WitnessPackets
