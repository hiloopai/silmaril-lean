module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongHavoc.Thms
import Silmaril.Proofs.SSA.ConcurrentAudit.Havoc

/-! New ownership criterion for Neel Krishnaswami's *ssa-v2*, concurrent A5.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.ConcurrentAudit

open Nom SepAlg Machine

variable {A W T : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {X : T → Type u}
  [∀ t, Nominal A (X t)] [NomSepAlg A W]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {s t : T} {P : Fam A (X s) W} {Q : Fam A (X t) W} {h : W} {n : Finset A}

/-- Havoc of the stronger family before havoc of the weaker is invisible
exactly when the presence of the weaker footprint implies presence of the stronger. -/
theorem havoc_absorb_iff (he : M.Equivariant) (hi : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (w2 : NomSepAlg.W2 A W) (ent : ∀ x p, p ∈ P.sat x → ∃ y, p ∈ Q.sat y)
    (dp : P.Determinate) (dq : Q.Determinate) (hp : supp P ⊆ n) (hq : supp Q ⊆ n)
    (hh : supp h ⊆ n) :
    (M.withGhostT X).AgreeNom n
      ((exhaleT S s P).bind fun _ => (inhaleT S s P).bind fun _ =>
        (exhaleT S t Q).bind fun _ => inhaleT S t Q)
      ((exhaleT S t Q).bind fun _ => inhaleT S t Q) h ↔
      ((∃ y, h ∈ star (Q.sat y) Set.univ) → ∃ x, h ∈ star (P.sat x) Set.univ) :=
  Proofs.havoc_absorb_iff he hi w1 w2 ent dp dq hp hq hh

/-- Idempotence needs no ownership. If the first exhale has no witness in
the part, neither side can take a thread step in any fitting frame. -/
theorem havoc_idem (he : M.Equivariant) (hi : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (w2 : NomSepAlg.W2 A W) (dq : Q.Determinate) (hq : supp Q ⊆ n) (hh : supp h ⊆ n) :
    (M.withGhostT X).AgreeNom n
      ((exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ =>
        (exhaleT S t Q).bind fun _ => inhaleT S t Q)
      ((exhaleT S t Q).bind fun _ => inhaleT S t Q) h :=
  (havoc_absorb_iff he hi w1 w2 (fun x _ mem => ⟨x, mem⟩) dq dq hq hq hh).mpr id

end SSA.ConcurrentAudit
