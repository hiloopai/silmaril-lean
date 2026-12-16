module

public import Silmaril.SSA.Refinement.NoFault.Posts.Defs
import Silmaril.Proofs.SSA.Refinement.NoFault.Posts

/-!
# Run postconditions on the no-fault domain

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.11 and `invariant-safety.md` §1.1,
revision `a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d e : Tree (thrSigF A F S).R X} {p : Part A W F}
  {L K : Set (Tree (thrSigF A F S).R X)}
variable {E : Pool.Env A W F X} {σ : Cfg A S W F X} {g : Part A W F}
  {Post : Finset A → Set (X × Part A W F)}

open Pool.LocalOutcomes

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- The two released presentations of the local action check agree in a fitting pool. -/
theorem local_iff (hf : Fits sem σ g) :
    ¬ LocalFault M sem D σ ↔ ¬ Fault M sem σ g ∧ Outbox.Local M D σ :=
  Proofs.local_iff hf

/-- Exact decomposition for Silmaril's stop-source reading of run validity. -/
theorem valid_iff :
    Outbox.Valid M sem Post Sp s c p ↔
      Domain M sem Sp s c p ∧ Outbox.Returns M sem Post Sp s c p ∧ Stops M sem Sp s c p :=
  Proofs.valid_iff

/-- Each run-valid tree is in the new comparison domain. -/
theorem Domain.of_valid (h : Outbox.Valid M sem Post Sp s c p) : Domain M sem Sp s c p :=
  (valid_iff.mp h).1

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- An initially known id live at the end has its original run token. -/
theorem live_token {u v : Finset A × Cfg A S W F X × E.Q} {t : A}
    (ht : t ∈ u.1) (hr : (sys M sem E).Reach u v) (hl : t ∈ v.2.1.pool.dom) :
    v.2.1.tok.val t = u.2.1.tok.val t :=
  Proofs.live_token ht hr hl

/-- Exact token formulas suffice to recover the stop post from fault freedom. -/
theorem Domain.stops_of_exact (hc : Domain M sem Sp s c p) (hex : ExactTokens sem Sp s) :
    Stops M sem Sp s c p :=
  Proofs.stops_of_exact hc hex

/-- Transport independent return posts without nodewise safety on either side. -/
theorem Order.returns_down (hw : NomSepAlg.W1 A W) (h : Order M sem tests Sp s c d p)
    (hi : Outbox.Independent s Post) (hv : Outbox.Returns M sem Post Sp s d p) :
    Outbox.Returns M sem Post Sp s c p :=
  Proofs.returns_down hw h hi hv

/-- Given validity above, the stop bound below is the only remaining
obligation for an independent return post. -/
theorem Order.valid_iff_stops (hw : NomSepAlg.W1 A W) (h : Order M sem tests Sp s c d p)
    (hi : Outbox.Independent s Post) (hv : Outbox.Valid M sem Post Sp s d p) :
    Outbox.Valid M sem Post Sp s c p ↔ Stops M sem Sp s c p :=
  ⟨fun h' => (valid_iff.mp h').2.2,
    fun stop => valid_iff.mpr ⟨h.left, Order.returns_down hw h hi hv.returns, stop⟩⟩

/-- Fixed return posts require no world law or monotonicity. -/
theorem Order.constant_iff_stops (h : Order M sem tests Sp s c d p)
    {Q : Set (X × Part A W F)} (hv : Outbox.Valid M sem (fun _ => Q) Sp s d p) :
    Outbox.Valid M sem (fun _ => Q) Sp s c p ↔ Stops M sem Sp s c p :=
  ⟨fun h' => (valid_iff.mp h').2.2,
    fun stop => valid_iff.mpr ⟨h.left, Outbox.constant h.shows.finRev hv.returns, stop⟩⟩

theorem Order.valid_down (hw : NomSepAlg.W1 A W) (h : Order M sem tests Sp s c d p)
    (hi : Outbox.Independent s Post) (hex : ExactTokens sem Sp s)
    (hv : Outbox.Valid M sem Post Sp s d p) : Outbox.Valid M sem Post Sp s c p :=
  (Order.valid_iff_stops hw h hi hv).mpr (Domain.stops_of_exact h.left hex)

end SSA.Refinement.NoFault
