module

public import Silmaril.SSA.OfferNI.Defs
import Silmaril.Proofs.SSA.OfferNI.Edit

/-! Two renamings need agree only on public names and actual inputs. -/

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {K : Set (Slot A)} {i : Slot A} {r g g' : Payload A} {vs : List (Visit A S X)}
  {σ σ' : Cfg A S (Heap A) (Std.Fml A) X} {t : A} {x : X} {o : Option (Std.Fml A)}
  {G U : Finset A} {π ρ : FinPerm A}

public theorem payload_agree (names : Supports (↑G : Set A) σ)
    (casesAt : ∀ w ∈ U, (∃ s ∈ vs, s.input w) ∨ Protected w K σ g)
    (agree : ∀ w ∈ G, (w ∉ U ∨ (∃ s ∈ vs, s.input w) ∨ w ∈ supp g.2) → π w = ρ w)
    (read : RoundDisclosure.Takes Std.Fml.sem σ.toTbl g i r) (own : i ∈ K) :
    π • r = ρ • r := by
  have bound : supp (𝔸 := A) r ⊆ G := by
    generalize eq : σ.toTbl = T at read
    have tbl := eq ▸ (Cfg.supports_iff.mp names).1
    clear eq casesAt agree own
    induction read with
    | last port act =>
      have sub := act.given_subset tbl
      cases port <;> exact sub
    | more port act _ ih =>
      apply ih
      cases port with
      | lock =>
        obtain ⟨_, _, _, _, _, hit, _, _, rfl⟩ := act.acquire_inv
        obtain ⟨key, formula, _⟩ := Tbl.supports_lk tbl hit
        exact Tbl.supports_lkIns tbl key (supports_pair (supports_iff_supp.mpr formula)
          (show Supports (↑G : Set A) (LockE.held : LockE (Payload A)) from fun _ _ => rfl))
      | thread =>
        obtain ⟨_, _, _, hit, _, rfl⟩ := act.join_inv
        exact Tbl.supports_thDel tbl (Tbl.supports_th tbl hit).1
  apply smul_eq_of_eqOn_supp
  intro w hw
  apply agree w (bound hw)
  by_cases secret : w ∈ U
  · rcases casesAt w secret with input | ok
    · exact .inr (.inl input)
    obtain ⟨_, _, sub, rigid⟩ := ok.chain read
    exact .inr (.inr (sub (rigid own hw)))
  · exact .inl secret

public theorem result_agree (names : Supports (↑G : Set A) σ)
    (casesAt : ∀ w ∈ U, (∃ s ∈ vs, s.input w) ∨ Protected w K σ g)
    (agree : ∀ w ∈ G, (w ∉ U ∨ ∃ s ∈ vs, s.input w) → π w = ρ w)
    (read : Move Std.Fml.sem σ g (.cont t x r o) σ' g') (fit : Fits Std.Fml.sem σ' g') :
    π • MvLbl.cont t x r o = ρ • MvLbl.cont t x r o := by
  let l := MvLbl.cont t x r o
  have holds : Supports (↑l.given : Set A) l := MvLbl.supports_iff.mpr (Finset.Subset.refl _)
  apply holds.smul_eq_of_eqOn
  intro w hw
  apply agree w (read.given_subset names hw)
  by_cases secret : w ∈ U
  · rcases casesAt w secret with input | ok
    · exact .inr input
    exact (ok.move read fit ⟨hw, trivial⟩).elim
  · exact .inl secret

end SSA.Pool.OfferNI.Proofs
