module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Ordinary.Defs
import Silmaril.Proofs.Cerberus.Bmc.Cat.RC11.CoherenceSupport

public section
namespace Silmaril.Cerberus.Bmc.Cat.RC11

variable {n m : Nat} {e : Fin n ≃ Fin m} {x : Env n} {y : Env m}

theorem CoherenceSupport.of_check (ok : CoherenceSupport.check e x y = true) :
    CoherenceSupport e x y := checkedSupport ok

/-- The actual pinned coherence expression is invariant under reindexing
and changes outside its active dependency support. No visibility premise. -/
theorem CoherenceSupport.coherence_eq (h : CoherenceSupport e x y) (a b : Fin n) :
    coherence x a b = coherence y (e a) (e b) := coherenceReindex h a b

theorem CoherenceSupport.coherence_iff (h : CoherenceSupport e x y) :
    (∀ a, ¬ (coherence x).Holds a a) ↔ ∀ b, ¬ (coherence y).Holds b b := coherenceIff h

theorem CoherenceSupport.atomic1_eq (h : CoherenceSupport e x y) (a b : Fin n) :
    (matrix x "eco").guard x.active a b = (matrix y "eco").guard y.active (e a) (e b) :=
  atomic1Reindex h a b

theorem CoherenceSupport.atomic2_eq (h : CoherenceSupport e x y) (a b : Fin n) :
    atomicityTwo x a b = atomicityTwo y (e a) (e b) := atomic2Reindex h a b

theorem CoherenceSupport.sbRf_eq (h : CoherenceSupport e x y) (a b : Fin n) :
    sbRf x a b = sbRf y (e a) (e b) := sbRfReindex h a b

theorem exported_hb_eq (η : Env n) : exportedHb η = (matrix η "hb").guard η.active := exportHb η

theorem hb_plus (η : Env n) : matrix η "hb" =
    (Matrix.guard (fun a b => matrix η "sb" a b || matrix η "sw" a b) η.active).plus := hbPlus η

theorem sw_cell (η : Env n) (a b : Fin n) : matrix η "sw" a b =
    (η.active a && η.active b && (matrix η "sw_prime" a b || η.rel .asw a b)) := swCell η a b

theorem sb_cell (η : Env n) (a b : Fin n) : matrix η "sb" a b =
    (η.active a && η.active b && (η.rel .po a b || (η.set .i a && η.baseSet .m b && !η.set .i b))) := sbCell η a b

theorem sw_prime_eq_false (η : Env n) (a b : Fin n) (no : (η.set .rel a || η.set .acqRel a || η.set .sc a) = false) :
    matrix η "sw_prime" a b = false := swPrimeEmpty η a b no

theorem mo_cell (η : Env n) (a b : Fin n) : matrix η "mo" a b =
    (η.active a && η.active b && η.set .w a && η.set .w b && η.rel .co a b) := moCell η a b

theorem fr_cell (η : Env n) (a b : Fin n) : matrix η "fr" a b =
    (η.active a && η.active b && η.set .r a &&
      (((vertices n).any fun j => η.active j && η.rel .rf j a && matrix η "mo" j b) && decide (a ≠ b))) := frCell η a b

theorem rfstar_cell (η : Env n) (a b : Fin n) : matrix η "rfstar" a b =
    (η.active a && decide (a = b) || ((η.rel .rf).guard η.active).plus a b) := rfStarCell η a b

theorem rs_prime_cut (η : Env n) (a b : Fin n)
    (h : η.active b = false ∨ η.set .w b = false ∨ η.set .na b = true) :
    matrix η "rs_prime" a b = false := rsPrimeCut η a b h

theorem conflict_cell (η : Env n) (a b : Fin n) (ma : η.baseSet .m a = true) (mb : η.baseSet .m b = true) :
    matrix η "conflict" a b = (η.active a && η.active b && ((η.set .w a || η.set .w b) && η.rel .loc a b)) :=
  conflictCell η a b ma mb

theorem race_cell (η : Env n) (a b : Fin n) : matrix η "race" a b = (η.active a && η.active b &&
    (η.rel .ext a b && (((matrix η "conflict" a b && !matrix η "hb" a b) && !matrix η "hb" b a) &&
      !(η.set .a a && η.set .a b)))) := raceCell η a b

theorem rs_cell (η : Env n) (a b : Fin n) : matrix η "rs" a b =
    (η.active a && η.active b && (vertices n).any fun j =>
      η.active j && matrix η "rs_prime" a j && matrix η "rfstar" j b) := rsCell η a b

theorem eco_cell (η : Env n) (a b : Fin n) : matrix η "eco" a b =
    ((ecoBody η).eval η id).guard η.active a b := ecoCell η a b

theorem scb_cell (η : Env n) (a b : Fin n) : matrix η "scb" a b =
    ((scbBody η).eval η id).guard η.active a b := scbCell η a b

theorem sb_other_loc_cell (η : Env n) (a b : Fin n) : matrix η "sb_neq_loc" a b =
    (η.active a && η.active b && (matrix η "sb" a b && !η.rel .loc a b)) := sbOtherCell η a b

theorem hbf_eq_false (η : Env n) (a b : Fin n) (cut : η.active b = false ∨ η.set .sc b = false) :
    matrix η "hbf" a b = false := hbfEmpty η a b cut

theorem fhb_eq_false_of_inactive (η : Env n) (a b : Fin n) (inactive : η.active a = false) :
    matrix η "fhb" a b = false := fhbInactive η a b inactive

theorem fhb_eq_false (η : Env n) (a b : Fin n) (noSC : η.set .sc a = false) :
    matrix η "fhb" a b = false := fhbEmpty η a b noSC

/-- In the absence of active SC events no source PSC path can start: both
`[SC]` and `fhb` are empty at its first endpoint, and `psc_f` needs an SC fence. -/
theorem psc_eq_false (η : Env n) (noSC : ∀ a, η.active a = true → η.set .sc a = false)
    (a b : Fin n) : (matrix η "psc").guard η.active a b = false := pscEmpty η noSC a b

end Silmaril.Cerberus.Bmc.Cat.RC11
