module

public import Silmaril.Logic.Arithmetic.Buchi.Defs
public import Silmaril.Logic.Arithmetic.Institution.Defs
public import Silmaril.Project.Registry.Institution.Defs

silmaril institution logic.arithmetic.presburger := Silmaril.Logic.Arithmetic.Buchi.presburger
  (title := "Presburger arithmetic")

silmaril institution logic.arithmetic.buchi := Silmaril.Logic.Arithmetic.Buchi.buchi
  (title := "Büchi arithmetic (base 2)")

silmaril institution logic.arithmetic.standard_nat := Silmaril.Logic.Arithmetic.Institution.natInst
  (title := "Native first-order arithmetic over standard ℕ")
  (scope := "One arithmetic signature with standard ℕ as its designated model")

silmaril institution logic.arithmetic.full_standard_soa := Silmaril.Logic.Arithmetic.Institution.fullStandardInst
  (title := "Second-order arithmetic over the full standard model")
  (scope := "Closed two-sorted formulas over ℕ with all subsets of ℕ")
