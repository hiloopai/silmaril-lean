module

public import Silmaril.Logic.Arithmetic.Buchi.Thms
public import Silmaril.Logic.Arithmetic.Institution.Thms
public import Silmaril.LogicGraph.Nodes.Logic.Arithmetic.Defs

silmaril comorphism logic.arithmetic.presburger_to_buchi := Silmaril.Logic.Arithmetic.Buchi.presburgerToBuchi
  (title := "Presburger inclusion into Büchi arithmetic")
  (facts := [Silmaril.Logic.Arithmetic.Buchi.presburgerToBuchi_modelExpansive])

silmaril comorphism logic.arithmetic.presburger_to_standard_nat := Silmaril.Logic.Arithmetic.Institution.presburgerToNat
  (title := "Interpret additive UFOL formulas in native arithmetic")
  (facts := [Silmaril.Logic.Arithmetic.Institution.presburgerToNat_modelExpansive])

silmaril comorphism logic.arithmetic.standard_nat_to_full_standard_soa := Silmaril.Logic.Arithmetic.Institution.natToFullStandard
  (title := "Translate native arithmetic to full standard second-order arithmetic")
  (facts := [Silmaril.Logic.Arithmetic.Institution.natToFullStandard_modelExpansive])
