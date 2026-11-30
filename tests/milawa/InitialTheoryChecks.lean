module

import Silmaril.Logic.Milawa.InitialTheory.Thms
import Silmaril.Logic.Milawa.Thms

open Silmaril.Milawa

#print axioms InitialTheory.context_valid
#print axioms InitialTheory.base_compatible
#print axioms InitialTheory.ordinal_compatible

example (fallback : Interpretation) : WellFounded (InitialTheory.interpretation fallback).ordinalLt :=
  (InitialTheory.ordinal_compatible fallback).wellFounded
