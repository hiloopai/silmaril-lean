module

import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Uflia.Examples

open Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample

/-- info: 'Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample.entails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entails

/-- info: 'Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample.missingReceipt_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms missingReceipt_unknown
