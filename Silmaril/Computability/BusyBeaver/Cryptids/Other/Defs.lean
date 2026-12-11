module

@[expose] public section

/-!
# Cryptids in other models of computation

The source strings use the wiki's model-specific syntax. FRACTRAN literals
store the ordered numerator and denominator pairs. Model conventions and
sources are given in `docs/projects/computability/bbchallenge-cryptids.md`.
-/

namespace Silmaril.Computability.BusyBeaver.Cryptids

def bitChanger23 : String :=
  "}}}<[}<}[}<<<]}}<[<<]}}]*"

def boolfuck24 : String :=
  "*>*>*[>[*<<]*>*[<<]*>*>]"

def counterScript23 : String :=
  "A++; B++; while B {while A {A--; C++; E++; while D {D--; E--;} while E {C++; D++; E--;}} C>>A; D>>B*3; B--;}"

def pebble12 : String :=
  "00_00_00_40_10_00_00_08_41_11_00_a1"

def postTag11 : String :=
  "11111_20_1"

def patroclus : String :=
  "0+B_1-FC_2-GD_0-EF_1+C_2+A_2-EH_1-B*"

def achilles : String :=
  "0+B_1+C_2-AD_1-EH_2+F_1-DG_0-EB_2-C*"

def registerHydra : String :=
  "0-BF_1+C_1+D_0-EH_1+A_2+G_2+I_2-I*_0+J_1-IA"

def registerFiveNPlusOne : String :=
  "0+B_0+C_0+D_0+E_1-IF_1+G_0-HE_0-FJ_0+A_1-KL_0+J_0-H*"

def registerStrongErdos : String :=
  "4+B_4+C_0+D_0+E_2-CF_0-GI_2+H_1+F_1-JN_1-KN_1-LM_3+I_0+N_3-OQ_1+P_3-OI_0-RS_0-RE_4-E*"

def fenrir : List (Nat × Nat) :=
  [(1, 15), (27, 77), (49, 3), (10, 49), (33, 2)]

def frankenstein : List (Nat × Nat) :=
  [(1, 12), (9, 10), (14, 3), (121, 2), (5, 7), (3, 11)]

def fractranAntihydra : List (Nat × Nat) :=
  [(9, 10), (1, 6), (1331, 2), (14, 3), (5, 7), (3, 11)]

def fractranHydra : List (Nat × Nat) :=
  [(363, 14), (125, 2), (22, 21), (1, 3), (7, 11), (14, 5)]

def fractranBmo1 : List (Nat × Nat) :=
  [(153, 55), (2, 11), (26, 35), (3, 7), (11, 17), (7, 13), (25, 6), (55, 2), (14, 3)]

def fractran48 : List (Nat × Nat) :=
  [(77, 2), (2, 99), (17, 33), (13, 11), (285, 119), (17, 19), (1375, 51), (1, 17), (3, 5), (243, 7), (10, 13)]

def fenrir2 : List (Nat × Nat) :=
  [(1, 15), (49, 3), (27, 77), (10, 49), (33, 2)]

def fenrir3 : List (Nat × Nat) :=
  [(27, 35), (1, 33), (25, 3), (22, 25), (21, 2)]

/-- The eleven size-23 Hydra-like entries, in wiki order. The same table also
displays the size-22 Fenrir for comparison. -/
def fractranHydraLike : List (List (Nat × Nat)) := [
  [(1, 135), (25, 21), (33, 5), (2, 3), (7, 11), (5, 2)],
  [(1, 15), (49, 3), (81, 77), (10, 49), (33, 2)],
  [(1, 18), (4, 15), (21, 2), (121, 3), (5, 7), (2, 11)],
  [(1, 54), (4, 15), (21, 2), (11, 3), (5, 7), (3, 11)],
  [(14, 15), (1, 12), (11, 3), (63, 2), (5, 7), (2, 11)],
  [(14, 15), (1, 6), (121, 3), (63, 2), (5, 7), (2, 11)],
  [(2, 15), (1, 12), (441, 2), (11, 3), (5, 7), (2, 11)],
  [(2, 15), (1, 6), (441, 2), (121, 3), (5, 7), (2, 11)],
  [(4, 15), (1, 18), (63, 2), (11, 3), (5, 7), (2, 11)],
  [(4, 15), (1, 24), (21, 2), (11, 3), (5, 7), (3, 11)],
  [(4, 15), (1, 6), (21, 2), (1331, 3), (5, 7), (2, 11)]
]

end Silmaril.Computability.BusyBeaver.Cryptids
