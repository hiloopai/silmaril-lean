module

public import Silmaril.Computability.BusyBeaver.Notation
public import Silmaril.Computability.BusyBeaver.Beeping.Catalogue.Defs

@[expose] public section

/-!
# Cryptids in bbchallenge notation

The exact source strings and coverage matrix are documented in
`docs/projects/computability/bbchallenge-cryptids.md`. The ordinary notation starts in A on
a bi-infinite tape of zeros at cell zero.
-/

namespace Silmaril.Computability.BusyBeaver.Cryptids

/-- The literal spelling and its expected dimensions. Use `table` for the original cells
and `program` for BB attempted-halt execution. -/
structure Literal where
  states : Nat
  symbols : Nat
  source : String

def Literal.table (literal : Literal) : Except NotationError Table := Table.parse literal.source

def Literal.program (literal : Literal) : Except NotationError Program :=
  Program.parse literal.source

-- Cryptids at the Edge, in wiki order.
def bigfoot33 : Literal :=
  ⟨3, 3, "1RB2RA1LC_2LC1RB2RB_---2LA1LA"⟩

def bigfoot7 : Literal :=
  ⟨7, 2, "0RB1RB_1LC0RA_1RE1LF_1LF1RE_0RD1RD_1LG0LG_---1LB"⟩

def hydra : Literal :=
  ⟨2, 5, "1RB3RB---3LA1RA_2LA3RA4LB0LB0LA"⟩

def bonusCryptid : Literal :=
  ⟨2, 5, "1RB3RB---3LA1RA_2LA3RA4LB0LB1LB"⟩

def antihydra : Literal :=
  ⟨6, 2, "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"⟩

def lucysMoonlight : Literal :=
  ⟨6, 2, "1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA"⟩

def edge06 : Literal :=
  ⟨6, 2, "1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA"⟩

def edge07 : Literal :=
  ⟨6, 2, "1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC"⟩

def edge08 : Literal :=
  ⟨6, 2, "1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---"⟩

def edge09 : Literal :=
  ⟨6, 2, "1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB"⟩

def spaceNeedle : Literal :=
  ⟨6, 2, "1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD"⟩

def edge11 : Literal :=
  ⟨6, 2, "1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC"⟩

def edge12 : Literal :=
  ⟨6, 2, "1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF"⟩

def edge13 : Literal :=
  ⟨6, 2, "1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB"⟩

def edge14 : Literal :=
  ⟨6, 2, "1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA"⟩

def edge15 : Literal :=
  ⟨6, 2, "1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE"⟩

def edge16 : Literal :=
  ⟨6, 2, "1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA"⟩

def edge17 : Literal :=
  ⟨6, 2, "1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE"⟩

def edge18 : Literal :=
  ⟨6, 2, "1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE"⟩

def edge19 : Literal :=
  ⟨6, 2, "1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC"⟩

def edge20 : Literal :=
  ⟨6, 2, "1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE"⟩

def edge21 : Literal :=
  ⟨6, 2, "1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB"⟩

-- Chaotic machines listed below the Edge table.
def chaotic01 : Literal :=
  ⟨6, 2, "1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE"⟩

def chaotic02 : Literal :=
  ⟨6, 2, "1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE"⟩

def chaotic03 : Literal :=
  ⟨2, 5, "1RB---0RB0LA2RA_2LB2LA3RA4LB0LB"⟩

def chaotic04 : Literal :=
  ⟨2, 5, "1RB3LA1LA1RA3RA_2LB2RA---4RB1LB"⟩

def chaotic05 : Literal :=
  ⟨2, 5, "1RB3LA1LA1RA1RA_2LB2RA---4RB1LB"⟩

def chaotic06 : Literal :=
  ⟨2, 5, "1RB3LB---4LA1RB_2LA4LA4LB3RB1RA"⟩

-- Larger ordinary halting cryptids.
def strongErdos15 : Literal :=
  ⟨15, 2, "1RB1RO_0RC0RC_0RD1RJ_0LE1RC_0LF1LK_0LG1LE_0LH1LF_1RI0LL_0RB1LK_1RC0RA_0LI1LN_1RM---_0RI0RO_0LK1LK_1LM1RA"⟩

def strongErdos54 : Literal :=
  ⟨5, 4, "1RB3RA2RA1RB_0LC2RB1RA3RB_0LD1LC2LE3LC_3RE2RE---1RE_0RB1LE2LE3LE"⟩

def strongErdos14 : Literal :=
  ⟨14, 2, "1LB1RA_1LC1LB_0RD0RA_1LM0RE_1LF1RE_0LJ1LG_1RK0LH_1RI1LH_0LJ0RE_0RD1LJ_0LL1RK_1RN0LC_0LN---_0RK0LM"⟩

def sloane64 : Literal :=
  ⟨6, 4, "2RB2RB1RA3RA_0LC1RB3RB2RA_0LE1LD2LC3LC_0RB1LD2LD3LD_1RD2RD3RD0LF_1RE2RZ------"⟩

def ternaryVariant144 : Literal :=
  ⟨4, 4, "1RB2RA1RB3RA_0LC3RB2RB1RA_1RZ1LD2LC3LC_0RA1LD2LD3LD"⟩

def ternaryVariant215 : Literal :=
  ⟨15, 2, "1RB1LB_1LA1RN_0RE1RD_0RC1RC_0LH1RC_0LG1LH_---1LF_1LF0LL_0LJ1LK_0RD1LI_1LI0LL_1LM1LN_0LI0LI_0RO1LL_1LL0LO"⟩

def weakCollatz14 : Literal :=
  ⟨14, 2, "1LM0RB_1LC1RB_0LM0LD_1RE1LD_0RF0RB_0LN0LG_1LH1LG_0RK0RI_1RJ1RI_0LN1RF_0RL1RK_0RZ1LC_0RA1LM_1LM1LN"⟩

def weakCollatz103 : Literal :=
  ⟨10, 3, "2RG0RB---_1LC1RB2LC_0LI0LD2LD_1RE1LD1LF_2RC0RB---_0RJ2RG---_1RH1RG1RH_2LI1RC1RH_0RA1LI1LI_0LI1RJ1RZ"⟩

def fiveNPlusOne9 : Literal :=
  ⟨9, 2, "1RB0LC_1LC---_0RH1LD_1LE1LC_1RE1RF_0LG0LF_0LE1LA_0RE0RI_0LA1RI"⟩

def fiveNPlusOne83 : Literal :=
  ⟨8, 3, "2LD1LA2LC_2RF2LA1LD_1LB1LB2LD_2LB2LB1LE_1LC1LC2LE_0LG1RF2RF_---0LG1LH_---2LB1LE"⟩

def conwayAmusical8 : Literal :=
  ⟨8, 2, "1RB1LA_1RC1RE_1RD0RF_0LA1RC_1RC0RD_0LG0LB_0LH0LC_---0LF"⟩

def goldbach25 : Literal :=
  ⟨25, 2, "1RB1RD_1LC1RB_0RA1LC_0LQ1RE_0LF1RG_0LC1LF_0LF0LH_1LQ1LI_0RJ0LI_1RK0LJ_0RL0RS_1RL0RM_1RN1RM_0LO0LU_0LP1LO_1RH1LX_1LR1LQ_0RK0LT_1LR1RS_---1RC_1LV1LU_0LW0LJ_0RK0LW_1RY1LX_1RE1RY"⟩

def goldbach21 : Literal :=
  ⟨21, 2, "1LJ0RF_0RJ1RD_1RP1LC_---1RE_0LO1RG_1LQ1RF_0RH0LH_0LM1LU_1RB0LI_1RJ0RK_1RL1RK_0LM0LS_1LN1LM_1LO0LC_1LQ1LO_1RD1RP_0RA0LR_0RB1LR_1LT1LS_0LU0LI_0RB0LU"⟩

def goldbach19 : Literal :=
  ⟨19, 2, "1LK1LA_0RM0LB_---1RD_0RO0LE_1LS1LN_1RM0LF_1RG0RH_1RI1RH_0LA0LL_1LQ1RC_1RP1RJ_1LF1LL_0RG1LB_0LB0LN_0RE0RJ_0RR1RP_0RD0LK_0LJ1LE_1LI0LQ"⟩

def goldbach106 : Literal :=
  ⟨10, 6, "1RD3LB---------5RF_0RD2RC2LB3LB---5RD_0LE2LB2RC3RC2LB5LE_1LD1LI1RD3LB------_0RH1RE1LE4LE1RA1LI_---1RG------------_---1RA------------_---1RH------1RH1LI_1RF5LJ------------_0RF1LJ---------1LJ"⟩

def fermatPrime25 : Literal :=
  ⟨25, 2, "1LB---_1LC---_1LD---_1LE---_1LF---_1LG0LO_0LY0RM_0LF0LI_0LJ1LI_1RK1LJ_0LL0RM_0RG1LL_0RN1RM_1RH1RN_1LP1LO_1RY0LQ_0LR0LQ_0RS1RT_1RS1LY_1RT1RU_0RV0RH_0RV0RW_0LZ1LX_0LX1LY_1LT1LY"⟩

def oddMultiplyPerfect233 : Literal :=
  ⟨23, 3, "1RO0RB2RF_1LL1RB2RC_0RC0LD2LI_0LD1LD2LE_1RA1LE0RA_0RF1LG2LM_0LG1LG2LH_0RA1LH0RA_1LI---2LJ_1LK1LJ1LK_1LL1LK---_2RA1LS---_1LM---2LN_0RO1LN2RR_2LW0RP2LJ_1LQ1RP2RP_1RO1LQ2LQ_2LG1RR2RR_0RT0LS0LS_0RT1RT2RU_0LV0RU0RU_0LV---2LW_2LB1LW---"⟩

def oddPerfect24 : Literal :=
  ⟨24, 2, "1RO0LT_0RI0RC_0RD1RC_1RE1RD_0LG0LF_0LH1LF_0RE1LG_1RB1LH_0LK1RJ_1LS1RJ_0LL1LK_0LM1LL_1RN1LM_0RU0RO_0RP1RO_0RQ1RP_1RR1RQ_0LS0LK_0LA1LS_0RB1LT_0RV0RW_---1RX_1RX1RW_1LK1RX"⟩

def kurepa19 : Literal :=
  ⟨19, 2, "1LL1RJ_0RC1RB_0RD1RC_0LE0RB_1LF1LH_0LG1LF_1RD1LG_0LI1LH_0RJ1LF_0RK1LJ_1RA1RL_0LJ0RM_0RN1RM_1LO1RN_0LR0LP_0LQ1LP_1RL1LQ_---1LS_1LB1LS"⟩

def legendre21 : Literal :=
  ⟨21, 2, "1LK1LA_0RH1LN_0LL1RD_0LL1RE_0RR0LF_1RS1LN_1RB0LG_1RH0RI_1RJ1RI_0LA0LM_1LQ0LO_1RC1LL_1LG1LM_0RB0LN_1RP1LO_1RC1RP_0RE1RQ_1LS1RR_1LU0LT_0LC1LT_---0RR"⟩

def oppermann22 : Literal :=
  ⟨22, 2, "1RJ1RA_1RD1LB_0RI1LN_0LB1RE_0LB1RF_0RR0LG_0LE1LN_1RC0LH_1RI0RA_0LK0LM_1LL1LK_1LQ0LO_1LH1LM_0RC0LN_1RP1LO_1RD1RP_0RF1RQ_1LS1RR_0LV1LT_0RT0LU_0LD1LU_---1RF"⟩

def hydra9 : Literal :=
  ⟨9, 2, "0RB0LD_1LC0LI_1LD1LB_0LE0RG_1RF0RH_1RA---_0RD0LB_0RA---_0RF---"⟩

-- Beeping section, with signal conventions below.
def mother1RC : Literal :=
  ⟨5, 2, "1RB1LE_0LC0LB_0LD1LC_1RD1RA_1RC0LA"⟩
def weakErdos44 : Literal :=
  ⟨4, 4, "1RB3RA2RA1RB_0LC2RB1RA3RB_0RB1LC2LD3LC_0RB1LD2LD3LD"⟩

def weakErdos54 : Literal :=
  ⟨5, 4, "1RB3RA2RA1RB_0LC2RB1RA3RB_0LD1LC2LE3LC_0RE---------_0RB1LE2LE3LE"⟩

def fermatPrimes16 : Literal :=
  ⟨16, 2, "1LO1LA_0LI0LC_0LD1LC_1RE1LD_0LF0RG_0RE1LF_0RH1RG_1RB1RH_---0LJ_1LK1LJ_1RA0LL_0LM0LL_0RN1RO_1RN1LA_1RO1RP_0LA0RB"⟩

def twinPrimes18 : Literal :=
  ⟨18, 2, "1LB1RA_0LH0LC_0LD1LC_1RE1LD_0LF0RG_0RE1LF_0RA1RG_1RP1LI_1RL1LJ_1RP1LK_1RL1LK_0RM1RL_---0RN_0LB1RO_0LB1RO_1LQ1RP_1RR1LQ_---0RM"⟩

def collatz17 : Literal :=
  ⟨17, 2, "1RL0RB_1LC1RB_0LK0LD_1RE1LD_0RF0RB_0LG0LG_1LH1LG_0RA0RI_1RJ1RI_1RF1RF_0RA1LK_0LM0LM_0LN1LM_1RO1LN_0RA0RP_0RQ1RP_1RL1RQ"⟩

-- The original Mother and the other children from the linked family page.
def motherTemplate : Literal :=
  ⟨5, 2, "1RB1LE_0LC0LB_0LD1LC_1RD1RA_---0LA"⟩

def mother1LC : Literal :=
  ⟨5, 2, "1RB1LE_0LC0LB_0LD1LC_1RD1RA_1LC0LA"⟩

def mother1LA : Literal :=
  ⟨5, 2, "1RB1LE_0LC0LB_0LD1LC_1RD1RA_1LA0LA"⟩

def mother0LC : Literal :=
  ⟨5, 2, "1RB1LE_0LC0LB_0LD1LC_1RD1RA_0LC0LA"⟩

def mother0RC : Literal :=
  ⟨5, 2, "1RB1LE_0LC0LB_0LD1LC_1RD1RA_0RC0LA"⟩

def mother0LD : Literal :=
  ⟨5, 2, "1RB1LE_0LC0LB_0LD1LC_1RD1RA_0LD0LA"⟩

def mother1RD : Literal :=
  ⟨5, 2, "1RB1LE_0LC0LB_0LD1LC_1RD1RA_1RD0LA"⟩

def mother0RD : Literal :=
  ⟨5, 2, "1RB1LE_0LC0LB_0LD1LC_1RD1RA_0RD0LA"⟩

/-- The 24 alternate tables in the wiki's linked Hydra attachment. The terminal cell
of each is spelled `1RZ`. -/
def hydra9Variants : List Literal :=
  let source := include_str "../../../../data/busy-beaver/cryptids/hydra9-variants.txt"
  (source.trimAscii.toString.splitOn "\n").map fun row => ⟨9, 2, row⟩

/-- Observe the target state on the transition that enters it. Time zero is silent. -/
def beepOnEntry {Q Γ : Type} [Inhabited Γ] [DecidableEq Q]
    (m : BeepingMachine Q Γ) (start : Config Q Γ) : Nat → Bool
  | 0 => false
  | n + 1 => (m.machine.runFrom (n + 1) start).any fun c => decide (c.state = m.beepState)

/-- A beep on the defined transition out of the indicated (state, read symbol) cell. -/
def beepOnCell {Q Γ : Type} [Inhabited Γ] [DecidableEq Q] [DecidableEq Γ]
    (m : Machine Q Γ) (start : Config Q Γ) (q : Q) (a : Γ) : Nat → Bool
  | 0 => false
  | n + 1 => (m.runFrom n start).any fun c =>
      c.state == q && c.tape.head == a && (m.step c).isSome

/-- A designated transition in ordinary bbchallenge notation. -/
def transitionTrace (source : String) (q a : Nat) :
    Option BeepingCatalogue.Point :=
  match (Program.parse source).toOption with
  | none => none
  | some p =>
    if hq : q < p.maxState + 1 then
      if ha : a < p.maxSymbol + 1 then
        let trace := beepOnCell p.machine Machine.initial ⟨q, hq⟩ ⟨a, ha⟩
        some ⟨⟨Unit, fun _ => trace, fun _ => rfl⟩, ()⟩
      else none
    else none

/-- A designated state of a parsed short table. The trace convention is supplied separately. -/
def Literal.beeper (literal : Literal) (state : Nat) :
    Option ((p : Program) × BeepingMachine (Fin (p.maxState + 1)) (Fin (p.maxSymbol + 1))) := do
  let p ← literal.program.toOption
  if h : state < p.maxState + 1 then
    return ⟨p, ⟨p.machine, ⟨state, h⟩⟩⟩
  else none

/-- The exact 17-state table with the author's state-O exit convention. -/
def collatzBeeper := collatz17.beeper 14

/-- State D. Use entry observation for the wiki's general BBB convention. -/
def weakErdosState := weakErdos54.beeper 3

/-- State P. -/
def fermatPrimesBeeper := fermatPrimes16.beeper 15

def weakErdosTransition : Option BeepingCatalogue.Point :=
  transitionTrace weakErdos44.source 2 0

def twinPrimesReamsTransition : Option BeepingCatalogue.Point :=
  transitionTrace twinPrimes18.source 13 0

end Silmaril.Computability.BusyBeaver.Cryptids
