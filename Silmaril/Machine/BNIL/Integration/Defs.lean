module

public import Silmaril.Machine.BNIL.Ninja.Defs

/-! Exact decoded source routines at the two ABI slots. These include all
original names, scalar widths, phis, register writes and return forms. -/

@[expose] public section

namespace Silmaril.Machine.BNIL.Integration

open Ninja

def putLL : Routine :=
  { params := [0, 1, 2],
    names := #["rdi", "rsi", "rsp", "rax"],
    blocks := #[
      { label := 0, phis := [], body := [],
        exit := .branch (.binary .ule (.read 64 1) (.literal 64 127)) 1 4 },
      { label := 1, phis := [],
        body := [
          .store 1 (.read 64 0) (.read 8 1),
          .setReg 3 4 (.literal 32 1)],
        exit := .retPop 3 },
      { label := 4, phis := [], body := [],
        exit := .branch (.binary .ule (.read 64 1) (.literal 64 16383)) 5 13 },
      { label := 5, phis := [],
        body := [
          .setReg 3 8 (.read 64 1),
          .setReg 1 4 (.binary .and (.read 32 1) (.literal 32 127)),
          .setReg 3 8 (.binary .lshr (.read 64 3) (.literal 8 7)),
          .store 1 (.binary .add (.read 64 0) (.literal 64 1)) (.read 8 1),
          .setReg 3 4 (.binary .or (.read 32 3) (.literal 32 0xffffffffffffff80)),
          .store 1 (.read 64 0) (.read 8 3),
          .setReg 3 4 (.literal 32 2)],
        exit := .retPop 3 },
      { label := 13, phis := [], body := [],
        exit := .tail 1 [.read 64 0, .read 64 1, .read 64 2] }] }

def putML : Routine :=
  { params := [0, 1, 2],
    names := #["1729382257020370944#0",
              "1729382257019322368#0",
              "rsp",
              "1729382257013030971#1",
              "1729382257013030936#2",
              "1729382257019322395#1",
              "1729382257013030942#3",
              "1729382257013030950#4",
              "1729382257013030955#5"],
    blocks := #[
      { label := 0, phis := [], body := [],
        exit := .branch (.binary .ule (.read 64 1) (.literal 64 127)) 1 4 },
      { label := 1, phis := [],
        body := [
          .store 1 (.read 64 0) (.read 8 1),
          .set 3 (.literal 64 1)],
        exit := .ret (.literal 64 1) },
      { label := 4, phis := [], body := [],
        exit := .branch (.binary .ule (.read 64 1) (.literal 64 16383)) 5 13 },
      { label := 5, phis := [],
        body := [
          .set 4 (.read 64 1),
          .set 5 (.binary .and (.read 8 1) (.literal 8 127)),
          .set 6 (.cast .trunc 8 (.binary .lshr (.read 64 4) (.literal 8 7))),
          .store 1 (.binary .add (.read 64 0) (.literal 64 1)) (.read 8 5),
          .set 7 (.binary .or (.read 8 6) (.literal 8 128)),
          .store 1 (.read 64 0) (.read 8 7),
          .set 8 (.literal 64 2)],
        exit := .ret (.literal 64 2) },
      { label := 13, phis := [], body := [],
        exit := .tail 1 [.read 64 0, .read 64 1, .read 64 2] }] }

def putHL : Routine :=
  { params := [0, 1, 2],
    names := #["1729382257020370944#0",
              "1729382257019322368#0",
              "rsp"],
    blocks := #[
      { label := 0, phis := [], body := [],
        exit := .branch (.binary .ule (.read 64 1) (.literal 64 127)) 1 3 },
      { label := 1, phis := [],
        body := [
          .store 1 (.read 64 0) (.read 8 1)],
        exit := .ret (.literal 64 1) },
      { label := 3, phis := [], body := [],
        exit := .branch (.binary .ugt (.read 64 1) (.literal 64 16383)) 4 5 },
      { label := 4, phis := [], body := [],
        exit := .tail 1 [.read 64 0, .read 64 1, .read 64 2] },
      { label := 5, phis := [],
        body := [
          .store 1 (.binary .add (.read 64 0) (.literal 64 1))
            (.binary .and (.read 8 1) (.literal 8 127)),
          .store 1 (.read 64 0)
            (.binary .or (.cast .trunc 8 (.binary .lshr (.read 64 1) (.literal 8 7))) (.literal 8 128))],
        exit := .ret (.literal 64 2) }] }

def lengthLL : Routine :=
  { params := [0, 1],
    names := #["rdi", "rsp", "cond:0", "rax"],
    blocks := #[
      { label := 0, phis := [],
        body := [
          .setReg 0 8 (.binary .lshr (.read 64 0) (.literal 8 7)),
          .set 2 (.binary .eq (.read 64 0) (.literal 64 0)),
          .setReg 3 4 (.literal 32 1)],
        exit := .branch (.read 1 2) 4 5 },
      { label := 4, phis := [], body := [],
        exit := .retPop 3 },
      { label := 5, phis := [], body := [],
        exit := .jump 6 },
      { label := 6, phis := [],
        body := [
          .setReg 3 4 (.binary .add (.read 32 3) (.literal 32 1)),
          .setReg 0 8 (.binary .lshr (.read 64 0) (.literal 8 7))],
        exit := .branch (.binary .ne (.read 64 0) (.literal 64 0)) 6 9 },
      { label := 9, phis := [], body := [],
        exit := .retPop 3 }] }

def lengthML : Routine :=
  { params := [0, 1],
    names := #["1729382257020370944#0",
              "rsp",
              "1729382257020370960#1",
              "2884555561331326976#1",
              "1729382257013030916#1",
              "1729382257013030916#2",
              "1729382257013030916#3",
              "1729382257020370960#2",
              "1729382257020370960#3"],
    blocks := #[
      { label := 0, phis := [],
        body := [
          .set 2 (.binary .lshr (.read 64 0) (.literal 8 7)),
          .set 3 (.binary .eq (.read 64 2) (.literal 64 0)),
          .set 4 (.literal 32 1)],
        exit := .branch (.read 1 3) 4 5 },
      { label := 4, phis := [], body := [],
        exit := .ret (.literal 64 1) },
      { label := 5, phis := [], body := [],
        exit := .jump 6 },
      { label := 6,
        phis := [{ dst := 5, incoming := [(11, 6), (5, 4)] },
                 { dst := 7, incoming := [(11, 8), (5, 2)] }],
        body := [
          .set 6 (.binary .add (.read 32 5) (.literal 32 1)),
          .set 8 (.binary .lshr (.read 64 7) (.literal 8 7))],
        exit := .branch (.binary .ne (.read 64 8) (.literal 64 0)) 11 12 },
      { label := 11, phis := [], body := [],
        exit := .jump 6 },
      { label := 12, phis := [], body := [],
        exit := .ret (.read 32 6) }] }

def lengthHL : Routine :=
  { params := [0, 1],
    names := #["1729382257020370944#0",
              "rsp",
              "1729382257020370960#1",
              "1729382257013030916#1",
              "1729382257013030916#2",
              "1729382257013030916#3",
              "1729382257020370960#2",
              "1729382257020370960#3"],
    blocks := #[
      { label := 0, phis := [],
        body := [
          .set 2 (.binary .lshr (.read 64 0) (.literal 8 7)),
          .set 3 (.literal 32 1)],
        exit := .branch (.binary .eq (.read 64 2) (.literal 64 0)) 3 4 },
      { label := 3, phis := [], body := [],
        exit := .ret (.literal 64 1) },
      { label := 4,
        phis := [{ dst := 4, incoming := [(0, 3), (8, 5)] },
                 { dst := 6, incoming := [(0, 2), (8, 7)] }],
        body := [
          .set 5 (.binary .add (.read 32 4) (.literal 32 1)),
          .set 7 (.binary .lshr (.read 64 6) (.literal 8 7))],
        exit := .jump 8 },
      { label := 8, phis := [], body := [],
        exit := .branch (.binary .ne (.read 64 7) (.literal 64 0)) 4 9 },
      { label := 9, phis := [], body := [],
        exit := .ret (.read 32 5) }] }

/-- Only the decoded length slot is constrained. -/
abbrev LengthLinked (ll ml hl : Lift) : Prop :=
  ll.functions[3]? = some lengthLL ∧ ml.functions[3]? = some lengthML ∧
    hl.functions[3]? = some lengthHL

/-- Slot zero includes the tail exit, though short puts never take it. -/
abbrev PutLinked (ll ml hl : Lift) : Prop :=
  ll.functions[0]? = some putLL ∧ ml.functions[0]? = some putML ∧
    hl.functions[0]? = some putHL

/-- Each of two relations has exactly the indicated outcome. In particular,
taking `r = expected` supplies executions on both sides. -/
def ExactPair {α : Type} (a b : α → Prop) (expected : α) : Prop :=
  ∀ r, (a r ↔ r = expected) ∧ (b r ↔ r = expected)

end Silmaril.Machine.BNIL.Integration
