module

public import Silmaril.Machine.BNIL.Defs

/-! The short decoder footprints. Preserve the input's unvisited block
contents and pin their labels, so block lookup on every short path reduces
even with arbitrary code in longer paths. -/

@[expose] public section

namespace Silmaril.Machine.BNIL.Agreement

def otherBlock (f : Function) (i label : Nat) : Block :=
  {f.blocks[i]! with label}

def getLL (f : Function) : Function :=
  { params := [0, 1, 2], locals := 17, blocks := #[
    { label := 0,
      body := [
        .load 3 1 .little (.var 64 0),
        .assign 4 (.cast .zext 64 (.cast .trunc 64 (.cast .sext 64 (.var 8 3)))),
        .assign 5 (.cast .zext 64 (.cast .trunc 64 (.var 64 1)))],
      term := .condBr (.binary .sge (.var 8 4) (.literal 8 0)) 3 5 },
    { label := 3,
      body := [
        .assign 6 (.cast .zext 64 (.cast .trunc 32 (.literal 32 1)))],
      term := .br 8 },
    { label := 5,
      body := [
        .load 7 1 .little (.binary .add (.var 64 0) (.literal 64 1)),
        .assign 6 (.cast .zext 64 (.cast .trunc 32 (.cast .sext 32 (.var 8 7)))),
        .assign 4 (.cast .zext 64 (.cast .trunc 32 (.cast .zext 32 (.var 8 4))))],
      term := .condBr (.binary .sge (.var 8 6) (.literal 8 0)) 11 18 },
    { label := 8,
      body := [
        .store 8 .little (.var 64 5) (.var 64 4),
        .assign 4 (.cast .zext 64 (.cast .trunc 32 (.var 32 6)))],
      term := .ret (.var 32 4) },
    { label := 11,
      body := [
        .assign 4 (.cast .zext 64 (.cast .trunc 32
          (.binary .shl (.var 32 4) (.literal 8 7)))),
        .assign 4 (.cast .zext 64 (.cast .trunc 32
          (.binary .and (.var 32 4) (.literal 32 16256)))),
        .assign 4 (.cast .zext 64 (.cast .trunc 32
          (.binary .or (.var 32 4) (.var 32 6)))),
        .assign 6 (.cast .zext 64 (.cast .trunc 32 (.literal 32 2))),
        .store 8 .little (.var 64 5) (.var 64 4),
        .assign 4 (.cast .zext 64 (.cast .trunc 32 (.var 32 6)))],
      term := .ret (.var 32 4) },
    otherBlock f 5 18,
    otherBlock f 6 24,
    otherBlock f 7 31,
    otherBlock f 8 38,
    otherBlock f 9 43,
    otherBlock f 10 51,
    otherBlock f 11 59,
    otherBlock f 12 67,
    otherBlock f 13 75,
    otherBlock f 14 80,
    otherBlock f 15 89,
    otherBlock f 16 95,
    otherBlock f 17 103] }

def getML (f : Function) : Function :=
  { params := [0, 1, 2], locals := 117, blocks := #[
    { label := 0,
      body := [
        .load 4 1 .little (.var 64 0),
        .assign 3 (.cast .sext 64 (.var 8 4)),
        .assign 5 (.var 64 1)],
      term := .condBr (.binary .sge (.var 8 3) (.literal 8 0)) 3 5 },
    { label := 3,
      body := [
        .assign 6 (.literal 32 1)],
      term := .br 8 },
    { label := 5,
      body := [
        .load 8 1 .little (.binary .add (.var 64 0) (.literal 64 1)),
        .assign 7 (.cast .sext 32 (.var 8 8)),
        .assign 9 (.cast .zext 32 (.var 8 3))],
      term := .condBr (.binary .sge (.var 8 7) (.literal 8 0)) 16 22 },
    { label := 8,
      phis := [
        { dst := 10, incoming :=
            [(107, 11), (28, 12), (3, 3), (42, 13), (55, 14), (71, 15), (84, 16), (99, 17)] },
        { dst := 18, incoming :=
            [(107, 19), (28, 20), (3, 6), (42, 21), (55, 22), (71, 23), (84, 24), (99, 25)] },
        { dst := 26, incoming :=
            [(107, 27), (28, 28), (3, 1), (42, 29), (55, 30), (71, 31), (84, 32), (99, 33)] },
        { dst := 34, incoming :=
            [(107, 35), (28, 36), (3, 37), (42, 38), (55, 39), (71, 40), (84, 41), (99, 42)] },
        { dst := 43, incoming :=
            [(107, 44), (28, 45), (3, 45), (42, 45), (55, 46), (71, 47), (84, 48), (99, 44)] }],
      body := [
        .store 8 .little (.var 64 5) (.var 64 10),
        .assign 49 (.cast .zext 64 (.var 32 18))],
      term := .ret (.var 64 49) },
    { label := 16,
      body := [
        .assign 50 (.binary .shl (.var 32 9) (.literal 8 7)),
        .assign 51 (.binary .and (.var 32 50) (.literal 32 16256)),
        .assign 52 (.cast .zext 64 (.binary .or (.var 32 51) (.var 32 7))),
        .store 8 .little (.var 64 5) (.var 64 52),
        .assign 53 (.literal 64 2)],
      term := .ret (.literal 64 2) },
    otherBlock f 5 22,
    otherBlock f 6 28,
    otherBlock f 7 35,
    otherBlock f 8 42,
    otherBlock f 9 47,
    otherBlock f 10 55,
    otherBlock f 11 63,
    otherBlock f 12 71,
    otherBlock f 13 79,
    otherBlock f 14 84,
    otherBlock f 15 93,
    otherBlock f 16 99,
    otherBlock f 17 107] }

def getHL (f : Function) : Function :=
  { params := [0, 1, 2], locals := 78, blocks := #[
    { label := 0,
      body := [
        .load 4 1 .little (.var 64 0),
        .assign 3 (.cast .sext 64 (.var 8 4))],
      term := .condBr (.binary .sge (.var 8 3) (.literal 8 0)) 3 4 },
    { label := 3,
      body := [
        .assign 5 (.literal 32 1)],
      term := .br 43 },
    { label := 4,
      body := [
        .load 7 1 .little (.binary .add (.var 64 0) (.literal 64 1)),
        .assign 6 (.cast .sext 32 (.var 8 7)),
        .assign 8 (.cast .zext 32 (.var 8 3))],
      term := .condBr (.binary .sge (.var 8 6) (.literal 8 0)) 7 9 },
    { label := 7,
      body := [
        .store 8 .little (.var 64 1)
          (.binary .or
            (.binary .and (.cast .zext 64 (.binary .shl (.var 32 8) (.literal 8 7))) (.literal 64 16256))
            (.cast .zext 64 (.var 32 6)))],
      term := .ret (.literal 64 2) },
    otherBlock f 4 9,
    otherBlock f 5 12,
    otherBlock f 6 14,
    otherBlock f 7 17,
    otherBlock f 8 19,
    otherBlock f 9 22,
    otherBlock f 10 24,
    otherBlock f 11 28,
    otherBlock f 12 30,
    otherBlock f 13 33,
    otherBlock f 14 35,
    otherBlock f 15 39,
    otherBlock f 16 41,
    { label := 43,
      phis := [
        { dst := 44, incoming :=
            [(12, 8), (17, 8), (22, 8), (28, 8), (3, 45), (33, 8), (39, 8), (41, 8)] },
        { dst := 46, incoming :=
            [(12, 11), (17, 11), (22, 11), (28, 11), (3, 47), (33, 11), (39, 11), (41, 11)] },
        { dst := 48, incoming :=
            [(12, 49), (17, 49), (22, 49), (28, 26), (3, 49), (33, 26), (39, 26), (41, 26)] },
        { dst := 50, incoming :=
            [(12, 12), (17, 18), (22, 23), (28, 29), (3, 3), (33, 34), (39, 40), (41, 41)] },
        { dst := 51, incoming :=
            [(12, 6), (17, 6), (22, 6), (28, 6), (3, 52), (33, 6), (39, 6), (41, 6)] },
        { dst := 53, incoming :=
            [(12, 54), (17, 14), (22, 14), (28, 14), (3, 54), (33, 14), (39, 14), (41, 14)] },
        { dst := 55, incoming :=
            [(12, 13), (17, 17), (22, 22), (28, 28), (3, 5), (33, 33), (39, 39), (41, 43)] },
        { dst := 56, incoming :=
            [(12, 57), (17, 57), (22, 21), (28, 21), (3, 57), (33, 21), (39, 21), (41, 21)] },
        { dst := 58, incoming :=
            [(12, 59), (17, 59), (22, 59), (28, 59), (3, 59), (33, 32), (39, 32), (41, 32)] },
        { dst := 60, incoming :=
            [(12, 61), (17, 61), (22, 61), (28, 61), (3, 61), (33, 61), (39, 37), (41, 37)] },
        { dst := 62, incoming :=
            [(12, 9), (17, 9), (22, 9), (28, 9), (3, 63), (33, 9), (39, 9), (41, 9)] },
        { dst := 64, incoming :=
            [(12, 65), (17, 16), (22, 16), (28, 16), (3, 65), (33, 16), (39, 16), (41, 16)] },
        { dst := 66, incoming :=
            [(12, 67), (17, 67), (22, 67), (28, 27), (3, 67), (33, 27), (39, 27), (41, 27)] },
        { dst := 68, incoming :=
            [(12, 69), (17, 69), (22, 69), (28, 69), (3, 69), (33, 69), (39, 38), (41, 38)] },
        { dst := 70, incoming :=
            [(12, 71), (17, 71), (22, 19), (28, 19), (3, 71), (33, 19), (39, 19), (41, 19)] },
        { dst := 72, incoming :=
            [(12, 73), (17, 73), (22, 73), (28, 24), (3, 73), (33, 24), (39, 24), (41, 24)] },
        { dst := 74, incoming :=
            [(12, 75), (17, 75), (22, 75), (28, 75), (3, 75), (33, 30), (39, 30), (41, 30)] },
        { dst := 76, incoming :=
            [(12, 77), (17, 77), (22, 77), (28, 77), (3, 77), (33, 77), (39, 35), (41, 35)] }],
      body := [
        .store 8 .little (.var 64 1) (.var 64 50)],
      term := .ret (.cast .zext 64 (.var 32 55)) }] }

/-- The indicated slot is present and agrees with the decoder template
on the complete blocks used by the one- and two-byte paths. -/
abbrev Decoder (p : Program) (shape : Function → Function) : Prop :=
  p.functions[2]? = some (shape p.functions[2]!)

end Silmaril.Machine.BNIL.Agreement
