module

public import Silmaril.Machine.BNIL.Defs

/-! Function projections of the pinned varint import. The agreement harness checks
every field against the corresponding slot of the full, validated tier. -/

@[expose] public section

namespace Silmaril.Machine.BNIL.Agreement

def lengthLL : Function :=
  { params := [0, 1], locals := 4, blocks := #[
    { label := 0,
      body := [
        .assign 0 (.cast .zext 64 (.cast .trunc 64
          (.binary .lshr (.var 64 0) (.literal 8 7)))),
        .assign 2 (.binary .eq (.var 64 0) (.literal 64 0)),
        .assign 3 (.cast .zext 64 (.cast .trunc 32 (.literal 32 1)))],
      term := .condBr (.var 1 2) 4 5 },
    { label := 4, body := [], term := .ret (.var 32 3) },
    { label := 5, body := [], term := .br 6 },
    { label := 6,
      body := [
        .assign 3 (.cast .zext 64 (.cast .trunc 32
          (.binary .add (.var 32 3) (.literal 32 1)))),
        .assign 0 (.cast .zext 64 (.cast .trunc 64
          (.binary .lshr (.var 64 0) (.literal 8 7))))],
      term := .condBr (.binary .ne (.var 64 0) (.literal 64 0)) 6 9 },
    { label := 9, body := [], term := .ret (.var 32 3) }] }

def lengthML : Function :=
  { params := [0, 1], locals := 9, blocks := #[
    { label := 0,
      body := [
        .assign 2 (.binary .lshr (.var 64 0) (.literal 8 7)),
        .assign 3 (.binary .eq (.var 64 2) (.literal 64 0)),
        .assign 4 (.literal 32 1)],
      term := .condBr (.var 1 3) 4 5 },
    { label := 4, body := [], term := .ret (.literal 64 1) },
    { label := 5, body := [], term := .br 6 },
    { label := 6,
      phis := [{ dst := 5, incoming := [(11, 6), (5, 4)] }, { dst := 7, incoming := [(11, 8), (5, 2)] }],
      body := [
        .assign 6 (.binary .add (.var 32 5) (.literal 32 1)),
        .assign 8 (.binary .lshr (.var 64 7) (.literal 8 7))],
      term := .condBr (.binary .ne (.var 64 8) (.literal 64 0)) 11 12 },
    { label := 11, body := [], term := .br 6 },
    { label := 12, body := [], term := .ret (.var 32 6) }] }

def lengthHL : Function :=
  { params := [0, 1], locals := 8, blocks := #[
    { label := 0,
      body := [
        .assign 2 (.binary .lshr (.var 64 0) (.literal 8 7)),
        .assign 3 (.literal 32 1)],
      term := .condBr (.binary .eq (.var 64 2) (.literal 64 0)) 3 4 },
    { label := 3, body := [], term := .ret (.literal 64 1) },
    { label := 4,
      phis := [{ dst := 4, incoming := [(0, 3), (8, 5)] }, { dst := 6, incoming := [(0, 2), (8, 7)] }],
      body := [
        .assign 5 (.binary .add (.var 32 4) (.literal 32 1)),
        .assign 7 (.binary .lshr (.var 64 6) (.literal 8 7))],
      term := .br 8 },
    { label := 8, body := [],
      term := .condBr (.binary .ne (.var 64 7) (.literal 64 0)) 4 9 },
    { label := 9, body := [], term := .ret (.var 32 5) }] }

def putLL : Function :=
  { params := [0, 1, 2], locals := 4, blocks := #[
    { label := 0, body := [],
      term := .condBr (.binary .ule (.var 64 1) (.literal 64 127)) 1 4 },
    { label := 1,
      body := [
        .store 1 .little (.var 64 0) (.var 8 1),
        .assign 3 (.cast .zext 64 (.cast .trunc 32 (.literal 32 1)))],
      term := .ret (.var 32 3) },
    { label := 4, body := [],
      term := .condBr (.binary .ule (.var 64 1) (.literal 64 16383)) 5 13 },
    { label := 5,
      body := [
        .assign 3 (.cast .zext 64 (.cast .trunc 64 (.var 64 1))),
        .assign 1 (.cast .zext 64 (.cast .trunc 32
          (.binary .and (.var 32 1) (.literal 32 127)))),
        .assign 3 (.cast .zext 64 (.cast .trunc 64
          (.binary .lshr (.var 64 3) (.literal 8 7)))),
        .store 1 .little (.binary .add (.var 64 0) (.literal 64 1)) (.var 8 1),
        .assign 3 (.cast .zext 64 (.cast .trunc 32
          (.binary .or (.var 32 3) (.literal 32 0xffffffffffffff80)))),
        .store 1 .little (.var 64 0) (.var 8 3),
        .assign 3 (.cast .zext 64 (.cast .trunc 32 (.literal 32 2)))],
      term := .ret (.var 32 3) },
    { label := 13, body := [], term := .tailCall 1 [.var 64 0, .var 64 1, .var 64 2] }] }

def putML : Function :=
  { params := [0, 1, 2], locals := 9, blocks := #[
    { label := 0, body := [],
      term := .condBr (.binary .ule (.var 64 1) (.literal 64 127)) 1 4 },
    { label := 1,
      body := [
        .store 1 .little (.var 64 0) (.var 8 1),
        .assign 3 (.literal 64 1)],
      term := .ret (.literal 64 1) },
    { label := 4, body := [],
      term := .condBr (.binary .ule (.var 64 1) (.literal 64 16383)) 5 13 },
    { label := 5,
      body := [
        .assign 4 (.var 64 1),
        .assign 5 (.binary .and (.var 8 1) (.literal 8 127)),
        .assign 6 (.cast .trunc 8 (.binary .lshr (.var 64 4) (.literal 8 7))),
        .store 1 .little (.binary .add (.var 64 0) (.literal 64 1)) (.var 8 5),
        .assign 7 (.binary .or (.var 8 6) (.literal 8 128)),
        .store 1 .little (.var 64 0) (.var 8 7),
        .assign 8 (.literal 64 2)],
      term := .ret (.literal 64 2) },
    { label := 13, body := [], term := .tailCall 1 [.var 64 0, .var 64 1, .var 64 2] }] }

def putHL : Function :=
  { params := [0, 1, 2], locals := 3, blocks := #[
    { label := 0, body := [],
      term := .condBr (.binary .ule (.var 64 1) (.literal 64 127)) 1 3 },
    { label := 1,
      body := [
        .store 1 .little (.var 64 0) (.var 8 1)],
      term := .ret (.literal 64 1) },
    { label := 3, body := [],
      term := .condBr (.binary .ugt (.var 64 1) (.literal 64 16383)) 4 5 },
    { label := 4, body := [], term := .tailCall 1 [.var 64 0, .var 64 1, .var 64 2] },
    { label := 5,
      body := [
        .store 1 .little (.binary .add (.var 64 0) (.literal 64 1))
          (.binary .and (.var 8 1) (.literal 8 127)),
        .store 1 .little (.var 64 0)
          (.binary .or (.cast .trunc 8 (.binary .lshr (.var 64 1) (.literal 8 7))) (.literal 8 128))],
      term := .ret (.literal 64 2) }] }

end Silmaril.Machine.BNIL.Agreement
