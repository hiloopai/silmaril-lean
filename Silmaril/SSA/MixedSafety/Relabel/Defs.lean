module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Defs
public import Silmaril.SSA.KrishnaswamiBridge.Thread.Relabel.Defs

/-! Pull back Neel Krishnaswami's extra RA safety clauses along his maps of
action signatures. The part, view and sets of known names do not change. -/

@[expose] public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.RAV SSA.Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  {M F : Type} [NomSepAlg 𝔸 M] [Nominal 𝔸 F]

/-- Send arguments forward and pass each target reply back to the continuation. -/
def pullClause (f : ActSig.Hom 𝔸 S T) (k : S.Kind) (C : XCl 𝔸 T M F (f.kind k)) :
    XCl 𝔸 S M F k where
  holds v D V p K := C.holds (f.arg k v) D V p fun D' V' b => K D' V' (f.ret k b)
  mono h := C.mono fun D V b p => h D V (f.ret k b) p
  grow h := C.grow h
  weaken hD h := C.weaken hD h
  frame hj h := C.frame hj h
  above hV h := C.above hV h

/-- A kind without a clause still uses the ordinary framed machine step. -/
def pullFamily (f : ActSig.Hom 𝔸 S T) (E : XFam 𝔸 T M F) : XFam 𝔸 S M F :=
  fun k => (E (f.kind k)).map (pullClause f k)

end Silmaril.SSA.MixedSafety
