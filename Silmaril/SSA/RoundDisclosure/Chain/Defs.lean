module

public import Silmaril.SSA.RoundNames.Receipt.Defs
public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms

/-! Track the terminal slot of a potential disclosure in Neel Krishnaswami's
SC pool. The intermediate lock and handle payloads may themselves be edited. -/

@[expose] public section
namespace SSA.Pool.RoundDisclosure
open _root_.SSA Nom Pool RoundNames

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]

/-- The table slot consumed or opened by an outside take. -/
def site (port : Port) (a : A) : Slot A :=
  match port with
  | .lock => .lock a
  | .thread => .ent a

/-- `Takes sem T g i r` retains the terminal slot and payload of a
nonempty acquire/join chain. The pool need not step during the chain.
Existentially hiding the terminal and testing name support recovers `Access`. -/
inductive Takes (sem : F → Set (Part A (Heap A) F)) :
    Tbl A (Heap A) F → Part A (Heap A) F → Slot A → Part A (Heap A) F → Prop where
  | last {T g T' g' a r} (port : Port) :
      TAct sem T g (port.take a r) T' g' → Takes sem T g (site port a) r
  | more {T g T' g' a p i r} (port : Port) :
      TAct sem T g (port.take a p) T' g' → Takes sem T' g' i r → Takes sem T g i r

end SSA.Pool.RoundDisclosure
