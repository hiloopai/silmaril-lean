module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolCong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqDetLe.Thms

/-! Test of D9 in Neel Krishnaswami's *ssa-v2*, concurrent model §5.1.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.ConcurrentAudit.Ordered

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

noncomputable section

abbrev I := model ℕ
abbrev T := thr ℕ
abbrev U := thrSigF ℕ T.Fml I.sig
abbrev P := Part ℕ (Heap ℕ) T.Fml
abbrev input : P := @emp P (inferInstance : NomSepAlg ℕ P).toSepAlg
abbrev Bit := PUnit.{1} ⊕ PUnit.{1}
abbrev first : Bit := .inl .unit
abbrev either : I.sig.Act :=
  inhA (actSigOf sig I.base) (.sum .unit .unit : sig.Ty) (choiceFam I (Γ := []) ())

/-- One result. -/
def source : T.Tr Bit := Tree.ret first

/-- Inhaling the empty heap offers both results, in every frame. -/
def target : T.Tr Bit := Tree.node ⟨.inl either.kind, either.arg⟩ Tree.ret

/-- The additional branch reads an unowned location. There is no stop node. -/
def suffix : Bit → T.Tr Unit
  | .inl _ => Tree.ret ()
  | .inr _ => Tree.node ⟨.inl (readA (0 : ℕ)).kind, (readA (0 : ℕ)).arg⟩ fun _ => Tree.ret ()

/-- Exact post of the left prefix. -/
def post (_ : Finset ℕ) : Set (Bit × P) := {(first, input)}

end

end SSA.ConcurrentAudit.Ordered
