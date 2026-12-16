module

public import Silmaril.SSA.BaseStructure.Weakening.Thms

/-!
# An additional allocator alongside the four exact heap operations

New instance of Neel Krishnaswami's *ssa-v2* base calculus for
`notes/lab-assertions.md` §1.1 and `notes/lab-assertions-theory.md`
§1.6. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature

open Nom Ref SepAlg

/-- All original actions, including the scheduler, and one additional instruction. -/
inductive Op
  | builtin : Std.SEOp → Op
  | reserve

/-- Implementation on the standard heap. The clients of `reserve` have a weaker contract. -/
def Op.impl : Op → Std.SEOp
  | .builtin f => f
  | .reserve => .alloc

abbrev sig : Sig :=
  { Std.sig with EOp := Op, esrc := fun f => Std.sig.esrc f.impl, etrg := fun f => Std.sig.etrg f.impl }

variable (N : Type) [DecidableEq N] [Infinite N]

abbrev machine : Machine N (actSigOf sig (Std.base N)) (Heap N) :=
  ⟨fun a w => Std.step a.kind.impl a.arg w⟩

abbrev model : Model N sig (Heap N) where
  base := Std.base N
  pop := Std.pop
  pop_smul := Std.pop_smul
  mach := machine N
  sched :=
    { ch := ⟨Op.builtin .ch, PUnit.unit⟩
      l := Sum.inl PUnit.unit
      r := Sum.inr PUnit.unit
      ne := by intro h; cases h
      fix_ch := fun _ => rfl
      fix_res := fun _ b => by cases b <;> rfl
      step_eq := fun _ => rfl }
  loc := Std.SBase.loc
  ofName := id
  ofName_smul := fun _ _ => rfl

def contract (f : Op) : Spec (Std.model N) f.impl :=
  match f with
  | .builtin g => (Std.specs N).sp g
  | .reserve => BaseStructure.Weakening.alloc

/-- The empty equation table, before adding the typed heap schemas. -/
def specs : Specs (model N) where
  sp f := let c := contract N f; ⟨c.G, c.pre, c.post, c.pre_smul, c.post_smul⟩
  fresh f := (Std.specs N).fresh f.impl
  ax := fun _ _ _ _ => False

/-- Use the same three-predicate algebra as `HeapTypicality.effects`. -/
def effects : EffAlg (model N) where
  E _ := Fx
  one := Fx.one
  seq := Fx.both
  join := Fx.both
  star := id
  act f _ := Std.actFx f.impl
  inhale := Fx.none
  exhale := Fx.detNb
  observe := Fx.one
  new := Fx.detNb
  par := Fx.none
  wk := id
  le _ := Fx.le
  pred π ε := ε.has π
  pred_seq _ _ _ := Fx.has_both.mp
  pred_join _ _ _ := Fx.has_both.mp
  pred_star _ _ := id
  pred_wk _ _ := id
  pred_le _ _ _ _ h := h.has
  ro_act f _ := (Std.eff N).ro_act f.impl (Tm.var (Γ := [Std.sig.esrc f.impl]) .z)
  det_act f _ := (Std.eff N).det_act f.impl (Tm.var (Γ := [Std.sig.esrc f.impl]) .z)
  not_inhale π := Fx.not_has_none π
  not_ro_exhale := id
  not_ro_new := id
  not_par π := Fx.not_has_none π

end SSA.BaseInsertion.Signature
