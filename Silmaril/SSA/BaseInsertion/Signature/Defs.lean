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
abbrev Op.impl : Op → Std.SEOp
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

abbrev loc : sig.Ty := .base .loc
abbrev value : sig.Ty := .base .val
abbrev finish : sig.LTy := .arr .unit

variable {Γ : Ctx sig}

/-- The empty heap or a single cell containing zero. -/
def small : Assn (model N) Γ :=
  ⟨fun _ => {w | w = emp ∨ ∃ a, w = Heap.single a (.num 0)},
    by rintro π _ _ (rfl | ⟨a, rfl⟩)
       · exact .inl (NomSepAlg.smul_emp π)
       · exact .inr ⟨π • a, Heap.smul_single ..⟩⟩

/-- Both the entry and the exit accept exactly the small heaps. -/
def boundary : LTyR (model N) Γ finish := .arr .unit (small N) .one

/-- Only a pointer names a cell. Its address determines the entire resource. -/
def pointed (v : Tm sig .pure Γ value) : Assn (model N) Γ :=
  ⟨fun γ => {w | ∃ a, (model N).val v γ = Val.name a ∧ w = Heap.single a (.num 0)},
    by rintro π γ w ⟨a, ha, rfl⟩
       exact ⟨π • a, (model N).val_smul π v γ |>.trans (congrArg (π • ·) ha), Heap.smul_single ..⟩⟩

/-- Borrow the named cell and immediately release it. A conflicting frame can block the inhale. -/
def borrow (v : Tm sig .pure Γ value) : RTm (model N) Γ finish .reg :=
  .inhale .unit (pointed N v).wk (.exhale .unit (pointed N v).wk.wk (.app .stoup .unit))

def ptr (x : Var (S := sig) Γ loc) : Tm sig .pure Γ value := Tm.pop (S := sig) Std.SPOp.ptr (.var x)

/-- An exhale that removes a cell and returns its contents as witness. -/
def contents (x : Var (S := sig) Γ loc) : Assn (model N) (value :: Γ) :=
  ⟨fun γ => {w | w = Heap.single ((model N).var x γ.1) γ.2}, by
    rintro π ⟨γ, y⟩ _ rfl
    change _ = Heap.single ((model N).var x (π • γ)) (π • y)
    rw [Model.var_smul, Heap.smul_single]
    rfl⟩

/-- Return a pointer through the opaque action. No built-in allocation occurs. -/
def produce (x : Tm sig .pure Γ value) : RTm (model N) Γ (.arr value) .reg :=
  .op .reserve x (.exhale value (contents N .z) (.app .stoup (.var .z)))

def code : RTm (model N) [] (.arr value) .reg := .new (produce N (ptr .z))

/-- Borrow the cell selected by the return of the opaque producer. -/
def trip : RTm (model N) [] finish .reg :=
  .slet (.lam (borrow N (.var .z))) (code N)

/-- The unit observation is functional. Its typing premise ranges over all heaps. -/
def watch (q : RTm (model N) [] finish .reg) : RTm (model N) [] finish (.lab finish) :=
  .lam (.observe .unit .top q.wk.wk)

/-- An insertion using the potentially blocking borrow. -/
def inserted : RTm (model N) [] finish (.lab finish) := watch N (trip N)

/-- A location binder followed by a call. No invariant is used to type this label. -/
def entry : RTm (model N) [] finish (.lab (.arr loc)) := .lam (.app .stoup .unit)

/-- The region may acquire a zero cell, or nothing, before the call. -/
def receiver : RTm (model N) [] finish .reg := .inhale loc (small N) (.app .stoup .unit)

end SSA.BaseInsertion.Signature
