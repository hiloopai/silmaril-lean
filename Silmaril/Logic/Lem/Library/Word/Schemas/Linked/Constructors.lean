module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Bindings

/-! # Constructor publications, pattern tests and selectors for Word and Maybe -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

open Datatype.Adapter (anchor Schema scheme)
variable (s : Representation.Shapes (D d))
abbrev seqG : Schema := ⟨_, Bodies.sg s⟩
abbrev optG : Schema := ⟨_, Bodies.mg s⟩
abbrev params (a : Ty 0) : TyEnv 1 := fun _ => @Ty.denote _ (D d) Fin.elim0 a
abbrev option (a : Ty 0) := Bodies.optionAt s anchor (params d a)

def opSym {g : Schema} (h : g.group.Realizes (D d)) {u : Scheme} (x : g.group.Sym u) :
    {c : (world d).frag.Const u // HEq ((M d) u c) (h.model u x)} :=
  letI := (world d).types
  let v := (Compound.views d).includes
  let o : g.group.Realizes (world d).types := (carriers d).symm ▸ h
  let z := v.hom u (.inl ⟨⟨g, o⟩, x⟩)
  ⟨z, by
    have eq := congrFun (congrFun v.agrees u) (.inl ⟨⟨g, o⟩, x⟩)
    exact Proofs.transportOp (carriers d) z h x eq⟩

abbrev fields := (opt (Ty.nat (n := 0))).prod signed
abbrev payload := s.sequenceLaw.evalOp Fin.elim0
    (.select (G := Bodies.sg s) (ν := anchor) (i := (0 : Fin 1)) (c := (0 : Fin 1)))

def pull : Template d Γ (seq.arr fields) :=
  let x := opSym d (g := seqG d s) s.sequenceLaw (.op (G := Bodies.sg s) anchor (0 : Fin 1) (0 : Fin 1) .select)
  inst d x.val Ty.param (by rw [Ty.subst_id]; rfl) (payload d s) (heq_of_eq (congrFun (eq_of_heq x.property) _))

def test (a : Ty 0) (c : Fin 2) : Template d Γ ((opt a).arr .bool) :=
  let v := opSym d (g := optG d s) s.maybeLaw (.op (G := Bodies.mg s) anchor (0 : Fin 1) c .test)
  inst d v.val (fun _ => a) rfl (s.maybeLaw.test anchor (params d a) 0 c)
    (heq_of_eq (congrFun (eq_of_heq v.property) _))

def item (a : Ty 0) : Template d Γ ((opt a).arr a) :=
  let v := opSym d (g := optG d s) s.maybeLaw (.op (G := Bodies.mg s) anchor (0 : Fin 1) (1 : Fin 2) .select)
  inst d v.val (fun _ => a) rfl (fun x => s.maybeLaw.select anchor (params d a) 0 (1 : Fin 2) x (0 : Fin 1))
    (heq_of_eq (congrFun (eq_of_heq v.property) _))

open Standard.Variant
abbrev makeTy := (opt (Ty.nat (n := 0))).arr (.arr .bool (bits.arr seq))
structure Ctors where
  sequence : Exported (world d) (seqG d s)
  maybe : Exported (world d) (optG d s)
  make : Export (world d) ["Word", "BitSeq"] ⟨0, makeTy⟩
  some : Export (world d) ["Maybe", "Just"] (scheme (Bodies.mg s) (0 : Fin 1) (1 : Fin 2))
  none : Export (world d) ["Maybe", "Nothing"] (scheme (Bodies.mg s) (0 : Fin 1) (0 : Fin 2))

/-- Require selected declarations as well as published, correctly typed names.
The group evidence determines the meanings even with fresh allocations. -/
def ctors? : Option (Ctors d s) := do
  let g := seqG d s
  let p := optG d s
  if hs : d.source.inputs.any (declares g) ∧ Unique d.prepared.groups g then
    if hm : d.source.inputs.any (declares p) ∧ Unique d.prepared.groups p then
      return ⟨exported d g hs.1 (by change ["Word"] ≠ _; decide) hs.2,
        exported d p hm.1 (by change ["Maybe"] ≠ _; decide) hm.2,
        ← lookup d _ _, ← lookup d _ _, ← lookup d _ _⟩
    else none
  else none

theorem ctorAt {w : World} {D} (e : w.types = D) {g : Schema} (l : g.group.Realizes D)
    (h : Exported w g) (size : g.header.lengths = 0)
    {i : g.header.Index} {c : g.group.Tag i} {k}
    (name : (g.group.body i).constructorName c = some k)
    {v : w.frag.Const (scheme g.group i c)}
    (found : w.lookup (g.header.modulePath ++ [k]) = some ⟨_, v⟩) :
    letI := D
    ∀ δ xs, Curried.uncurry δ _ _ (w.runtimeAt e _ v δ) xs = l.make anchor δ i c xs := by
  cases e; exact h.atSymbol size name found

variable (C : Ctors d s)

theorem make_eq (x : BitSeq) :
    M d _ C.make.val Fin.elim0 (option d s .nat x.len) x.sign x.low = s.iso x :=
  ctorAt (carriers d) (g := seqG d s) s.sequenceLaw C.sequence rfl (i := (0 : Fin 1)) (c := (0 : Fin 1))
    (k := "BitSeq") rfl C.make.property Fin.elim0 (Representation.arguments s.maybeLaw s.mem x)

theorem no_eq (a : Ty 0) : M d _ C.none.val (params d a) = option d s a none :=
  ctorAt (carriers d) (g := optG d s) s.maybeLaw C.maybe rfl (i := (0 : Fin 1)) (c := (0 : Fin 2))
    (k := "Nothing") rfl C.none.property (params d a) (fun i => i.elim0)
theorem yes_eq (a : Ty 0) (x : val d a) : M d _ C.some.val (params d a) x = option d s a (some x) :=
  ctorAt (carriers d) (g := optG d s) s.maybeLaw C.maybe rfl (i := (0 : Fin 1)) (c := (1 : Fin 2))
    (k := "Just") rfl C.some.property (params d a) (fun _ => x)

def ctor : Template d Γ makeTy :=
  inst d C.make.val Ty.param (by rw [Ty.subst_id])
    (fun l b xs => s.iso ⟨(option d s .nat).symm l, b, xs⟩) (by
      apply heq_of_eq; funext l b xs
      obtain ⟨w, rfl⟩ := (option d s .nat).surjective l
      erw [Equiv.symm_apply_apply]; exact make_eq d s C ⟨w, b, xs⟩)
def no (a : Ty 0) : Template d Γ (opt a) :=
  inst d C.none.val (fun _ => a) rfl (option d s a none) (heq_of_eq (no_eq d s C a))
def yes (a : Ty 0) : Template d Γ (a.arr (opt a)) :=
  inst d C.some.val (fun _ => a) rfl (fun x => option d s a (some x)) (heq_of_eq (funext (yes_eq d s C a)))

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked
