module

public import Silmaril.SSA.AssertionPowerset.HeapDerived.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.HeapDerived.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.HeapTheory

open _root_.SSA SSA.SepAlg
variable (D : Data) [DecidableEq D.Loc] {Γ : Ctx D.sig} {L : D.sig.LTy} {γ : D.spec.Env Γ}
    {U : Set D.State} {Q : Post D.State (D.spec.Exit L)} {f : Kind} {a : D.Input f}
    {l : D.Output f → D.Loc} {w : D.Output f → D.Val}

theorem load_typed (v : Tm D.sig .pure Γ D.addr) :
    D.spec.Typed (load D v) (fun δ _ => Set.range (Heap.cell (D.spec.interp.interpP v δ)))
      (fun δ x => {Heap.cell (D.spec.interp.interpP v δ) x}) :=
  Proofs.load_typed D v

theorem load_not_plain (l : Tm D.sig .pure Γ D.addr) (v : Tm D.sig .pure Γ D.value)
    (δ : D.spec.Env Γ) : ¬ LEqv (load D l) (.app .stoup v) :=
  Proofs.load_not_plain D l v δ

variable [Infinite D.Loc]

theorem load_eq (l : Tm D.sig .pure Γ D.addr) (v : Tm D.sig .pure Γ D.value) :
    D.spec.Proves (Law D) false (load D l) (.app .stoup v)
      (fun δ _ => {Heap.cell (D.spec.interp.interpP l δ) (D.spec.interp.interpP v δ)})
      (fun δ _ => {Heap.cell (D.spec.interp.interpP l δ) (D.spec.interp.interpP v δ)}) :=
  Proofs.load_eq D l v

theorem dead_read {p q : D.spec.Point L} {i : D.Loc} (rd : Front D p .read i (fun _ => q))
    (present : U ⊆ star (Set.range (Heap.cell i)) Set.univ) (typed : p.der U Q) :
    D.spec.EqDer (Law D) false false p q U Q :=
  Proofs.dead_read D rd present typed

variable {v : Tm D.sig .pure Γ (D.sig.esrc f)} {r s : Reg D.sig (D.sig.etrg f :: Γ) L}

theorem after_known (k : Known D f (D.spec.interp.interpP v γ) l w)
    (d : D.spec.Der false (.op f v r) γ .unit U Q)
    (law : ∀ x, Law D ⟨r, (γ, x), .unit⟩ ⟨s, (γ, x), .unit⟩ {Heap.cell (l x) (w x)}) :
    D.spec.EqDer (Law D) false false ⟨.op f v r, γ, .unit⟩ ⟨.op f v s, γ, .unit⟩ U Q :=
  Proofs.after_known D k d law

/-- Read-read, write-read and alloc-read, selected by the constructor of Known. -/
theorem after_read (k : Known D f (D.spec.interp.interpP v γ) l w)
    (d : D.spec.Der false (.op f v r) γ .unit U Q)
    (cont : D.Output f → D.Val → D.spec.Point L)
    (rd : ∀ x, Front D ⟨r, (γ, x), .unit⟩ .read (l x) (cont x))
    (sub : ∀ x, cont x (w x) = ⟨s, (γ, x), .unit⟩) :
    D.spec.EqDer (Law D) false false ⟨.op f v r, γ, .unit⟩ ⟨.op f v s, γ, .unit⟩ U Q :=
  Proofs.after_read D k d cont rd sub

theorem after_write_same (k : Known D f (D.spec.interp.interpP v γ) l w)
    (d : D.spec.Der false (.op f v r) γ .unit U Q)
    (wr : ∀ x, Front D ⟨r, (γ, x), .unit⟩ .write (l x, w x) (fun _ => ⟨s, (γ, x), .unit⟩)) :
    D.spec.EqDer (Law D) false false ⟨.op f v r, γ, .unit⟩ ⟨.op f v s, γ, .unit⟩ U Q :=
  Proofs.after_write_same D k d wr

theorem across {i : D.Loc} {z : D.Val} (e : (D.spec.contract f (D.spec.interp.interpP v γ)).Ghost)
    (F : Set D.State)
    (next : ∀ x, D.spec.Der false r (γ, x) .unit
      (star ((D.spec.contract f _).post e x) (star {Heap.cell i z} F)) Q)
    (law : ∀ x, Law D ⟨r, (γ, x), .unit⟩ ⟨s, (γ, x), .unit⟩ {Heap.cell i z}) :
    D.spec.EqDer (Law D) false false ⟨.op f v r, γ, .unit⟩ ⟨.op f v s, γ, .unit⟩
      (star ((D.spec.contract f _).pre e) (star {Heap.cell i z} F)) Q :=
  Proofs.across D e F next law

end Silmaril.SSA.AssertionPowerset.HeapTheory
