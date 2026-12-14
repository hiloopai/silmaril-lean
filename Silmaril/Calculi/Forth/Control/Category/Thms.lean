module

public import Silmaril.Calculi.Forth.Control.Category.Defs
public import Silmaril.Calculi.Forth.Control.Thms
import Silmaril.Proofs.Calculi.Forth.Control.Category

/-! # A faithful compiler from SSA ports to framed Forth programs -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control

open CategoryTheory
open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open ForspControlCategory (Entries Port Arrow Bounded sourceRel link Language Interface ssa meaning sourceArrow)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {m n l : Nat} {a : Entries Φ m} {b : Entries Φ n}
  {p q : Program α Φ} {f : Arrow α W m n} {g : Arrow α W n l}

theorem Realizes.eq (h : Realizes rel p f) : targetRel rel p m n = f :=
  Proofs.realizes_eq h

theorem realizes_nil : Realizes rel [] (𝟙 (Port α W m)) := Proofs.realizes_nil

theorem Realizes.append (hp : Realizes rel p f) (hq : Realizes rel q g) :
    Realizes rel (p ++ q) (f ≫ g) :=
  Proofs.realizes_append hp hq

theorem compile_realizes (H : Exact rel input instr) (ha : Bounded input instr a n) :
    Realizes rel (compile a) (sourceRel input instr a n) :=
  Proofs.compile_realizes H ha

/-- Compiling a linked CFG and appending separately compiled programs
agree on every successful store, even with an arbitrary caller suffix. -/
theorem compile_link (H : Exact rel input instr) (ha : Bounded input instr a n)
    (hb : Bounded input instr b l) (xs : List (Cell α)) (i : Port α W m) (out : Store α W) :
    Effects.Exec rules rel (.start (compile (link a b)) (frame xs i).stack i.2.2) (.ok out) ↔
      Effects.Exec rules rel (.start (compile a ++ compile b) (frame xs i).stack i.2.2) (.ok out) := by
  rw [compile_realizes H (ha.link hb) xs i out, ForspControlCategory.source_link ha]
  exact ((compile_realizes H ha).append (compile_realizes H hb) xs i out).symm

/-- Relations realized by *any* Forth program respecting the interface. -/
def forth (rel : Spec α Φ W) : Language α W where
  defines f := ∃ p, Realizes rel p f
  identity _ := ⟨[], realizes_nil⟩
  compose := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p ++ q, hp.append hq⟩

def targetArrow (h : Realizes rel p f) : (⟨m⟩ : Interface (forth rel)) ⟶ ⟨n⟩ :=
  ⟨targetRel rel p m n, p, h.eq.symm ▸ h⟩

theorem targetArrow_append (hp : Realizes rel p f) (hq : Realizes rel q g) :
    targetArrow (hp.append hq) = targetArrow hp ≫ targetArrow hq :=
  Subtype.ext ((hp.append hq).eq.trans (congrArg₂ (· ≫ ·) hp.eq.symm hq.eq.symm))

/-- Compilation on the semantic quotient, witnessed by the generated code. -/
def compiler (H : Exact rel input instr) : Interface (ssa input instr) ⥤ Interface (forth rel) where
  obj X := ⟨X.ports⟩
  map f := ⟨f.val, by
    obtain ⟨a, ha, eq⟩ := f.property
    exact ⟨compile a, eq ▸ compile_realizes H ha⟩⟩

theorem compiler_map (H : Exact rel input instr) (ha : Bounded input instr a n) :
    (compiler H).map (sourceArrow ha) = targetArrow (compile_realizes H ha) :=
  Subtype.ext (compile_realizes H ha).eq.symm

theorem compiler_meaning (H : Exact rel input instr) :
    compiler H ⋙ meaning (forth rel) = meaning (ssa input instr) := rfl

instance (H : Exact rel input instr) : (compiler H).Faithful where
  map_injective eq := by
    have same := congrArg Subtype.val eq
    exact Subtype.ext same

end Silmaril.Calculi.Forth.Control
