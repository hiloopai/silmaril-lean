module

public import Silmaril.SSA.Selection.Defs

public section
namespace Silmaril.Proofs.SSA.Selection
open Silmaril.SSA.Selection

variable {B C : Type}

theorem driver_lower (f : B → C) (src : B → Regs → Option Regs)
    (dst : C → Regs → Option Regs) (eq : ∀ b s, dst (f b) s = src b s) (g : CFG B) :
    CFG.driver dst (CFG.lower f g) = CFG.driver src g := by
  unfold CFG.driver CFG.lower
  congr 1
  funext p
  simp only [List.getElem?_map]
  cases g[p.1]? <;> simp [eq]

theorem decode_valid [Lean.ToJson B] [Lean.FromJson B] (p : Profile B)
    {j : Lean.Json} {g : CFG B} (h : p.decode j = .ok g) :
    CFG.valid p.check g = true ∧ (p.encode g == j) = true := by
  unfold Profile.decode at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h <;> simp_all

end Silmaril.Proofs.SSA.Selection
