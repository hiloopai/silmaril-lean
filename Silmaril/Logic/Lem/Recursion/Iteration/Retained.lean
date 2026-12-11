module

public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Iteration.Retained

/-! # Recover the original iteration kernel across later installations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core Elaboration
variable {u v : World} {n : Nat} {d a : Ty n} {key : Elaboration.Key}

/-- One kernel, transported from its installation to the current
world. The unbounded law includes the off-domain choice. -/
structure InstalledFor (k : Kind) (v : World) (key : Elaboration.Key) (d a : Ty n) where
  sym : v.frag.Const ⟨n, .arr d (k.type a)⟩
  kernel : Kernel v.frag d a
  found : v.lookup key = some ⟨_,sym⟩
  equation : ∀ δ, @Kernel.Implements _ _ _ _ v.types v.runtime δ kernel k (v.runtime _ sym δ)

variable {k : Kind}

theorem InstalledFor.transport (x : InstalledFor k u key d a) (e : Extension u v)
    {D : TypeModel} (hd : v.types = D) (δ : TyEnv n) :
    (x.kernel.map e.hom).Implements (v.runtimeAt hd) δ k (v.runtimeAt hd _ (e.hom _ x.sym) δ) :=
  Proofs.transport e hd x.sym x.kernel x.equation δ

def InstalledFor.map (x : InstalledFor k u key d a) (e : Extension u v) : InstalledFor k v key d a :=
  ⟨e.hom _ x.sym, x.kernel.map e.hom, e.lookup x.found, x.transport e rfl⟩

def installedFor (p : Primitives u) (z : IterationProgram u p.frag k)
    (ok : z.Equation p.names p.reference) : InstalledFor k (u.install p) z.key z.dict z.state :=
  { sym := .inr z.sym
    kernel := z.kernel.map Hom.left
    found := by simp only [World.install, World.batch, ok.1]; rfl
    equation := by exact Proofs.installed p z ok }

def retainedFor? {l : Nat} (kind : Kind) (subject : Elaboration.Key) (dt atp : Ty l) :
    {u v : World} → Extension u v → Option (InstalledFor kind v subject dt atp)
  | _, _, .install _ p _ => do
    let ⟨⟨name, m, dict, state, sym, ker⟩, law⟩ ← p.iterationAt? kind
    if eq : name = subject ∧ m = l then
      let x := installedFor p ⟨name, m, dict, state, sym, ker⟩ law
      if types : (eq.2 ▸ dict : Ty l) = dt ∧ (eq.2 ▸ state : Ty l) = atp then
        return cast (by obtain ⟨rfl,rfl⟩ := eq; obtain ⟨rfl,rfl⟩ := types; rfl) x
      else none
    else none
  | _, _, .comp f g => retainedFor? kind subject dt atp g <|> (retainedFor? kind subject dt atp f).map (·.map g)
  | _, _, _ => none

/-- The original bounded interface, with its direct equation. -/
structure Installed (v : World) (key : Elaboration.Key) (d a : Ty n) where
  sym : v.frag.Const ⟨n, .arr d (countdown a)⟩
  kernel : Kernel v.frag d a
  found : v.lookup key = some ⟨_,sym⟩
  equation : ∀ δ, v.runtime _ sym δ = @Kernel.bounded _ _ _ _ v.types v.runtime δ kernel

theorem Installed.transport (x : Installed u key d a) (e : Extension u v)
    {D : TypeModel} (hd : v.types = D) (δ : TyEnv n) :
    v.runtimeAt hd _ (e.hom _ x.sym) δ = (x.kernel.map e.hom).bounded (v.runtimeAt hd) δ :=
  Proofs.transport (k := .bounded) e hd x.sym x.kernel x.equation δ

def Installed.map (x : Installed u key d a) (e : Extension u v) : Installed v key d a :=
  ⟨e.hom _ x.sym, x.kernel.map e.hom, e.lookup x.found, x.transport e rfl⟩

def InstalledFor.bounded (x : InstalledFor .bounded v key d a) : Installed v key d a :=
  ⟨x.sym, x.kernel, x.found, x.equation⟩

def installedAt (p : Primitives u) (z : BoundedProgram u p.frag)
    (seen : p.bounded? = some z) : Installed (u.install p) z.key z.dict z.state :=
  (installedFor p z (p.boundedLaw z seen)).bounded

def retained? {l : Nat} (subject : Elaboration.Key) (dt atp : Ty l) {u v : World} (e : Extension u v) :
    Option (Installed v subject dt atp) :=
  (retainedFor? .bounded subject dt atp e).map InstalledFor.bounded

end Silmaril.Logic.Lem.Recursion.Iteration
