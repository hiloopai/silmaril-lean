module

public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Iteration.Retained

/-! # Recover the actual bounded kernel across later installations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core Elaboration
variable {u v : World} {n : Nat} {d a : Ty n} {key : Elaboration.Key}

structure Installed (v : World) (key : Elaboration.Key) (d a : Ty n) where
  sym : v.frag.Const ⟨n, .arr d (countdown a)⟩
  kernel : Kernel v.frag d a
  found : v.lookup key = some ⟨_,sym⟩
  equation : ∀ δ, v.runtime _ sym δ = @Kernel.bounded _ _ _ _ v.types v.runtime δ kernel

theorem Installed.transport (x : Installed u key d a) (e : Extension u v)
    {D : TypeModel} (hd : v.types = D) (δ : TyEnv n) :
    v.runtimeAt hd _ (e.hom _ x.sym) δ = (x.kernel.map e.hom).bounded (v.runtimeAt hd) δ :=
  Proofs.transport e hd x.sym x.kernel x.equation δ

def Installed.map (x : Installed u key d a) (e : Extension u v) : Installed v key d a :=
  ⟨e.hom _ x.sym, x.kernel.map e.hom, e.lookup x.found, x.transport e rfl⟩

def installedAt (p : Primitives u) (z : BoundedProgram u p.frag)
    (seen : p.bounded? = some z) : Installed (u.install p) z.key z.dict z.state :=
  letI := u.types
  let ok := p.boundedLaw z seen
  { sym := .inr z.sym
    kernel := z.kernel.map Hom.left
    found := by simp only [World.install, World.batch, ok.1]; rfl
    equation := by
      intro δ
      change p.implementation _ z.sym δ = (z.kernel.map Hom.left).bounded (u.runtime.sum p.implementation) δ
      rw [p.correct, ok.2]; unfold Kernel.bounded Kernel.loop Kernel.map; simp only [Term.eval_map]; rfl }

def retained? {l : Nat} (subject : Elaboration.Key) (dt atp : Ty l) :
    {u v : World} → Extension u v → Option (Installed v subject dt atp)
  | _, _, .install _ p _ => do
    let ⟨⟨k, m, dict, state, sym, ker⟩, seen⟩ ← p.bounded?.attach
    if eq : k = subject ∧ m = l then
      let x := installedAt p ⟨k, m, dict, state, sym, ker⟩ seen
      if types : (eq.2 ▸ dict : Ty l) = dt ∧ (eq.2 ▸ state : Ty l) = atp then
        return cast (by obtain ⟨rfl,rfl⟩ := eq; obtain ⟨rfl,rfl⟩ := types; rfl) x
      else none
    else none
  | _, _, .comp f g => retained? subject dt atp g <|> (retained? subject dt atp f).map (·.map g)
  | _, _, _ => none

end Silmaril.Logic.Lem.Recursion.Iteration
