module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.NatMatch.Retained

/-! # Recover a named polymorphic natural-number program through the actual link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core Elaboration

theorem Program.value_map {F G : Fragment} {I : TypeModel} {k} (f : Hom F G)
    (M : Model G) (δ : TyEnv 1) (q : Program F k) :
    (q.map f).value M δ = q.value (M.reduct f) δ :=
  Proofs.value_map f M δ q

variable {u v : World} {k key}

theorem Installed.transport (x : Installed u key k) (e : Extension u v) (δ : TyEnv 1) :
    letI := v.types
    v.runtime _ (e.hom _ x.sym) δ = (x.program.map e.hom).value v.runtime δ :=
  Proofs.transport x e δ

def Installed.map (x : Installed u key k) (e : Extension u v) : Installed v key k :=
  ⟨e.hom _ x.sym, x.program.map e.hom, e.lookup x.found, x.transport e⟩

/-- The evidence identifies the public name and fixes the symbol's
value at every assignment. The inputs remain in the preceding runtime. -/
def installedAt (p : Primitives u) (a : NatProgram u p.frag k)
    (seen : p.natProgram? = some ⟨k,a⟩) : Installed (u.install p) a.key k :=
  letI := u.types
  let h := p.natLaw ⟨k,a⟩ seen
  { sym := .inr a.sym
    program := a.program.map Hom.left
    found := by simp only [World.install, World.batch, h.1]; rfl
    equation := by
      intro δ
      change p.implementation _ a.sym δ = (a.program.map Hom.left).value (u.runtime.sum p.implementation) δ
      rw [Program.value_map, p.correct]; exact h.2 δ }

def retained? (key : Elaboration.Key) (k : Kind) :
    {u v : World} → Extension u v → Option (Installed v key k)
  | _, _, .install _ p _ => do
    let ⟨⟨kind,a⟩,seen⟩ ← p.natProgram?.attach
    if h : a.key = key ∧ kind = k then
      return cast (congrArg₂ (Installed _) h.1 h.2) (installedAt p a seen)
    else none
  | _, _, .comp f g => retained? key k g <|> (retained? key k f).map (·.map g)
  | _, _, _ => none

theorem Installed.replicate (x : Installed v key .repeat) (δ : TyEnv 1) :
    v.runtime _ x.sym δ = (List.replicate : Nat → (δ 0).carrier → List (δ 0).carrier) := by
  rw [x.equation]; cases x.program; rfl

end Silmaril.Logic.Lem.Recursion.NatMatch
