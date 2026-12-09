module

public import Silmaril.Logic.BoolDomain.Defs

public section
namespace Silmaril.Proofs.Logic.BoolDomain

open Silmaril.Logic (boolDomain)

theorem mem_boolDomain : ∀ {k : Nat} (v : Fin k → Bool), v ∈ boolDomain k
  | 0, v => List.mem_singleton.mpr (funext fun i => i.elim0)
  | k + 1, v => by
    let tail := fun i : Fin k => v i.succ
    have expand : (fun i => Fin.cases (v 0) tail i) = v :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have memTail := mem_boolDomain tail
    simp only [boolDomain, List.mem_append, List.mem_map]
    cases h : v 0 with
    | false => exact Or.inl ⟨tail, memTail, h ▸ expand⟩
    | true => exact Or.inr ⟨tail, memTail, h ▸ expand⟩

end Silmaril.Proofs.Logic.BoolDomain
