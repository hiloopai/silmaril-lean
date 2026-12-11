module

public import Silmaril.Logic.Lem.Recursion.Iteration.Terms
public import Silmaril.Logic.Lem.Recursion.Tail.Thms

/-! # Reify iteration as a deep recursive group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core Directives.Inline
variable {n : Nat} {F : Fragment} {d a : Ty n}

abbrev fixed (d a : Ty n) := Ty.prod d (endo a)
abbrev packed (d a : Ty n) := Ty.prod (fixed d a) a
abbrev sig (d a : Ty n) : Signature n 1 := ⟨fun _ => packed d a, fun _ => a⟩

def constants : Term (F.sum Data.fragment) (one (packed d a)) (fixed d a) :=
  .app ((Data.fst _ _).map Hom.right) (.var 0)

def unpack : Sub (F.sum Data.fragment) (inputs d a) (one (packed d a)) :=
  Fin.cases (.app ((Data.snd _ _).map Hom.right) (.var 0))
    (Fin.cases (.app ((Data.snd _ _).map Hom.right) constants)
      (Fin.cases (.app ((Data.fst _ _).map Hom.right) constants) fun i => i.elim0))

def Kernel.group (p : Kernel F d a) : Group (F.sum Data.fragment) (sig d a) :=
  let arg := Term.app (.app ((Data.pair _ _).map Hom.right) constants) (subst unpack (p.next.map Hom.left))
  ⟨fun _ => .plain (.branch (subst unpack (p.stop.map Hom.left)) (.ret (unpack 0)) (.tail 0 arg))⟩

def callKey {I : TypeModel} {δ : TyEnv n} (dm : Val δ d) (f : Val δ (endo a)) (x : Val δ a) : Key (sig d a) δ :=
  ⟨0, (dm, f), x⟩

theorem Kernel.isTail (p : Kernel F d a) : p.group.IsTail := by
  intro i c h
  obtain rfl := List.mem_singleton.mp h
  exact .branch _ (.ret _) (.tail ..)

end Silmaril.Logic.Lem.Recursion.Iteration
