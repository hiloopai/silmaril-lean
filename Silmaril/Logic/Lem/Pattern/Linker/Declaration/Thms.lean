module

public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Defs

import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Declaration

/-! # Total decomposition and symbol agreement -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F} {n : Nat} {a : Ty n}
  {w v z : World} {k : Key} {sig : Scheme}

theorem total_sound (p : Pat M a) (h : total? p = true) : Total p :=
  Proofs.total p h

theorem Export.map {hd : v.types = I} {t : Body F sig}
    (hh : Export v.frame hd k t M) (f : Extension v z) :
    Export z.frame (f.types_eq.trans hd) k t M :=
  Proofs.export_map hh f

theorem export_new (f : Extension w v) (k : Key) (t : Body w.frag sig) :
    Export (v.extend k sig (t.map f.hom)).frame (I := w.types) f.types_eq k t w.runtime :=
  Proofs.export_new f k t

theorem binds_of_projections {v : Frame} {hd : v.types = I} {s : Scope} {p : Pat M a} {u : Closed F a}
    (h : Total p) (values : ∀ i, Export v hd (key s (p.scope []) i) (project p u i) M) :
    Binds v hd s p u :=
  Proofs.binds h values

/-- A later file preserves the simultaneous bindings of the original declaration. -/
theorem Binds.map {hd : v.types = I} {s : Scope} {p : Pat M a} {u : Closed F a}
    (h : Binds v.frame hd s p u) (f : Extension v z) :
    Binds z.frame (f.types_eq.trans hd) s p u :=
  Proofs.map_bindings h f

/-- The actual symbol obtained by lookup agrees with *any* witness of the
independent matching relation. -/
theorem Binds.value {v : Frame} {hd : v.types = I} {s : Scope} {p : Pat M a} {u : Closed F a}
    (h : Binds v hd s p u) (δ : TyEnv n) {σ : Env δ (p.scope []).ctx}
    (hm : p.Matches δ (u.value M δ) [] (fun i => i.elim0) σ)
    (i : Fin (p.scope []).length) (c : v.frag.Const (scheme (p.scope []) i))
    (hc : v.lookup (key s (p.scope []) i) = some ⟨_, c⟩) :
    v.runtimeAt hd _ c δ = σ i :=
  Proofs.value h δ hm i c hc

end Silmaril.Logic.Lem.Pattern.Linker
