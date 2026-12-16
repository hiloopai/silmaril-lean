module

public import Silmaril.SSA.MixedDerivations.World.Defs
import Silmaril.Proofs.SSA.MixedDerivations.World

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

variable {X : Type} [Nominal 𝔸 X] {A : Post 𝔸 F T.Fml X} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : T.Tr X} {p g z : Atomic.APart 𝔸 F T.Fml} {o : Obs}

theorem starts [Nonempty T.Fml] (hb : f.RetBij) (h : Initial T app D V p g z)
    (hs : Held (machine f) (meaning T.sem) (clauses T f app) A D V c p o) :
    Starts T f app hb A D V c o g z :=
  Proofs.SSA.MixedDerivations.starts T f app hb h hs

variable {T f app} {hb : f.RetBij}

/-- Every finite physical run is fault-free. -/
theorem Starts.not_faults (h : Starts T f app hb A D V c o g z) :
    ¬ RPoolFaults (pool 𝔸 F I.ty) (start T f hb c, Views.init V) z.1.1 := by
  obtain ⟨d, hd⟩ := h
  exact MixedSafety.not_faults (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hd

/-- The representative can rename private allocations. The exit
holding satisfies the source post and is current at the exit view. -/
theorem Starts.exits {B : Finset 𝔸} {y : X} {U : RA.View 𝔸} {m : Mem 𝔸}
    (h : Starts T f app hb A D V c o g z)
    (he : RPoolExitsV (pool 𝔸 F I.ty) (start T f hb c, Views.init V) z.1.1 B y U m) :
    ∃ (B' : Finset 𝔸) (y' : X) (U' : RA.View 𝔸) (m' : Mem 𝔸)
      (D' : Finset 𝔸) (p' : Atomic.APart 𝔸 F T.Fml),
      Res.mk B (y, U, m) = Res.mk B' (y', U', m') ∧ D ⊆ D' ∧ (y', U', p') ∈ resultSet A o := by
  obtain ⟨d, hd⟩ := h
  exact MixedSafety.exits (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hd he

end Silmaril.SSA.MixedDerivations
