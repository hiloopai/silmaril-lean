module

public import Silmaril.SSA.SpawnLaws.Weakening.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Weakening.Names
import Silmaril.Proofs.SSA.SpawnLaws.Weakening.Terms

/-! # Existential preconditions for Neel Krishnaswami’s open spawn regions -/

public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

attribute [local instance] Machine.instNominalPUnit

variable (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
  {c : Tree S.R X} {h : W} {D C F : Finset 𝔸} {π : FinPerm 𝔸}

include hE hW

/-- The residual child needs only the names that support it. -/
theorem lower_thread {t : Th 𝔸 S}
    (sup : Supports (↑D : Set 𝔸) t)
    (safe : M.Safe {emp} C (π • t.1) (π • h) (thPost 𝔸 W)) :
    M.Safe {emp} D t.1 h (thPost 𝔸 W) :=
  Proofs.lower_thread hE hW sup safe

/-- Any reserve supporting the open tree and its main postcondition suffices. -/
theorem lower_region {r : Tree S.R (X × Th 𝔸 S)} {Q : Set (X × W)}
    (sup : Supports (↑D : Set 𝔸) r) (sq : Supports (↑D : Set 𝔸) Q)
    (safe : M.Safe {emp} C r h (spawnPost M {emp} fun _ => Q)) :
    M.Safe {emp} D r h (spawnPost M {emp} fun _ => Q) :=
  Proofs.lower_region hE hW sup sq safe

end Silmaril.SSA.SpawnLaws

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {Δ : Ctx S} {A : S.Ty} {s : STm I Γ l} {L : LTyR I Γ l}

/-- Renaming preserves the entire open denotation, including all live children. -/
theorem den_renS (s : STm I Γ l) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (renS s ρ).den δ = s.den (I.renEnv ρ δ) :=
  Proofs.den_renS s ρ δ

/-- Renaming preserves the syntactic spawn effect. -/
theorem maySpawn_renS (s : STm I Γ l) (ρ : Ren Γ Δ) :
    maySpawn (renS s ρ) = maySpawn s :=
  Proofs.maySpawn_renS s ρ

/-- Local, inhale-free leaves stay local. -/
theorem local_renS (n : LocalThreads s) (ρ : Ren Γ Δ) : LocalThreads (renS s ρ) :=
  Proofs.local_renS n ρ

/-- Renaming commutes with the denotation of the sequential image. -/
theorem serialS_ren (s : STm I Γ l) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (serialS (renS s ρ)).den δ = (serialS s).den (I.renEnv ρ δ) :=
  Proofs.serialS_ren s ρ δ

/-- Validity is stable under an extra unused variable. -/
theorem valid_wkS {P : Assn I Γ} (v : ValidS L s P) : ValidS (L.wk (A := A)) (wkS s) P.wk :=
  Proofs.valid_wkS v

/-- Hide the witness in the precondition even when it contains unknown names. -/
theorem valid_exS (e : I.mach.Equivariant) (w : NomSepAlg.W1 𝔸 W) {P : Assn I (A :: Γ)}
    (v : ValidS L.wk (wkS s) P) : ValidS L s P.ex :=
  Proofs.valid_exS e w v

/-- Existential weakening preserves the closed sequential image, including divergence. -/
theorem serial_exS {P : Assn I (A :: Γ)} (v : ClosedAgreement (wkS s) P) :
    ClosedAgreement s P.ex :=
  Proofs.serial_exS v

/-- The two readings of an existential precondition agree on open safety. -/
theorem valid_exS_iff (e : I.mach.Equivariant) (w : NomSepAlg.W1 𝔸 W) {P : Assn I (A :: Γ)} :
    ValidS L s P.ex ↔ ValidS L.wk (wkS s) P :=
  ⟨fun h => (valid_wkS h).conseq (fun γ _ hh => ⟨γ.2, hh⟩), valid_exS e w⟩

/-- Use a derived premise under an extra variable to validate the existential rule. -/
theorem derived_exS {Sg : Specs I} {𝓔 : EffAlg I}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {P : Assn I (A :: Γ)} (d : DerS Sg 𝓔 L.wk (wkS s) P) :
    ValidS L s P.ex ∧ (Progress I → LocalThreads s → ClosedAgreement s P.ex) :=
  ⟨valid_exS hE hW (d.sound hE hI hW hW2 hSg hAx), fun prog n =>
    serial_exS (serial_spawn hE hI hW prog hW2 hSg hAx d (local_renS n Ren.wk))⟩

end Silmaril.SSA.SpawnLaws
