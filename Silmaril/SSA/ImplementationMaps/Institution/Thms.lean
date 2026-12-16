module

public import Silmaril.SSA.ImplementationMaps.Institution.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Institution.Refined
import Silmaril.Proofs.SSA.ImplementationMaps.Institution.Links

/-! # Institutional satisfaction for Neel Krishnaswami's model pullback -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open CategoryTheory Silmaril.SSA.SeparationInstitution
open Silmaril.SSA.SpawnLaws (Sequential)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  (hp : Progress F) {m : Mode} (hu : m = .tot → Unblocked F)

theorem exits_fx (L : LTyR I Γ l) : (exits F keep L).fx = (F.label L).fx :=
  Proofs.exits_fx keep L

theorem exits_post (L : LTyR I Γ l) (γ : I.env Γ) :
    (exits F keep L).post γ = (F.label L).post γ := Proofs.exits_post keep L γ

include he hi hw hp

theorem region_equation_iff {r s : RTm I Γ l .reg} (hr : Sequential r) (hs : Sequential s)
    (L : LTyR I Γ l) (P : Assn I Γ) :
    EqReg (exits F keep L) (represent F keep r) (represent F keep s) (predicate F keep P) ↔
      EqReg (F.label L) (F.term r) (F.term s) (F.assn P) :=
  Proofs.region_equation_iff keep he hi hw hp hr hs L P

theorem label_equation_iff {t u : RTm I Γ l (.lab k)} (ht : Sequential t) (hu' : Sequential u)
    (L : LTyR I Γ l) (K : LTyR I Γ k) :
    EqLab (exits F keep L) (represent F keep t) (represent F keep u) (exits F keep K) ↔
      EqLab (F.label L) (F.term t) (F.term u) (F.label K) :=
  Proofs.label_equation_iff keep he hi hw hp ht hu' L K

include hu

theorem region_valid_iff {r : RTm I Γ l .reg} (hr : Sequential r)
    (L : LTyR I Γ l) (P : Assn I Γ) (ε : Fx) :
    ValidReg m (exits F keep L) (represent F keep r) (predicate F keep P) ε ↔
      ValidReg m (F.label L) (F.term r) (F.assn P) ε :=
  Proofs.region_valid_iff keep he hi hw hp hu hr L P ε

theorem label_valid_iff {t : RTm I Γ l (.lab k)} (ht : Sequential t) (L : LTyR I Γ l) (K : LTyR I Γ k) :
    ValidLab m (exits F keep L) (represent F keep t) (exits F keep K) ↔
      ValidLab m (F.label L) (F.term t) (F.label K) :=
  Proofs.label_valid_iff keep he hi hw hp hu ht L K

theorem region_sat (ε : Fx) (φ : I.lab l → Fx) (g : Discrete (I.env Γ))
    (s : Sentence (Native.signature (I.env Γ) W (I.lab l) (SeqTerm I Γ l .reg))) :
    (Native.room (Native.Refined.regions (I := I) m ε φ) (Native.native _ _ _ _)).Sat
      g (s.map (Native.translate (image F))) ↔
      (Native.room (Native.Refined.regions (I := reduct F keep) m ε φ)
        (Native.codeLink (source F keep))).Sat g s :=
  Proofs.region_sat keep he hi hw hp hu ε φ g s

theorem label_sat (ε : I.lab k → Fx) (φ : I.lab l → Fx) (g : Discrete (I.env Γ × I.lab k))
    (s : Sentence (Native.signature (I.env Γ × I.lab k) W (I.lab l) (SeqTerm I Γ l (.lab k)))) :
    (Native.room (Native.Refined.labels (I := I) m ε φ) (Native.native _ _ _ _)).Sat
      g (s.map (Native.translate (image F))) ↔
      (Native.room (Native.Refined.labels (I := reduct F keep) m ε φ)
        (Native.codeLink (source F keep))).Sat g s :=
  Proofs.label_sat keep he hi hw hp hu ε φ g s

/-- A corridor from sequential code interpreted in the reduct to the full
target vocabulary. States and predicate atoms are already represented. -/
noncomputable def regionMap (ε : Fx) (φ : I.lab l → Fx) :
    Native.room (Native.Refined.regions (I := reduct F keep) (Γ := Γ) m ε φ)
      (Native.codeLink (source F keep)) ⟶
    Native.room (Native.Refined.regions (I := I) (Γ := Γ) m ε φ) (Native.native _ _ _ _) :=
  ⟨Sentence.map (Native.translate (image F)), 𝟭 _, region_sat keep he hi hw hp hu ε φ⟩

/-- Labels have an additional input and a family of entry effects. -/
noncomputable def labelMap (ε : I.lab k → Fx) (φ : I.lab l → Fx) :
    Native.room (Native.Refined.labels (I := reduct F keep) (Γ := Γ) m ε φ)
      (Native.codeLink (source F keep)) ⟶
    Native.room (Native.Refined.labels (I := I) (Γ := Γ) m ε φ) (Native.native _ _ _ _) :=
  ⟨Sentence.map (Native.translate (image F)), 𝟭 _, label_sat keep he hi hw hp hu ε φ⟩

/-- Any set of institutional premises can be transported in either direction. -/
theorem region_entails_iff (ε : Fx) (φ : I.lab l → Fx)
    (H : Set (Sentence (Native.signature (I.env Γ) W (I.lab l) (SeqTerm I Γ l .reg))))
    (s : Sentence (Native.signature (I.env Γ) W (I.lab l) (SeqTerm I Γ l .reg))) :
    (Native.room (Native.Refined.regions (I := reduct F keep) m ε φ)
      (Native.codeLink (source F keep))).Entails H s ↔
      (Native.room (Native.Refined.regions (I := I) m ε φ) (Native.native _ _ _ _)).Entails
        (Sentence.map (Native.translate (image F)) '' H) (s.map (Native.translate (image F))) :=
  (regionMap keep he hi hw hp hu ε φ).entails_map_iff (fun g => ⟨g, rfl⟩) H s

theorem label_entails_iff (ε : I.lab k → Fx) (φ : I.lab l → Fx)
    (H : Set (Sentence (Native.signature (I.env Γ × I.lab k) W (I.lab l) (SeqTerm I Γ l (.lab k)))))
    (s : Sentence (Native.signature (I.env Γ × I.lab k) W (I.lab l) (SeqTerm I Γ l (.lab k)))) :
    (Native.room (Native.Refined.labels (I := reduct F keep) m ε φ)
      (Native.codeLink (source F keep))).Entails H s ↔
      (Native.room (Native.Refined.labels (I := I) m ε φ) (Native.native _ _ _ _)).Entails
        (Sentence.map (Native.translate (image F)) '' H) (s.map (Native.translate (image F))) :=
  (labelMap keep he hi hw hp hu ε φ).entails_map_iff (fun g => ⟨g, rfl⟩) H s

end SSA.Ref.ImplementationMaps
