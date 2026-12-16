module

public import Silmaril.SSA.ImplementationMaps.Defs
public import Silmaril.SSA.ImplementationMaps.Computations.Thms
public import Silmaril.SSA.ImplementationMaps.Names.Thms
public import Silmaril.SSA.SeparationInstitution.Native.Refined
import Silmaril.Proofs.SSA.ImplementationMaps.Examples

/-!
# Neel Krishnaswami's theory morphisms

New transport proofs for *ssa-v2*. See NOTICES/KrishnaswamiSSA and
docs/projects/compilers/ssa-implementation-maps.md.
-/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Silmaril.SSA.SeparationInstitution

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {F : Syntax I} {E D : EffAlg I}
  {G : Effects F E D} {U V : Specs I}

theorem actions_logic (b : (f : S.EOp) → Option (Body I f)) : Logic (Syntax.actions b) :=
  Proofs.actions_logic b

theorem identity_term {p : S.CTy} (t : RTm I Γ l p) :
    (Syntax.actions fun _ => none).term t = t := Proofs.identity_term t

theorem identity_label (L : LTyR I Γ l) : (Syntax.actions fun _ => none).label L = L :=
  Proofs.identity_label L

theorem identity_rules (U : Specs I) (E : EffAlg I) :
    Rules (Effects.identity (fun _ => none) E) U U := Proofs.identity_rules U E

/-- Discharge the total implementation obligation for a value computation by a
logical entailment. The pure exit has every effect predicate. -/
theorem returning_typed {f : S.EOp} (p : Tm S .pure [S.esrc f] (S.etrg f))
    (v : Tm S .pure Γ (S.esrc f)) {P : Assn I Γ} {Q : Assn I (S.etrg f :: Γ)} (a : D.E Γ)
    (h : P.Entails (Q.subst (p.subst (argument v)))) :
    Der V D (.reg .tot (.arr (S.etrg f) Q Fx.one) ((returning p).subst (argument v)) P a) :=
  .conseq (.app .stoup _ (Fx.one_le _)) h

/-- The native link is at the translated predicates and effects. -/
theorem linked_region (F : Syntax I) (m : Mode) (L : LTyR I Γ l) (r : RTm I Γ l .reg)
    (P : Assn I Γ) (a : Fx) :
    (Native.room (Native.Refined.regions m a (F.label L).fx) (Native.codeLink F.term)).Entails ∅
      (Native.contract (F.assn P).sat r (F.label L).at) ↔
      ValidReg m (F.label L) (F.term r) (F.assn P) a :=
  (Native.implemented_iff ..).trans (Native.Refined.region_iff ..)

/-- Soundness of the translated judgement in the target institution. -/
theorem Rules.sound (H : Rules G U V) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 𝔸 W) (hw' : NomSepAlg.W2 𝔸 W) (hs : ∀ f, (V.sp f).Valid (V.fresh f))
    (ha : ∀ {Δ k} (L : LTyR I Δ k) (r s : RTm I Δ k .reg) (P : Assn I Δ),
      V.ax L r s P → EqReg L r s P)
    {j : Judg I E} (d : Der U E j) : Native.Refined.Holds (G.judgement j) :=
  Native.Refined.sound he hi hw hw' hs ha (preserve H d)

/-- Satisfaction of an exact sequential equation in the target institution
implies satisfaction in the represented reduct under source safety. -/
theorem reflect_native (keep : F.body I.sched.ch.kind = none) (m : ValidModel V)
    {L : LTyR I Γ l} {r s : RTm I Γ l .reg} {P : Assn I Γ}
    (hr : Silmaril.SSA.SpawnLaws.Sequential r) (hs : Silmaril.SSA.SpawnLaws.Sequential s)
    (sr : Safe F keep r P) (ss : Safe F keep s P) (A : EffAlg (reduct F keep))
    (h : Native.Refined.Holds (E := D) (.eqReg (F.label L) (F.term r) (F.term s) (F.assn P))) :
    Native.Refined.Holds (E := A)
      (.eqReg (exits F keep L) (represent F keep r) (represent F keep s) (predicate F keep P)) :=
  (Native.Refined.holds_iff _).mpr (reflect_equation keep m.equivariant m.noInvent m.w1 hr hs sr ss
    ((Native.Refined.holds_iff _).mp h))

end SSA.Ref.ImplementationMaps
