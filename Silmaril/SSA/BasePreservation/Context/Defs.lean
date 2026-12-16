module

public import Silmaril.SSA.BaseStructure.Standard.Thms

/-!
# Base S7 at subterms

New contextual rules for Neel Krishnaswami's *ssa-v2*,
`notes/lab-assertions.md` §6.1 and `notes/lab-assertions-theory.md` §1.8.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation

open Nom Ref BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W}

/-- One pass contracting disjoint β redexes of the pinned refined syntax.
The two threads in `par` are fixed. Bindings, loop bodies and the
sequential continuation of a parallel composition are included. -/
inductive Contract : {Γ : Ctx S} → {l : S.LTy} → {X : S.CTy} →
    RTm I Γ l X → RTm I Γ l X → Prop
  | same {Γ l X} (u : RTm I Γ l X) : Contract u u
  | reg {Γ l} {r s : RTm I Γ l .reg} : RegBeta r s → Contract r s
  | lab {Γ l k} {t u : RTm I Γ l (.lab k)} : LabBeta t u → Contract t u
  | arrow {Γ l A} (r : RTm I (A :: Γ) l .reg) (v : Tm S .pure Γ A) :
      Contract (.app (.lam r) v) (r.subst₁ v)
  | fst {Γ l k j} {t u : RTm I Γ l (.lab (.prod k j))} : Contract t u → Contract (.fst t) (.fst u)
  | snd {Γ l k j} {t u : RTm I Γ l (.lab (.prod k j))} : Contract t u → Contract (.snd t) (.snd u)
  | pair {Γ l k j} {t u : RTm I Γ l (.lab k)} {s v : RTm I Γ l (.lab j)} :
      Contract t u → Contract s v → Contract (.pair t s) (.pair u v)
  | lam {Γ l A} {r s : RTm I (A :: Γ) l .reg} : Contract r s → Contract (.lam r) (.lam s)
  | fix {Γ l k j} {t u : RTm I Γ l (.lab k)} {s v : RTm I Γ (.prod k j) (.lab j)} :
      Contract t u → Contract s v → Contract (.fix t s) (.fix u v)
  | slet {Γ l k X} {t u : RTm I Γ l (.lab k)} {r s : RTm I Γ k X} :
      Contract t u → Contract r s → Contract (.slet t r) (.slet u s)
  | app {Γ l A} {t u : RTm I Γ l (.lab (.arr A))} (v : Tm S .pure Γ A) :
      Contract t u → Contract (.app t v) (.app u v)
  | let_ {Γ l A} (v : Tm S .pure Γ A) {r s : RTm I (A :: Γ) l .reg} :
      Contract r s → Contract (.let_ v r) (.let_ v s)
  | letpair {Γ l A B} (v : Tm S .pure Γ (.prod A B)) {r s : RTm I (B :: A :: Γ) l .reg} :
      Contract r s → Contract (.letpair v r) (.letpair v s)
  | case {Γ l A B} (v : Tm S .pure Γ (.sum A B)) {r s : RTm I (A :: Γ) l .reg}
      {t u : RTm I (B :: Γ) l .reg} : Contract r s → Contract t u → Contract (.case v r t) (.case v s u)
  | op {Γ l} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) {r s : RTm I (S.etrg f :: Γ) l .reg} :
      Contract r s → Contract (.op f v r) (.op f v s)
  | inhale {Γ l A} (Q : Assn I (A :: Γ)) {r s : RTm I (A :: Γ) l .reg} :
      Contract r s → Contract (.inhale A Q r) (.inhale A Q s)
  | exhale {Γ l A} (Q : Assn I (A :: Γ)) {r s : RTm I (A :: Γ) l .reg} :
      Contract r s → Contract (.exhale A Q r) (.exhale A Q s)
  | observe {Γ l A} (Q : Assn I (A :: Γ)) {r s : RTm I (A :: Γ) l .reg} :
      Contract r s → Contract (.observe A Q r) (.observe A Q s)
  | new {Γ l} {r s : RTm I (.base I.loc :: Γ) l .reg} : Contract r s → Contract (.new r) (.new s)
  | par {Γ l A B} (a : RTm I Γ (.arr A) .reg) (b : RTm I Γ (.arr B) .reg)
      {r s : RTm I (B :: A :: Γ) l .reg} : Contract r s → Contract (.par a b r) (.par a b s)

end SSA.BasePreservation
