module

public import Silmaril.SSA.BasePreservation.Context.Thms

/-!
# Base S7 at subterms

New contextual rules for Neel Krishnaswami's *ssa-v2*,
`notes/lab-assertions.md` §6.1 and `notes/lab-assertions-theory.md` §1.8.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation.Expansion

open Nom Ref BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W}

/-- Test the outermost command. -/
def startsInhale : {Γ : Ctx S} → {l : S.LTy} → {X : S.CTy} → RTm I Γ l X → Prop
  | _, _, _, .inhale .. => True
  | _, _, _, _ => False

/-- Preserve adjacency at a paired total rule. There is no restriction in partial mode. -/
def Adjacent (m : Mode) {Γ : Ctx S} {l : S.LTy} (r s : RTm I Γ l .reg) : Prop :=
  m = .tot → startsInhale r → startsInhale s

/-- Expand disjoint occurrences of stoup β, reading `Contract` backwards.
Carry the requested mode through every binder. An expansion immediately
below `new` or `exhale` must preserve an inhale head in total mode. -/
inductive Extract (m : Mode) : {Γ : Ctx S} → {l : S.LTy} → {X : S.CTy} →
    RTm I Γ l X → RTm I Γ l X → Prop
  | same {Γ l X} (t : RTm I Γ l X) : Extract m t t
  | bind {Γ l k X} {r : RTm I Γ l X} (t : RTm I Γ l (.lab k)) (b : RTm I Γ k X) :
      b.ssubst t = r → Extract m r (.slet t b)
  | fst {Γ l k j} {t u : RTm I Γ l (.lab (.prod k j))} : Extract m t u → Extract m (.fst t) (.fst u)
  | snd {Γ l k j} {t u : RTm I Γ l (.lab (.prod k j))} : Extract m t u → Extract m (.snd t) (.snd u)
  | pair {Γ l k j} {t u : RTm I Γ l (.lab k)} {s v : RTm I Γ l (.lab j)} :
      Extract m t u → Extract m s v → Extract m (.pair t s) (.pair u v)
  | lam {Γ l A} {r s : RTm I (A :: Γ) l .reg} : Extract m r s → Extract m (.lam r) (.lam s)
  | fix {Γ l k j} {t u : RTm I Γ l (.lab k)} {s v : RTm I Γ (.prod k j) (.lab j)} :
      Extract m t u → Extract m s v → Extract m (.fix t s) (.fix u v)
  | slet {Γ l k X} {t u : RTm I Γ l (.lab k)} {r s : RTm I Γ k X} :
      Extract m t u → Extract m r s → Extract m (.slet t r) (.slet u s)
  | app {Γ l A} {t u : RTm I Γ l (.lab (.arr A))} (v : Tm S .pure Γ A) :
      Extract m t u → Extract m (.app t v) (.app u v)
  | let_ {Γ l A} (v : Tm S .pure Γ A) {r s : RTm I (A :: Γ) l .reg} :
      Extract m r s → Extract m (.let_ v r) (.let_ v s)
  | letpair {Γ l A B} (v : Tm S .pure Γ (.prod A B)) {r s : RTm I (B :: A :: Γ) l .reg} :
      Extract m r s → Extract m (.letpair v r) (.letpair v s)
  | case {Γ l A B} (v : Tm S .pure Γ (.sum A B)) {r s : RTm I (A :: Γ) l .reg}
      {t u : RTm I (B :: Γ) l .reg} : Extract m r s → Extract m t u → Extract m (.case v r t) (.case v s u)
  | op {Γ l} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) {r s : RTm I (S.etrg f :: Γ) l .reg} :
      Extract m r s → Extract m (.op f v r) (.op f v s)
  | inhale {Γ l A} (Q : Assn I (A :: Γ)) {r s : RTm I (A :: Γ) l .reg} :
      Extract m r s → Extract m (.inhale A Q r) (.inhale A Q s)
  | exhale {Γ l A} (Q : Assn I (A :: Γ)) {r s : RTm I (A :: Γ) l .reg} :
      Adjacent m r s → Extract m r s → Extract m (.exhale A Q r) (.exhale A Q s)
  | observe {Γ l A} (Q : Assn I (A :: Γ)) {r s : RTm I (A :: Γ) l .reg} :
      Extract m r s → Extract m (.observe A Q r) (.observe A Q s)
  | new {Γ l} {r s : RTm I (.base I.loc :: Γ) l .reg} :
      Adjacent m r s → Extract m r s → Extract m (.new r) (.new s)
  | par {Γ l A B} (a : RTm I Γ (.arr A) .reg) (b : RTm I Γ (.arr B) .reg)
      {r s : RTm I (B :: A :: Γ) l .reg} : Extract m r s → Extract m (.par a b r) (.par a b s)

end SSA.BasePreservation.Expansion
