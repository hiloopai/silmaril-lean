module

public import Silmaril.SSA.PowersetNormal.Thms

/-!
# Finite powerset equations without the frame rule

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-powerset.md`
§§4 and 7.1 (S5). See NOTICES/KrishnaswamiSSA.
This new grammar records absence of the structural frame rule, including
in every typing premise. It shares the contexts, assertions, contract
witnesses and signature leaves of `PowersetC1.Finite.Proof`.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetFrame

open _root_.SSA AssertionPowerset PowersetC1.Finite PowersetNormal

variable {H : Type} [SepAlg H] {S : Sig} (C : Spec H S)

/-- A signature equation remains available on a larger footprint,
with the same extra resources promised at every exit. -/
def Stable (Ax : Leaves.{0} C) : Prop :=
  ∀ {I Γ L} (r s : Reg S Γ L) (U : Pred C I Γ .reg) Q F,
    Ax r s U Q → Ax r s (framed U F) (framed Q F)

/-- The side conditions and structural rules of the finite calculus,
with normal typings and no independent frame rule. Setting `effects`
to true admits all typed state maps in §4.6. Setting it to false
restricts the simulation rule to pure uniformity. -/
inductive Free (Ax : Leaves.{0} C) (effects : Bool) : {I : Type} → {Γ : Ctx S} → {L : S.LTy} →
    {P : S.CTy} → LTm S Γ L P → LTm S Γ L P → Pred C I Γ P → Pred C I Γ (.lab L) → Prop
  | refl {I Γ L P U Q} {t : LTm S Γ L P} : Normal C (I := I) t U Q → Free Ax effects t t U Q
  | symm {I Γ L P U Q} {t s : LTm S Γ L P} :
      Free Ax effects (I := I) t s U Q → Free Ax effects s t U Q
  | trans {I Γ L P U Q} {t s r : LTm S Γ L P} :
      Free Ax effects (I := I) t s U Q → Free Ax effects s r U Q → Free Ax effects t r U Q
  | conseq {I Γ L P U V Q R} {t s : LTm S Γ L P} :
      Free Ax effects (I := I) t s U Q → V ≤ U → Q ≤ R → Free Ax effects t s V R
  | union {I Γ L P U V Q} {t s : LTm S Γ L P} :
      Free Ax effects (I := I) t s U Q → Free Ax effects t s V Q → Free Ax effects t s (U ⊔ V) Q
  | existsGhost {I J : Type} {Γ L P} {t s : LTm S Γ L P}
      {U : Pred C (I × J) Γ P} {Q : Pred C I Γ (.lab L)} :
      Free Ax effects t s U (fun ij => Q ij.1) → Free Ax effects t s (fun i γ x => ⋃ j, U (i, j) γ x) Q
  | existsData {I Γ L P A} {t s : LTm S Γ L P} {U : Pred C I (A :: Γ) P} {Q} :
      Free Ax effects t.wk s.wk U (extend Q) → Free Ax effects t s (fun i γ x => ⋃ y, U i (γ, y) x) Q
  | empty {I Γ L P} (t s : LTm S Γ L P) (Q : Pred C I Γ (.lab L)) : Free Ax effects t s ⊥ Q
  | fst {I Γ L M N U Q} {t s : Lbl S Γ L (.prod M N)} :
      Free Ax effects (I := I) t s U Q → Free Ax effects (.fst t) (.fst s) (fun i γ x => U i γ (.inl x)) Q
  | snd {I Γ L M N U Q} {t s : Lbl S Γ L (.prod M N)} :
      Free Ax effects (I := I) t s U Q → Free Ax effects (.snd t) (.snd s) (fun i γ x => U i γ (.inr x)) Q
  | pair {I Γ L M N U V Q} {t t' : Lbl S Γ L M} {s s' : Lbl S Γ L N} :
      Free Ax effects (I := I) t t' U Q → Free Ax effects s s' V Q →
      Free Ax effects (.pair t s) (.pair t' s') (combine U V) Q
  | lam {I Γ L A U Q} {r r' : Reg S (A :: Γ) L} :
      Free Ax effects (I := I) r r' U (extend Q) →
      Free Ax effects (.lam r) (.lam r') (fun i γ x => U i (γ, x) .unit) Q
  | app {I Γ L A U Q} {t t' : Lbl S Γ L (.arr A)} {v w : Tm S .pure Γ A} :
      C.interp.interpP v = C.interp.interpP w → Free Ax effects (I := I) t t' U Q →
      Free Ax effects (.app t v) (.app t' w) (fun i γ _ => U i γ (C.interp.interpP v γ)) Q
  | let_ {I Γ L A U Q} {v w : Tm S .pure Γ A} {r r' : Reg S (A :: Γ) L} :
      C.interp.interpP v = C.interp.interpP w →
      Free Ax effects (I := I) r r' (restrict U (fun γ x => C.interp.interpP v γ = x)) (extend Q) →
      Free Ax effects (.let_ v r) (.let_ w r') U Q
  | letpair {I Γ L A B U Q} {v w : Tm S .pure Γ (.prod A B)} {r r' : Reg S (B :: A :: Γ) L} :
      C.interp.interpP v = C.interp.interpP w →
      Free Ax effects (I := I) r r' (splitPair U v) (extend (extend Q)) →
      Free Ax effects (.letpair v r) (.letpair w r') U Q
  | case {I Γ L A B U Q} {v w : Tm S .pure Γ (.sum A B)}
      {r r' : Reg S (A :: Γ) L} {s s' : Reg S (B :: Γ) L} :
      C.interp.interpP v = C.interp.interpP w →
      Free Ax effects (I := I) r r' (restrict U (fun γ x => C.interp.interpP v γ = .inl x)) (extend Q) →
      Free Ax effects s s' (restrict U (fun γ x => C.interp.interpP v γ = .inr x)) (extend Q) →
      Free Ax effects (.case v r s) (.case w r' s') U Q
  | op {I Γ L f Q} {v w : Tm S .pure Γ (S.esrc f)} {r r' : Reg S (S.etrg f :: Γ) L}
      (a : Witness C I f v) :
      C.interp.interpP v = C.interp.interpP w → Free Ax effects r r' a.post (extend Q) →
      Free Ax effects (.op f v r) (.op f w r') a.pre Q
  | slet {I Γ L M P K U Q} {s s' : Lbl S Γ L M} {t t' : LTm S Γ M P} :
      Free Ax effects (I := I) s s' K Q → Free Ax effects t t' U K →
      Free Ax effects (.slet s t) (.slet s' t') U Q
  | fix {I Γ L M N K J Q} {s s' : Lbl S Γ L M} {t t' : Lbl S Γ (.prod M N) N} :
      Free Ax effects (I := I) s s' K Q → Free Ax effects t t' J (combine K J) →
      Free Ax effects (.fix s t) (.fix s' t') J Q
  | plain {I Γ L P U Q} {t s : LTm S Γ L P} :
      Spec.Plain t s → Normal C (I := I) t U Q → Normal C s U Q → Free Ax effects t s U Q
  | zero {I Γ L U Q} (v : Tm S .pure Γ .zero) {t s : Reg S Γ L} :
      Normal C (I := I) t U Q → Normal C s U Q → Free Ax effects t s U Q
  | rewrite {I Γ L A U Q} (r : Reg S (A :: Γ) L) (v w : Tm S .pure Γ A) :
      (∀ i γ h, h ∈ U i γ .unit → C.interp.interpP v γ = C.interp.interpP w γ) →
      Normal C (I := I) (r.subst₁ v) U Q → Normal C (r.subst₁ w) U Q →
      Free Ax effects (r.subst₁ v) (r.subst₁ w) U Q
  | sim {I Γ L E M N K J J' Q} {s : Lbl S Γ L E} {t : Lbl S Γ (.prod E M) M}
      {d : Lbl S Γ (.prod E N) N} {h : Lbl S Γ N M} :
      (effects = true ∨ h.Pure) → Normal C (I := I) s K Q → Normal C t J (combine K J) →
      Normal C d J' (combine K J') → Normal C h J J' →
      Free Ax effects (t.ssubst (Spec.back h)) (h.ssubst d) J (combine K J') →
      Normal C (h.ssubst (.fix s d)) J Q → Free Ax effects (.fix s t) (h.ssubst (.fix s d)) J Q
  | given {I Γ L U Q} {t s : Reg S Γ L} :
      Ax (I := I) t s U Q → Normal C t U Q → Normal C s U Q → Free Ax effects t s U Q

end Silmaril.SSA.PowersetFrame
