module

public import Silmaril.SSA.PowersetC1.Finite
public import Silmaril.SSA.AssertionPowerset.HeapTheory.Thms

/-!
# Normal finite typings in the historical powerset calculus

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-powerset.md`
§§1.1, 1.3, 3 and 7.1 (S6). See NOTICES/KrishnaswamiSSA.
This is a new result with all predicates and valid entailments.
Each instruction has a fixed ghost sort, possibly empty.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetNormal

open _root_.SSA AssertionPowerset PowersetC1.Finite

variable {H : Type} [SepAlg H] {S : Sig} (C : Spec H S)

/-- Logical parameters of each instruction, independently of its input. -/
structure Ghosts where
  sort : S.EOp → Type
  atInput : ∀ f z, sort f ≃ (C.contract f z).Ghost

/-- The four standard heap contracts use a value for read and unit otherwise. -/
def heapGhosts (D : HeapTheory.Data) [DecidableEq D.Loc] : Ghosts D.spec where
  sort
    | .read => D.Val
    | _ => Unit
  atInput f _ := by cases f <;> exact Equiv.refl _

variable {I J : Type} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

/-- Evaluate the contract transformer, uniformly in all parameters. -/
noncomputable def need (t : LTm S Γ L P) (Q : Pred C I Γ (.lab L)) : Pred C I Γ P :=
  fun i γ x => C.need t γ x (Q i γ)

/-- A single existential formula, represented by its extension. -/
def hide (U : Pred C (I × J) Γ P) : Pred C I Γ P :=
  fun i γ x => ⋃ j, U (i, j) γ x

/-- Use the instruction's own ghost sort. A frame belongs to the
largest allowed frame predicate precisely when every possible result
can pass its postcondition, with that frame, to the continuation. -/
noncomputable def opWitness (G : Ghosts C) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (r : Reg S (S.etrg f :: Γ) L) (Q : Pred C I Γ (.lab L)) : Witness C (I × G.sort f) f v where
  ghost ij γ := G.atInput f (C.interp.interpP v γ) ij.2
  frame ij γ := {g | ∀ y, SepAlg.star
    ((C.contract f (C.interp.interpP v γ)).post (G.atInput f _ ij.2) y) {g} ⊆
      C.need r (γ, y) .unit (Q ij.1 γ)}

/-- Every rule is syntax-directed. The only structural steps it may
use are existential closure immediately after an instruction and
input consequence last. In particular there is no independent frame,
union, weakening of exits, or pointwise cover rule. -/
inductive Normal : {I : Type} → {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} →
    LTm S Γ L P → Pred C I Γ P → Pred C I Γ (.lab L) → Prop
  | stoup {I Γ L U Q} : U ≤ Q → Normal (I := I) (Γ := Γ) (L := L) .stoup U Q
  | top {I Γ L U Q} : Normal (I := I) (Γ := Γ) (L := L) .top U Q
  | fst {I Γ L M N U Q V} {t : Lbl S Γ L (.prod M N)} :
      Normal (I := I) t V Q → U ≤ (fun i γ x => V i γ (.inl x)) → Normal (.fst t) U Q
  | snd {I Γ L M N U Q V} {t : Lbl S Γ L (.prod M N)} :
      Normal (I := I) t V Q → U ≤ (fun i γ x => V i γ (.inr x)) → Normal (.snd t) U Q
  | pair {I Γ L M N U Q V W} {t : Lbl S Γ L M} {s : Lbl S Γ L N} :
      Normal (I := I) t V Q → Normal s W Q → U ≤ combine V W → Normal (.pair t s) U Q
  | lam {I Γ L A U Q V} {r : Reg S (A :: Γ) L} :
      Normal (I := I) r V (extend Q) → U ≤ (fun i γ x => V i (γ, x) .unit) → Normal (.lam r) U Q
  | app {I Γ L A U Q V} {t : Lbl S Γ L (.arr A)} (v : Tm S .pure Γ A) :
      Normal (I := I) t V Q → U ≤ (fun i γ _ => V i γ (C.interp.interpP v γ)) → Normal (.app t v) U Q
  | let_ {I Γ L A U Q} (v : Tm S .pure Γ A) {r : Reg S (A :: Γ) L} :
      Normal (I := I) r (restrict U (fun γ x => C.interp.interpP v γ = x)) (extend Q) →
      Normal (.let_ v r) U Q
  | letpair {I Γ L A B U Q} (v : Tm S .pure Γ (.prod A B)) {r : Reg S (B :: A :: Γ) L} :
      Normal (I := I) r (splitPair U v) (extend (extend Q)) → Normal (.letpair v r) U Q
  | case {I Γ L A B U Q} (v : Tm S .pure Γ (.sum A B))
      {r : Reg S (A :: Γ) L} {s : Reg S (B :: Γ) L} :
      Normal (I := I) r (restrict U (fun γ x => C.interp.interpP v γ = .inl x)) (extend Q) →
      Normal s (restrict U (fun γ x => C.interp.interpP v γ = .inr x)) (extend Q) → Normal (.case v r s) U Q
  | abort {I Γ L U Q} (v : Tm S .pure Γ .zero) : Normal (I := I) (L := L) (.abort v) U Q
  | op {I J Γ L f U Q} {v : Tm S .pure Γ (S.esrc f)} {r : Reg S (S.etrg f :: Γ) L}
      (a : Witness C (I × J) f v) :
      Normal r a.post (extend (fun ij => Q ij.1)) → U ≤ hide C a.pre → Normal (.op f v r) U Q
  | slet {I Γ L M P K U Q} {s : Lbl S Γ L M} {t : LTm S Γ M P} :
      Normal (I := I) s K Q → Normal t U K → Normal (.slet s t) U Q
  | fix {I Γ L M N K V U Q} {s : Lbl S Γ L M} {t : Lbl S Γ (.prod M N) N} :
      Normal (I := I) s K Q → Normal t V (combine K V) → U ≤ V → Normal (.fix s t) U Q

end Silmaril.SSA.PowersetNormal
