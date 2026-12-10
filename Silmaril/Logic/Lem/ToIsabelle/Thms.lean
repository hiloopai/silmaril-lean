module

public import Silmaril.Logic.Lem.ToIsabelle.Declarations
public import Silmaril.Logic.Lem.ToIsabelle.Comparison
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Definitions
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Transfer

@[expose] public section

/-! # Definition extension and transfer of Isabelle/HOL proofs to Lem -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core Isabelle

variable {T : Core.TypeModel} {F G : Fragment} {n d k : Nat} {a : Ty n}

/-- The shallow value read out of the translated body agrees at every
assignment, including higher-order results. -/
theorem value_eq (N : Table T F) (t : Term F (Fin.elim0 : Ctx n 0) a) (δ : TyEnv n) :
    value N t δ = nativeEquiv T δ a (t.value (decodeTable N) δ) :=
  Proofs.value_eq N t δ

variable (defs : Definitions F G)

theorem Declaration.equation_iff (s : Scheme) (c : G.Const s) (N : Table T (F.sum G)) :
    (equation defs s c).valid N ↔
      ∀ δ, N s (.inr c) δ = value (N.reduct Hom.left) (defs s c) δ :=
  Proofs.equation_iff defs s c N

/-- For any interpretation of type families and old constants, the target
equations characterize its unique extension. -/
theorem extension_iff (P : Table T F) (N : Table T (F.sum G)) :
    N = extend defs P ↔
      N.reduct Hom.left = P ∧ ∀ s c, (Declaration.equation defs s c).valid N :=
  Proofs.extension_iff defs P N

theorem decode_extend (N : Table T F) :
    decodeTable (extend defs N) = defs.extend (decodeTable N) :=
  Proofs.decode_extend defs N

/-- Linking the target equations commutes with expanding a source model. -/
theorem extend_encode (M : Model F) :
    extend defs (encodeTable M) = encodeTable (defs.extend M) := by
  rw [← encodeTable_decodeTable (extend defs _), decode_extend, decodeTable_encodeTable]

/-- Consequence from the named equations and translated premises is exactly
consequence in Lem interpretations obtained by evaluating the declarations.
Both premises and conclusion may refer to the new constants. -/
theorem entails_defined_iff (ps : Set (Core.Sentence (F.sum G))) (q : Core.Sentence (F.sum G)) :
    (plain.room (F.sum G)).Entails (equations defs ∪ translate '' ps) (translate q) ↔
      ∀ (U : Core.TypeModel) (M : @Model U F),
        (∀ p ∈ ps, p.holds ⟨U, defs.extend M⟩) → q.holds ⟨U, defs.extend M⟩ :=
  Proofs.entails_defined_iff defs ps q

variable {Γ : Ctx n d} {q : Term F Γ .bool} {L : Frame F n}
  {ι : Type} {depth : ι → Nat} {γ : ∀ i, Ctx n (depth i)}
  {ps : ∀ i, Term F (γ i) .bool} {offset : ι → Nat}

/-- Transfer with other target premises, such as definition equations, when
they hold throughout the specialized Isabelle models of this interpretation. -/
theorem holds_of_derives (hq : L.Fits k q) {E : Set (Pure.Sentence L.sig)}
    (proof : Pure.Derives (Isabelle.HOL.axioms.obj L.sig ∪ E) [] [] hq.sentence.val)
    (M : Core.Interpretation F)
    (hE : ∀ δ p, p ∈ E → Pure.Valid (Isabelle.HOL.expand (L.model M.terms δ)) p) :
    q.close.holds M :=
  fun δ => (hq.valid_iff M.terms δ).mp
    (logic_sound Isabelle.HOL.axioms L.sig E hq.sentence proof
      (Isabelle.HOL.model (L.model M.terms δ)) (hE δ))

/-- A consequence in the full Isabelle/HOL fragment room is sufficient.
Premises and conclusion share type parameters and a signature. They can
have different local contexts, each closed with Pure quantifiers. -/
theorem entails_of_room (hp : ∀ i, L.Fits (offset i) (ps i)) (hq : L.Fits k q)
    (e : ((rooms.{0} Isabelle.HOL.axioms).obj L.sig).Entails
      (Set.range fun i => (hp i).sentence) hq.sentence) :
    (Core.plain.room F).Entails (Set.range fun i => (ps i).close) q.close :=
  Proofs.entails_of_room hp hq e

/-- Transfer a Pure certificate over exactly the fragment rules and the
translated global premises. The result is semantic consequence in Lem. -/
theorem entails_of_derives (hp : ∀ i, L.Fits (offset i) (ps i)) (hq : L.Fits k q)
    (proof : Pure.Derives (Isabelle.HOL.axioms.obj L.sig ∪ Set.range fun i => (hp i).sentence)
      [] [] hq.sentence.val) :
    (Core.plain.room F).Entails (Set.range fun i => (ps i).close) q.close :=
  entails_of_room hp hq (logic_sound Isabelle.HOL.axioms L.sig _ hq.sentence proof)

end Silmaril.Logic.Lem.ToIsabelle
