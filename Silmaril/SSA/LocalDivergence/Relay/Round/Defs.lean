module

public import Silmaril.SSA.LocalDivergence.Relay.Challenge.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Machine.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Owned.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Paint.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Tail.Defs
public import Silmaril.SSA.LocalDivergence.Relay.WorkerEdge.Defs

/-!
# One projected round of the relay

An annotation records one choice of worker and at most one successor
announcement. Environment moves leave the annotation unchanged.
The underlying system is Neel Krishnaswami's pool calculus.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open Nom Pool SepAlg
open scoped ProdAlg

abbrev Result := Unit ⊕ Tag
abbrev Observer := Env ℤ World Formula Result
abbrev At (E : Observer) := Finset ℤ × Config Result × E.Q

inductive Mark where
  | ready
  | chosen (x : ℤ) (c : Credit)
  | minted (w : Worker)
  | pair (w : Worker) (s : ℤ) (k : Phase) (l : Option Tail) (o : Option (ℤ × ℕ))

def Mark.budget : Mark → Option ℕ
  | .pair _ _ _ _ o => o.map (fun v => v.2 + 1)
  | _ => none

def Single (σ : Config Result) (t : ℤ) (P : Parent) (p : PartR) : Prop :=
  σ.pool.val t = some (parent mapped P, p) ∧ ∀ s ≠ t, σ.pool.val s = none

def Seats (t : ℤ) (e : Entry) (σ : Config Result) : Mark → Prop
  | .ready => ∃ p, Single σ t (.pick e.1 (some e.2)) p
  | .chosen x c => ∃ p, Single σ t (.mint e.1 x c) p
  | .minted w => ∃ p, Single σ t (.fork e.1 w) p ∧ Sub (sealPart w.id w.credit 0) p
  | .pair w s k l _ => t ≠ s ∧
      (∃ p, σ.pool.val s = some (work w k, p) ∧ Owned w (e.1.1 + 1) k p) ∧
      TailAt σ t (updated e.1 w.id) l ∧ ∀ u, u ≠ t → u ≠ s → σ.pool.val u = none

/-- Names that remain public after allocating the worker's key. -/
structure FreshKey (e : Entry) (D : Finset ℤ) (x : ℤ) (c : Credit) : Prop where
  known : x ∈ D
  params : params ⊆ D.erase x
  root : e.1.2 ∈ D.erase x
  credit : supp c ⊆ D.erase x

structure FreshId (e : Entry) (D : Finset ℤ) (w : Worker) : Prop where
  key : FreshKey e D w.key w.credit
  known : w.id ∈ D.erase w.key
  wire : w.id ≠ wire

def Watching (E : Observer) [MulAction (FinPerm ℤ) E.Q] (e : Entry)
    (D : Finset ℤ) (σ : Config Result) (q : E.Q) : Mark → Prop
  | .ready => params ⊆ D ∧ supp e ⊆ D
  | .chosen x c => FreshKey e D x c ∧ Guard E x D σ q none
  | .minted w => FreshId e D w ∧ Guard E w.key D σ q none
  | .pair w _ k _ o => FreshId e D w ∧ Guard E w.key D σ q o ∧ Progress w o k

/-- The continuation and split taken by an ordinary step of the projected round. -/
inductive MarkEdge (t : ℤ) (e : Entry) :
    Mark → Config Result → ℤ → Finset ℤ → Finset ℤ → Mark → Config Result → Prop where
  | pick {σ p x j N} (ht : σ.pool.val t = some (parent mapped (.pick e.1 (some e.2)), p)) :
      MarkEdge t e .ready σ t {x} N (.chosen x (select (some e.2) j))
        (σ.setThr t (parent mapped (.mint e.1 x (select (some e.2) j))) p)
  | mint {σ x c y p r T p'} (ht : σ.pool.val t = some (parent mapped (.mint e.1 x c), p))
      (ha : TAct sem σ.toTbl p (.newlock y (.credential c) r) T p') :
      MarkEdge t e (.chosen x c) σ t {y} {y} (.minted ⟨y, x, c⟩)
        ((σ.withTbl T).setThr t (parent mapped (.fork e.1 ⟨y, x, c⟩)) p')
  | fork {σ w s pc p pp T p'} (ht : σ.pool.val t = some (parent mapped (.fork e.1 w), p))
      (hc : pc ∈ sem (.send wire w.id w.credit (e.1.1 + 1))) (hj : Join pc pp p)
      (ha : TAct sem σ.toTbl pp (.fork s .done) T p') :
      MarkEdge t e (.minted w) σ t {s} {s}
        (.pair w s (.take (.start (decide (e.1.1 = 0)))) (some .take) none)
        ((((σ.setThr s (work w (.take (.start (decide (e.1.1 = 0))))) pc).withTbl T).setThr t
          (tailCode (updated e.1 w.id) .take) p').setTok s .done)
  | parent {w s k l l' o σ B N σ'} (he : TailEdge t (updated e.1 w.id) l σ B N l' σ') :
      MarkEdge t e (.pair w s k (some l) o) σ t B N (.pair w s k l' o) σ'
  | worker {w s k k' l o o' σ B N σ'} (he : WEdge w s k σ B N k' σ')
      (ho : o ≠ none → o' = o) :
      MarkEdge t e (.pair w s k l o) σ s B N (.pair w s k' l o') σ'

/-- Source and target resources are identical until the credential is
minted. No transition needs to be matched at a blocked source worker. -/
def Matched (t : ℤ) (e : Entry) (n : ℕ) (σ τ : Config Result) : Mark → Prop
  | .ready => ∃ p, σ.pool.val t = some (parent mapped (.pick e.1 (some e.2)), p) ∧
      τ = σ.setThr t (parent mapped (.pick e.1 none)) p
  | .chosen x c => ∃ p, σ.pool.val t = some (parent mapped (.mint e.1 x c), p) ∧
      τ = σ.setThr t (parent mapped (.mint e.1 x (.inl n))) p
  | .minted w => Painted w.id (.inl n) σ τ ∧ ∀ p,
      σ.pool.val t = some (parent mapped (.fork e.1 w), p) →
      τ.pool.val t = some (parent mapped (.fork e.1 (capacity w n)), paint w.id (.inl n) p)
  | .pair w s k l _ => Painted w.id (.inl n) σ τ ∧ TailAt τ t (updated e.1 w.id) l ∧
      (k ≠ .blocked → ∀ p, σ.pool.val s = some (work w k, p) →
        τ.pool.val s = some (work (capacity w n) k, paint w.id (.inl n) p))

end SSA.LocalDivergence.Relay
