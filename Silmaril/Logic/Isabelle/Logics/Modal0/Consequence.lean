module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Laws

@[expose] public section

/-! # Consequence restricted to object sequents -/

namespace Silmaril.Logic.Isabelle.Logics.Modal0

universe u

abbrev Sequent := LK0.Sequent Formula

/-- The same injection as for auxiliary judgments, restricted to object sequents. -/
def quote (s : Sequent) := sentence (judgment s)

/-- A constructor tag or atom index in the quotation. -/
def Encode.tag (n : Nat) := List.replicate n false ++ [true]

def Encode.formulaBits (p : Formula) := (Encode.formula p 0).bits

def Encode.contextBits (L : Context) := (Encode.context L 0).bits

/-- Actual syntax of the repository's modal K institution. -/
def translate (s : Sequent) : Modal.Formula atoms := (Form.sequent s.1 s.2).lower

/-- Fix the valuation and quantify over all worlds in this frame. -/
def globalTruth {k : Frame} (m : Model k) (s : Sequent) : Prop :=
  ∀ v, (translate s).Holds m.val v

abbrev unfolded (k : Frame) := (rooms.{u} (axioms (.regular k))).obj Ground.signature

/-- Exclude exactly the models satisfying the empty object sequent. -/
abbrev ProperModel (k : Frame) :=
  {N : (unfolded.{u} k).Mod // ¬ (unfolded k).Sat N (quote ([], []))}

def pureTruth {k : Frame} (N : ProperModel.{u} k) (s : Sequent) : Prop :=
  (unfolded k).Sat N.val (quote s)

/-- Premises are whole sequents asserted throughout the model. -/
def Entails (k : Frame) (Γ : Set Sequent) (s : Sequent) : Prop :=
  ∀ m : Model k, (∀ t ∈ Γ, globalTruth m t) → globalTruth m s

/-- Quotients by agreement on all sequents. Sentence indices on both sides
are ordered sequents. Model morphisms in these institutions are identities. -/
abbrev kripkeObservations (k : Frame) := Ground.concrete.{u} (@globalTruth k)
abbrev pureObservations (k : Frame) := Ground.concrete.{u} (@pureTruth.{u} k)

def theorems (c : Calculus) : Set Sequent := {s | Proves c (judgment s)}

/-- Formula contexts may repeat or omit the distinguished placeholder. -/
def Form.plug (t : Form (Option Nat)) (p : Formula) : Formula :=
  match t with
  | .atom none => p
  | .atom (some i) => .atom i
  | .bot => .bot
  | .neg t => .neg (t.plug p)
  | .conj t u => .conj (t.plug p) (u.plug p)
  | .disj t u => .disj (t.plug p) (u.plug p)
  | .imp t u => .imp (t.plug p) (u.plug p)
  | .box t => .box (t.plug p)
  | .dia t => .dia (t.plug p)

end Silmaril.Logic.Isabelle.Logics.Modal0
