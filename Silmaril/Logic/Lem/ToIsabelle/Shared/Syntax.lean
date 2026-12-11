module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Slots
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
public import Silmaril.Logic.Isabelle.Logics.HOL.Thms
public import Silmaril.Logic.Institution.Faithful

/-! # One HOL signature for the equations and goals of a checked build -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared
open Core Lem.ToHOL
open Elaboration (Build)
open Development.Target (Compilation)
open Institution.Metatheory.HOL (Seq)

/-- Retain both sides of an equality until the common slots have been allocated. -/
inductive Row (F : Fragment) (n : Nat) where
  | equation {d} {Γ : Ctx n d} {a} (x y : Term F Γ a)
  | goal {d} {Γ : Ctx n d} (x : Term F Γ .bool)

variable {F : Fragment} {n d : Nat}

def Row.source : Row F n → Lem.ToHOL.family.Assertion F
  | .equation x y => Lem.ToHOL.equation x y
  | .goal x => Lem.ToHOL.sentence x.close

def Row.refs : Row F n → List (Ref F n)
  | .equation x y => Lem.ToHOL.refs x ++ Lem.ToHOL.refs y
  | .goal x => Lem.ToHOL.refs x

def Row.locals : Row F n → List (Ty n)
  | .equation (Γ := Γ) x y => List.ofFn Γ ++ (domains x ++ domains y)
  | .goal (Γ := Γ) x => List.ofFn Γ ++ domains x

abbrev Entry (F : Fragment) := Σ n, Row F n

def claim (p : Sentence F) : Entry F := ⟨_, .goal p.body⟩

variable {t reg w fs} (b : Build t reg w fs)

/-- Original labels, final symbol identities, frozen goals and ordered equations. -/
def collect : Compilation (Entry b.world.frag) :=
  Compilation.compile b (fun x y => ⟨_, .equation x y⟩) claim

def entries := (collect b).equations.map Prod.snd ++ (collect b).goals.map Prod.snd

abbrev Site := {r // r ∈ entries b}
abbrev Goal := {q // q ∈ b.obligations}
def laws : Set (Site b) := {r | r.val ∈ (collect b).equations.map Prod.snd}

def Goal.ofNamed {k} (q : Shallow.NamedObligation b k) : Goal b :=
  ⟨q.claim, List.mem_of_find?_eq_some q.found⟩

def goalSite (q : Goal b) : Site b :=
  ⟨claim q.val.sentence, List.mem_append_right _
    (List.mem_map_of_mem (f := Prod.snd) (List.mem_map_of_mem (f := fun p => (p.job, claim p.sentence)) q.property))⟩

def Ground := ∀ r ∈ entries b, r.1 = 0

variable {b} (g : Ground b)

def row (i : Site b) : Row b.world.frag 0 := g i.val i.property ▸ i.val.2

def occurrences := (entries b).attach.flatMap (fun i => (row g i).refs)
def locals := (entries b).attach.flatMap (fun i => (row g i).locals)

variable [DecidableEq (Ref b.world.frag 0)]

def layout : Layout 0 := makeLayout (locals g) (occurrences g).dedup
def binding : Binding b.world.frag (layout g) := ⟨(occurrences g).dedup, rfl⟩

section
variable {l : Layout 0} [DecidableEq (Ref F 0)] (B : Binding F l)

def Row.sequent (x : Row F 0) (types : ∀ a ∈ x.locals, Covers l.types a)
    (slots : x.refs ⊆ B.refs) : Seq l.sign :=
  match x with
  | .goal p =>
    (represents_shared B p (fun a ha => types a (List.mem_append_right _ ha)) slots).sequent
      (Fits.empty fun i => types _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  | .equation p q =>
    (represents_shared B p (fun a ha => types a (List.mem_append_right _ (List.mem_append_left _ ha)))
      (List.append_subset.mp slots).1).equation
      (represents_shared B q (fun a ha => types a (List.mem_append_right _ (List.mem_append_right _ ha)))
        (List.append_subset.mp slots).2)
      (Fits.empty fun i => types _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
end

def sequent (i : Site b) : Seq (layout g).sign :=
  (row g i).sequent (binding g)
    (fun _ h => makeLayout_covers (List.mem_flatMap.mpr ⟨i, List.mem_attach _ _, h⟩))
    (fun _ h => List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨i, List.mem_attach _ _, h⟩))

noncomputable def judgment (i : Site b) := Isabelle.HOL.translate (sequent g i)

/-- Only defining equations enter the native theory. -/
noncomputable def presentation : Institution.Presentation (Isabelle.rooms.{0} Isabelle.HOL.Native.theory) :=
  ⟨(layout g).sign, judgment g '' laws b⟩

end Silmaril.Logic.Lem.ToIsabelle.Shared
