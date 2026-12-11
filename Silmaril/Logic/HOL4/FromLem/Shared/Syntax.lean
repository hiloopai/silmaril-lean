module

public import Silmaril.Logic.HOL4.FromLem.Shared.Defs

/-! # Lowering all labeled rows into one polymorphic HOL4 signature -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Shared
open Lem
open Lem.ToHOL.Shared (Row Site Goal collect entries laws goalSite)
open Lem.Standard.VerifiedTargets (Imports includeImports)
open Lem.Elaboration (Build)
open Development.Target (Compilation)

variable {t reg w fs} {b : Build t reg w fs}
variable {O : TypeOps} {B : Library O} {S : Signature O}

abbrev Seen (b : Build t reg w fs) := {k // k ∈ used b}

/-- The linker's symbol comparison is one-sided. Self-recognition on the
finite support suffices to turn a failed comparison there into inequality. -/
def same (b : Build t reg w fs) (x y : Decl b.world.frag) : Option (PLift (x = y)) :=
  match x, y with
  | ⟨s, c⟩, ⟨r, d⟩ =>
    if e : s = r then (b.world.symbolEq r (e ▸ c) d).map fun h =>
      ⟨by cases e; cases h.down; rfl⟩
    else none

def recognized (b : Build t reg w fs) := (used b).all fun x => (same b x x).isSome

def equality (ok : recognized b) : DecidableEq (Seen b) := fun x y =>
  if e : (same b x.val y.val).isSome then
    isTrue (Subtype.ext ((same b x.val y.val).get e).down)
  else isFalse (fun h => e (h ▸ List.all_eq_true.mp ok x.val x.property))

/- One name per resolved scheme and identity. The same declaration
is reused at different instantiations. -/
section
variable (b : Build t reg w fs) [DecidableEq (Seen b)]

def slots : List (Seen b) := (used b).attach.dedup
def index (k : Seen b) : Fin (slots b).length :=
  ⟨(slots b).idxOf k, List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (List.mem_attach _ _))⟩

theorem index_get (k : Seen b) : (slots b).get (index b k) = k :=
  List.getElem_idxOf _

def names := Names.allocate "LemGenerated" (by decide) []
  (fun i : Fin (slots b).length => "lem_decl" ++ toString i.val)

def signature (B : Library O) : Signature O :=
  (names b).signature fun i => (shape B ((slots b).get i).val.1).scheme

def allocate (B : Library O) : Scope b B (signature b B) := fun k =>
  ⟨(names b).key (index b k), shape B k.val.1, by rw [signature, Names.declared, index_get b k]⟩

theorem allocate_inj (B : Library O) : Function.Injective (fun k => (allocate b B k).key) := by
  intro x y eq
  exact (index_get b x).symm.trans
    ((congrArg (slots b).get ((names b).inj eq)).trans (index_get b y))

end

variable {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}

def visible (b : Build t reg w fs) : Core.Fragment :=
  ⟨fun s => {c : b.world.frag.Const s // ⟨s, c⟩ ∈ used b}⟩

def forget (b : Build t reg w fs) : Core.Hom (visible b) b.world.frag := fun _ c => c.val

def covered (b : Build t reg w fs) (r : Core.Ref b.world.frag n) := declaration r ∈ used b

/-- Attach evidence to the resolved symbols. There is no default port. -/
def restrict {d} {Γ : Core.Ctx n d} {a} (x : Core.Term b.world.frag Γ a) (h : OnUses (covered b) x) :
    Core.Term (visible b) Γ a :=
  match x with
  | .var i => .var i
  | .bool v => .bool v
  | .global r => .global (F := visible b) ⟨r.scheme, ⟨r.sym, h⟩, r.args⟩
  | .lam u => .lam (restrict u h)
  | .app u v => .app (restrict u h.1) (restrict v h.2)

theorem forget_restrict (x : Core.Term b.world.frag Γ a) (h : OnUses (covered b) x) :
    (restrict x h).map (forget b) = x := by
  induction x <;> simp [restrict, Core.Term.map, Core.Ref.map, forget, *]
  case lam u ih => exact ih h

variable (L : Scope b B S)

def globals : Globals B (visible b) S n := fun _ r =>
  (ty_subst B r.scheme.body r.args).symm ▸
    (L ⟨⟨r.scheme, r.sym.val⟩, r.sym.property⟩).term (fun i => ty B (r.args i))

def emit {Δ} (x : Core.Term b.world.frag Γ a) (h : OnUses (covered b) x) (v : Slots B Γ Δ) :
    Term S Δ (ty B a) :=
  translateWith (globals L) (restrict x h) v

/-- The ordered, fully instantiated constant leaves of a HOL4 term. -/
def occurrences {Δ : List (Ty O n)} {A} : Term S Δ A → List (Instance O n)
  | .var _ | .bool _ => []
  | .const c _ => [c]
  | .app f x | .eq f x => occurrences f ++ occurrences x
  | .lam _ t | .choice t => occurrences t

/-- One occurrence in its original type-parameter context. -/
def resolved (r : Core.Ref b.world.frag n) (h : covered b r) : Instance O n :=
  let p := L ⟨declaration r, h⟩
  ⟨p.key, p.form.scheme, fun j => ty B (r.args j)⟩

theorem covers (i : Site b) : ∀ r ∈ i.val.2.refs, covered b r :=
  fun _ h => List.mem_flatMap.mpr ⟨_, i.property, List.mem_map_of_mem h⟩

def template (x : Row b.world.frag n) (h : ∀ r ∈ x.refs, covered b r) : Term (n := n) S [] .bool :=
  match x with
  | .goal p => quantify _ fun _ v => emit L p ((Mapping.onUses_iff _ _).mpr h) v
  | .equation p q => quantify _ fun _ v =>
      .eq (emit L p ((Mapping.onUses_iff _ _).mpr (fun r hr => h r (List.mem_append_left _ hr))) v)
        (emit L q ((Mapping.onUses_iff _ _).mpr (fun r hr => h r (List.mem_append_right _ hr))) v)

abbrev Schema (S : Signature O) := Σ n, Term (n := n) S [] .bool

def schema (i : Site b) : Schema S := ⟨_, template L i.val.2 (covers i)⟩

def sentence (i : Site b) (σ : Fin i.val.1 → Ty O 0) : Sentence S :=
  (schema L i).2.subst σ

def compile : Compilation (Schema S) :=
  ⟨(collect b).equations.attach.map fun x =>
      (x.val.1, schema L ⟨x.val.2, List.mem_append_left _ (List.mem_map_of_mem x.property)⟩),
   (collect b).goals.attach.map fun x =>
      (x.val.1, schema L ⟨x.val.2, List.mem_append_right _ (List.mem_map_of_mem x.property)⟩)⟩

def instances (sites : Set (Site b)) : Set (Sentence S) :=
  {p | ∃ i ∈ sites, ∃ σ, sentence L i σ = p}

def presentation : Institution.Presentation (institution O) := ⟨S, instances L (laws b)⟩

variable (M : Core.Interpretation b.world.frag) (N : Model S)

/-- Compare just this application of the declared port. For a tagged
declaration no other argument to the extra function is observed. -/
def Hit (σ : Fin n → Ty O 0) (r : Core.Ref b.world.frag n) :=
  let τ := fun i => (ty B (r.args i)).subst σ
  ∃ h : covered b r, HEq ((L ⟨declaration r, h⟩).read N τ) (M.terms _ r.sym (params N.families τ))

/-- Read the original input table at a primitive's occurrence. The
test uses the actual history injection, also for anonymous selectors. -/
def Implements (I : Core.Interpretation (Imports b.files.extension)) : Prop :=
  ∀ (i : Site b) (u : Core.Ref (Imports b.files.extension) i.val.1)
    (hr : u.map (includeImports b.files.extension) ∈ i.val.2.refs) (σ : Fin i.val.1 → Ty O 0),
    let τ := fun j => (ty B (u.args j)).subst σ
    HEq ((L ⟨_, covers i _ hr⟩).read N τ) (I.terms _ u.sym (params N.families τ))

def Inputs := Implements L N (M.reduct (includeImports b.files.extension))

/-- The constructed model also realizes each used declaration at
instances outside the batch. Candidates need only occurrence agreement. -/
def Represents : Prop :=
  ∀ k τ, HEq ((L k).read N τ) (M.terms _ k.val.2 (params N.families τ))

def Aligned : Prop := ∀ (i : Site b) r, r ∈ i.val.2.refs → ∀ σ, Hit L M N σ r

end Silmaril.Logic.HOL4.FromLem.Shared
