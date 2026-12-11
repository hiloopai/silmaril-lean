module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Operations
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Reals.Operations

/-! # Interpret the actual typed operands, including methods stored in products -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Core
variable {T : TypeModel} {G : Fragment} {a b : Ty 0}

theorem Prim.valid (isa : Bool) (p : Prim) :
    (view T p.ty).valid (p.run T isa) (p.image T isa) := Proofs.primitive isa p

theorem integerRoot_eq (isa : Bool) (i : Int) : ⌊root isa (i : ℝ)⌋ = integerRoot isa i :=
  Proofs.sq isa i

theorem inspect_valid {M : @Model (D T) G} {I : Refs T G} (ok : Supplies M I) (u : Closed G a) :
    letI := D T
    (view T a).valid (u.value M Fin.elim0) (inspectTerm I u (fun i => i.elim0)) :=
  Proofs.inspect ok u _ _ (fun i => i.elim0)

theorem conditional_valid {a : Ty 0} :
    (view T (.arr .bool (binary a))).valid (fun (b : Bool) x y => if b then x else y) (@conditional T a) := by
  rintro b (_|p) hb x x' hx y y' hy
  · exact (view T a).missing _
  · rw [hb p rfl]; dsimp only [conditional]; cases p.run <;> assumption

variable {t ss} (d : Standard.Linked t ss)
abbrev Obs (u : Closed d.development.world.frag a) := Sample d.prepared.types a (source d u)

def unknown (u : Closed d.development.world.frag a) : Obs d u :=
  ⟨_, (view _ a).missing _⟩

variable {d}

def Binding.sample {p} (m : Binding d p) : Obs d m.term :=
  ⟨p.image d.prepared.types (t == .isabelle), by rw [m.eq]; exact Prim.valid _ p⟩

theorem data_eq {w : Elaboration.World} {E} (h : w.types = E) (hw : w.rules.isSome) :
    @Model.reduct E _ _ w.data (w.runtimeAt h) = @Data.model E := by
  cases h; exact w.dataLaw hw

def sampledData (d : Standard.Linked t ss) (u : Closed Data.fragment a)
    (x : Sample d.prepared.types a (@Term.value _ (D d.prepared.types) _ _ (@Data.model (D d.prepared.types)) u Fin.elim0)) :
    Obs d (u.map d.development.world.data) :=
  ⟨x.val, by
    let _ := D d.prepared.types
    unfold source Term.value
    erw [Term.eval_map, data_eq (types d) (by rw [d.development.files.extension.rules_eq]; rfl)]
    exact x.property⟩

def receive? (u : Closed d.development.world.frag a) (v : Closed d.development.world.frag b)
    (x : Obs d v) : Option (Obs d u) :=
  if h : b = a then
    (Directives.Linker.sameSyntaxWith d.development.world.symbolEq v.erase u.erase).map fun e =>
      ⟨cast (congrArg (Image d.prepared.types) h) x.val, by
        cases h; cases Term.erase_injective e.down; exact x.property⟩
  else none

def data? (d : Standard.Linked t ss) : (a : Ty 0) → (u : Closed d.development.world.frag a) → Option (Obs d u)
  | .arr (.prod a b) _, u =>
    receive? u _ (sampledData d (Data.fst a b) ⟨Prod.fst, fun _ _ h => h.1⟩) <|>
    receive? u _ (sampledData d (Data.snd a b) ⟨Prod.snd, fun _ _ h => h.2⟩)
  | .arr a (.arr b (.prod ..)), u =>
    receive? u _ (sampledData d (Data.pair a b) ⟨Prod.mk, fun _ _ x _ _ y => ⟨x,y⟩⟩)
  | .arr .bool (.arr a _), u =>
    receive? u _ (sampledData d (Data.cond a) ⟨@conditional d.prepared.types a,conditional_valid⟩)
  | _, _ => none

/-- Lift the linked numeral payloads and the discrete integer functions.
This dispatch does not execute functions on the real carrier. -/
def integerInputs (d : Standard.Linked t ss) (u : Closed d.development.world.frag a) : Obs d u :=
  if h : a = N then
    let v := cast (congrArg (Closed _) h) u
    let n : Nat := source d v
    ⟨cast (congrArg (Image d.prepared.types) h.symm) (some n), by cases h; intro i e; cases Option.some.inj e; rfl⟩
  else if h : a = N.arr .nat then
    let f : Nat → Nat := source d (cast (congrArg (Closed _) h) u)
    ⟨cast (congrArg (Image d.prepared.types) h.symm) (Option.map f), by
      cases h; exact Proofs.mapped _ _ (fun _ _ e => congrArg f (eq_of_heq e))⟩
  else if h : a = Ty.nat.arr Z then
    let f : Nat → Int := source d (cast (congrArg (Closed _) h) u)
    ⟨cast (congrArg (Image d.prepared.types) h.symm) (Option.map f), by
      cases h; exact Proofs.mapped _ _ (fun _ _ e => heq_of_eq (congrArg f e))⟩
  else if h : a = N.arr Z then
    let f : Nat → Int := source d (cast (congrArg (Closed _) h) u)
    ⟨cast (congrArg (Image d.prepared.types) h.symm) (Option.map f), by
      cases h; exact Proofs.mapped _ _ (fun _ _ e => heq_of_eq (congrArg f (eq_of_heq e)))⟩
  else if h : a = Z.arr Z then
    let f : Int → Int := source d (cast (congrArg (Closed _) h) u)
    ⟨cast (congrArg (Image d.prepared.types) h.symm) (Option.map f), by
      cases h; exact Proofs.mapped _ _ (fun _ _ e => heq_of_eq (congrArg f (eq_of_heq e)))⟩
  else unknown d u

variable (d)

abbrev Bindings := List (Σ p, Binding d p)

def bindings : Bindings d :=
  prims.filterMap fun p => (binding? d p).map fun b => ⟨p,b⟩

/-- An optional observation of the signed recursive operation, justified
on the same mathematical carrier as the primitive samples. -/
structure Inputs where
  primitives : Bindings d
  power? : Option (Σ v : Closed d.development.world.frag (R.arr (Z.arr R)), Obs d v) := none

instance : Coe (Bindings d) (Inputs d) := ⟨fun bs => {primitives := bs}⟩

def inputs (bs : Inputs d) (r : Ref d.development.world.frag 0) : Obs d (.global r) :=
  let u := Term.global (Γ := Fin.elim0) r
  if let some x := data? d r.type u then x
  else if let some x := bs.primitives.findSome? (fun v => receive? u _ v.2.sample) then x
  else if let some x := bs.power?.bind (fun b => receive? u _ b.2) then x
  else integerInputs d u

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
