module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Meaning
public import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Symbolic.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified.Proofs
open Source (Signature Locals ctx)
open Source.Meaning (values Reads)
open Source.Meaning.Varying (atModel)
open Core (TypeModel TyEnv)
open Elaboration (World Namespace)
variable {s : Signature} {w : World} {notes : List Note} {ns : Namespace} {ds : List (Need s)}
  {ν : Assignment s.params.sizes.length} {T : TypeModel} (hd : w.types = Vector.types T)
  (ok : Satisfies s.scheme.ranges ν) {ls : Locals s} {a k : s.params.Ty} {e : Surface.ExprNode}
  {v : Expr w.frag s.scheme.ranges (ctx ls) a}

private theorem position {p : Classes.Requirement s.params.types.length} {u}
    (h : Adapter.Constrained.position (Need.slots ds) ls p = some u) :
    ∃ i : Fin ds.length, ds.get i = .ordinary p ∧ ds.length ≤ ls.length ∧
      u.val.val + i.val + 1 = ls.length ∧ ls.get u.val = (ds.get i).slot := by
  unfold Adapter.Constrained.position at h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, len, h⟩ := Option.bind_eq_some_iff.mp h
  have enough : ds.length ≤ ls.length := by simpa [guard, Need.slots] using len
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  have uj := congrArg (fun x => x.val.val) (Option.some.inj h)
  have atJ := (List.finIdxOf?_eq_some_iff.mp hj).1
  have lt : j.val < ds.length := by simpa [Need.slots] using j.isLt
  let i : Fin ds.length := ⟨j.val, lt⟩
  have hp : ds.get i = .ordinary p := by
    change ((Need.slots ds).order)[j.val] = some p at atJ
    simp only [Need.slots, List.getElem_map] at atJ
    change ds[j.val] = _
    cases e : ds[j.val] <;> simp [e] at atJ; rw [atJ]
  exact ⟨i, hp, enough, by dsimp only [i] at *; omega, by rw [hp]; exact u.property⟩

theorem ordinary_binding {p : Classes.Requirement s.params.types.length} {u}
    (h : Adapter.Constrained.bindings (Need.slots ds) ls ν p = some u) :
    ∃ i : Fin ds.length, ds.get i = .ordinary p ∧ ds.length ≤ ls.length ∧
      u.val.val + i.val + 1 = ls.length ∧ ls.get u.val = (ds.get i).slot := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact position hi

theorem arguments_installed {p : Surface.Path} (u : Head w notes ns p s) (ν : Assignment s.params.sizes.length)
    (args : Arguments [] ls u ν) (i : u.Index) : Use.InstalledInput u ν (u.need i) := by
  have x := args i
  generalize u.need i = a at x ⊢
  cases a with
  | length path j dict =>
    cases x with
    | factory k sc sym h l t => exact ⟨k, sc, sym, h, l, t⟩
    | localVar _ h _ => obtain ⟨j, _⟩ := h; exact j.elim0
  | ordinary r =>
    refine ⟨x.source, x.dict.tree, x.dict.selected, List.eq_nil_iff_forall_not_mem.mpr ?_⟩
    intro y hy
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (x.dict.bound y hy)
    obtain ⟨j, _⟩ := ordinary_binding hz
    exact j.elim0

theorem ordered {m l g src} (h : Constraints g s src ds)
    (τ : Fin s.params.types.length → Ty m l) (σ : Fin s.params.sizes.length → Core.NumExpr l) (ν : Assignment l)
    {A : String → Core.Ty m} {N : String → Nat}
    (types : ∀ i, A (s.params.types.get i) = (τ i).erase ν)
    (sizes : ∀ i, N (s.params.sizes.get i) = (σ i).eval ν) :
    src.map (g.input A N) = ds.map (fun r => some (inputType τ σ ν r)) := by
  induction h with
  | nil => rfl
  | cons hc _ name _ ih =>
    simp only [List.map_cons, ih, Lookup.input, hc, Option.map_some, ← name, sizes, inputType, length_layout]
    rfl
  | ordinary hc _ name _ ih =>
    simp only [List.map_cons, ih, Lookup.input, hc, Option.map_some, ← name, types, inputType, type_layout]
    rfl

theorem reads_varying (h : Source.LowersIn (resolution w notes ns ds) ls e v k) :
    Source.Meaning.Varying.Reads (w := w.frame) hd ns ok (Projects ds w)
      (fun M => Form.value (ns := ns) (notes := notes) (ds := ds) (ok := ok) (atModel (w := w.frame) hd M))
      ls e v := by
  apply Source.Meaning.Varying.read_using (w := w.frame) (gs := resolution w notes ns ds)
    (fun _ _ _ valid => valid.1.reference) (fun _ _ _ _ _ valid => valid) _ h
  intro xs p a t free valid
  cases valid with
  | mk u args =>
    let tag := Form.ref (ds := ds) (ok := ok) u (args ν ok) free
    exact ⟨.form (.inr (.inr (.inr (.inr tag)))) (fun i => i.elim0),
      fun M _ _ δ ρ => (u.correct ν ok (args ν ok) (atModel (w := w.frame) hd M) δ ρ).symm⟩
  | ordinary c ref has =>
    have use : Adapter.Constrained.Inserted c.scope (Need.slots ds) xs p ref.head.type ref.expr :=
      .mk ref.head ref.refers (fun ν ok => (ref.at ν ok).property)
    obtain ⟨op, eq⟩ := Source.Meaning.Methods.of_inserted free use ok
    obtain ⟨site, _⟩ := c.known
    refine ⟨.form (.inr (.inr (.inr (.inr (.ordinary c op))))) (fun i => i.elim0), fun M valid _ δ ρ => ?_⟩
    have hdata := (Source.Meaning.Varying.data_at (w := w.frame) hd M).mpr (valid has (by simp [site.enabled]))
    exact eq _ _ hdata δ ρ _

theorem reads (h : Source.LowersIn (resolution w notes ns ds) ls e v k) :
    Reads w.lookup ns (w.runtimeAt hd) ok (values (w := w.frame) (ns := ns) hd ok
      (Form.value (ns := ns) (notes := notes) (ds := ds) (ok := ok) (w.runtimeAt hd))) ls e v := by
  exact (reads_varying hd ok h).at w.runtime (fun _ on => w.dataLaw on)
    (Source.Meaning.Varying.runtime_payloads (w := w.frame) ν ok v)

theorem curry_eval (M : @Core.Model (Vector.types T) w.frag) (δ : TyEnv s.params.types.length)
    (ds : List (Need s)) (ls : Locals s) (u : Expr w.frag s.scheme.ranges (ctx (locals ls ds)) a)
    (ρ : @Core.Env _ _ (Vector.types T) δ (ctx ls ν)) :
    curry ν δ ls a ds (fun xs => u.eval M ν ok δ xs) ρ = (abstract ls a ds u).eval M ν ok δ ρ := by
  let _ := Vector.types T
  induction ds generalizing ls with
  | nil => rfl
  | cons b ds ih => funext x; exact ih (b.slot :: ls) u (ρ.push x)

variable {scope : Elaboration.Scope} {x : String} {rhs : Surface.Expr}

theorem source (b : Body w notes scope x rhs) :
    ∃ t : RHS w notes scope.visible b.sig, t.source = rhs ∧ ∀ ν ok δ,
      denote hd t ν ok δ = b.term.eval (w.runtimeAt hd) ν ok δ (fun i => i.elim0) := by
  let trees := fun ν ok => (reads hd (ν := ν) ok b.checked.lowers).choose
  refine ⟨⟨rhs, b.inhabited, trees⟩, rfl, fun ν ok δ => ?_⟩
  have eq := funext ((reads hd ok b.checked.lowers).choose_spec δ)
  exact (congrArg (fun f => curry ν δ [] _ b.sig.needs f (fun i => i.elim0)) eq).trans
    (curry_eval ok (w.runtimeAt hd) δ b.sig.needs [] b.checked.term (fun i => i.elim0))

end Silmaril.Logic.Lem.Numeric.Class.Qualified.Proofs
