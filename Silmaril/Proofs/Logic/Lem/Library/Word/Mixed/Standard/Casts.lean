module

public import Silmaril.Logic.Lem.Library.Word.Mixed.Standard.Casts.Defs
import Silmaril.Logic.Lem.Library.Word.Mixed.Thms
import all Silmaril.Logic.Lem.CrossTarget.Defs
import all Silmaril.Logic.Lem.Library.Word.Mixed.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.Repr

public section
namespace Silmaril.Logic.Lem.Library.Word.Mixed.Proofs
open Core Shallow Elaboration

private abbrev F := Fragment.mk fun _ => Unit
private abbrev sc := (Symbol.sized .signExtend).scheme
private abbrev dict : Scheme := ⟨0, .prod .nat .bool⟩

private def dst (wide : Bool) : String := if wide then "ty16" else "ty7"

private def factory (wide : Bool) : Option Key := do
  let m ← client.val[1]?
  let d ← m.decls.find? fun d => match d.val with
    | .instanceDef _ _ cls ⟨_, .app ty []⟩ _ => components cls == ["Size"] && components ty == [dst wide]
    | _ => false
  return ["Machine_word", Classes.Adapter.factoryName d.span]

-- Preserve the actual substitution under the polymorphic primitive.
-- The two casts have the same plain scheme.
private def shape : Inference.Expr F 0 :=
  .lam (.app (.global (s := SizeOp.signExtend.qualified.plain) ()) (.var 0))

private def candidate (wide : Bool) : Option (Fin 2 → Ty 0) := do
  let v ← Inference.infer Fin.elim0 shape (scheme wide).body
  let .lam _ (.app (.global r) (.var _)) := v.link Ty.param (fun _ => .bool) | none
  if h : r.scheme.arity = 2 then return h ▸ r.args else none

private def params (D : TypeModel) (wide : Bool) : TyEnv 2 :=
  let σ := (candidate wide).get (by cases wide <;> lem_rfl)
  fun i => @Ty.denote _ D Fin.elim0 (σ i)

private def nullary (D : TypeModel) (wide : Bool) : TyEnv 0 :=
  let a : Ty 0 := indexTy (dst wide)
  let τ := (Classes.matchArgs ⟨0, a⟩ a).get (by cases wide <;> lem_rfl)
  fun i => @Ty.denote _ D Fin.elim0 (τ i)

private abbrev Box := (α : Type) × α
private def boxed {α : Type} (x : α) : Box := ⟨α, x⟩
private def getAt (w : Frame) (s : Scheme) (k : Key) : Option (w.frag.Const s) := do
  let ⟨ty,x⟩ ← w.lookup k
  if h : ty = s then some (h ▸ x) else none

private def call (w : Frame) {D} (hd : w.types = D) (wide sign : Bool) : Option Box :=
  let M := w.runtimeAt hd
  (factory wide).bind fun k => (getAt w dict k).bind fun a =>
    (getAt w sc (external sign).key).map fun f =>
      boxed (M sc f (params D wide) (M dict a (nullary D wide)))

private def read {t} (d : Standard.Linked t sources) (wide sign : Bool) :=
  (Shallow.value? d.development ["Client", name wide sign] (scheme wide)).map fun x =>
    (x.key, boxed (x.apply Fin.elim0))

private def invoke {t} (d : Standard.Linked t sources) (wide sign : Bool) :=
  (call d.development.world.frame d.development.files.extension.types_eq wide sign).map
    fun x => (["Client", name wide sign], x)

-- Reduce the linker once across the four lookups. Packaging the result
-- with its carrier avoids reducing finite cardinalities.
private def grid (g : Bool → Bool → Option (Key × Box)) :=
  ((g false false, g false true), (g true false, g true true))

private noncomputable def checked (b : Backend) :=
  (Standard.linkFiles b.target client.val (profile := options b.target)).map fun u =>
    (⟨u.1, client.val, client.property, u.2⟩ : Standard.Linked b.target sources)

set_option maxRecDepth 60000 in
private theorem table (b : Backend) :
    (checked b).toOption.map (fun d => grid (read d)) =
    (checked b).toOption.map (fun d => grid (invoke d)) := by
  cases b <;> lem_rfl

private theorem both (base : TypeModel) (wide : Bool) (a : Nat × Bool) :
    boxed (SizeOp.meaning selected.profile base .signExtend (params (selected.profile.types base) wide) a) =
        boxed (operation wide true) ∧
    boxed (SizeOp.meaning selected.profile base .zeroExtend (params (selected.profile.types base) wide) a) =
        boxed (operation wide false) := by
  cases wide <;> constructor <;> lem_rfl

private theorem get_eq {w : Frame} {s k f} (found : w.lookup k = some ⟨s,f⟩) :
    getAt w s k = some f := by simp [getAt, found]

private theorem call_eq {b : Backend} (base : TypeModel) {w : Frame} {D} (hd : w.types = D)
    (wide sign : Bool) (realized : (external sign).Realized b selected.profile base w)
    (present : (call w hd wide sign).isSome) :
    call w hd wide sign = some (boxed (operation wide sign)) := by
  obtain ⟨same,c,found,law⟩ := realized
  have eq := hd.symm.trans same
  cases eq
  cases sign <;>
    simp only [external, Bool.false_eq_true, ↓reduceIte] at found law
  all_goals
    unfold call at present ⊢
    cases hf : factory wide with
    | none => simp [hf] at present
    | some k =>
      cases ha : getAt w dict k with
      | none => simp [hf, ha] at present
      | some x =>
        simp only [ha, external, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        have hg : getAt w sc _ = some c := get_eq found
        erw [hg, Option.map_some]
        erw [law]
        have principle := both base wide (w.runtimeAt hd dict x (nullary (selected.profile.types base) wide))
        first | exact congrArg some principle.1 | exact congrArg some principle.2

private theorem runs (b : Backend) :
    checked b = Standard.linkSources b.target sources (profile := options b.target) := by
  unfold checked Standard.linkSources
  split
  · rename_i _ he; cases he.symm.trans client.property
  · rename_i _ he; cases Except.ok.inj (he.symm.trans client.property)
    cases Standard.linkFiles b.target client.val (profile := options b.target) <;> rfl

private theorem call_site {b : Backend} {d : Standard.Linked b.target sources}
    (ok : Standard.linkSources b.target sources (profile := options b.target) = .ok d)
    (wide sign : Bool) : read d wide sign = invoke d wide sign := by
  have h := table b
  rw [runs, ok] at h
  obtain ⟨hn, hw⟩ := Prod.mk.inj (Option.some.inj h)
  cases wide <;> cases sign
  · exact (Prod.mk.inj hn).1
  · exact (Prod.mk.inj hn).2
  · exact (Prod.mk.inj hw).1
  · exact (Prod.mk.inj hw).2

private theorem meaning {t} {d : Standard.Linked t sources} {wide sign} {x : CastValue d wide sign}
    (eq : HEq (x.apply Fin.elim0) (operation wide sign)) : CastMeaning d wide sign x := by
  let _ := d.prepared.types
  let a := d.development
  let M := a.world.runtimeAt a.files.extension.types_eq
  let r : Ref a.world.frag 0 := ⟨scheme wide, x.symbol, Ty.param⟩
  have ev : HEq (r.eval M Fin.elim0) (x.apply Fin.elim0) := cast_heq _ _
  refine ⟨eq, ?_, ?_⟩
  · intro V; rw [HOL4.FromLem.Family.read_eq]; exact ev.trans eq
  · erw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, Equiv.symm_apply_apply]
    exact ev.trans eq

theorem standard_casts (b : Backend) :
    ∃ d : Standard.Linked b.target sources,
      Standard.linkSources b.target sources (profile := options b.target) = .ok d ∧
      ∀ wide sign, ∃ x : CastValue d wide sign,
        Shallow.value? d.development ["Client", name wide sign] (scheme wide) = some x ∧
        x.key = ["Client", name wide sign] ∧ CastMeaning d wide sign x := by
  obtain ⟨d, ok, facts⟩ := Mixed.standard b
  refine ⟨d, ok, ?_⟩
  intro wide sign
  obtain ⟨h, finds⟩ := facts sign
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (finds wide)
  have matched := call_site ok wide sign
  unfold read invoke at matched
  rw [hx, Option.map_some] at matched
  obtain ⟨v, found, eq⟩ := Option.map_eq_some_iff.mp matched.symm
  have val := call_eq d.prepared.types d.development.files.extension.types_eq wide sign h
    (Option.isSome_iff_exists.mpr ⟨v, found⟩)
  rw [found] at val
  obtain ⟨key, ev⟩ := Prod.mk.inj eq.symm
  exact ⟨x, hx, key, meaning (Sigma.mk.inj (ev.trans (Option.some.inj val))).2⟩

private theorem different (wide : Bool) : operation wide true = operation wide false ↔ wide = false := by
  cases wide with
  | false =>
    simp only [iff_true, operation, Bool.false_eq_true, ↓reduceIte]
    funext x
    apply BitVec.signExtend_eq_setWidth_of_le
    rw [dimindex.size 8 (by decide) rfl, dimindex.size (dest false) (by decide) rfl]
    decide
  | true =>
    simp only [Bool.true_eq_false, iff_false]
    intro eq
    obtain ⟨s,u⟩ := Mixed.byte130 Clients.hol
    rw [Mixed.value_eq, eq] at s
    rw [Mixed.value_eq] at u
    cases s.symm.trans u

theorem standard_eq_iff {b : Backend} {d : Standard.Linked b.target sources}
    (ok : Standard.linkSources b.target sources (profile := options b.target) = .ok d) (wide : Bool) :
    ∃ (x : CastValue d wide true) (y : CastValue d wide false),
      Shallow.value? d.development ["Client", name wide true] (scheme wide) = some x ∧
      Shallow.value? d.development ["Client", name wide false] (scheme wide) = some y ∧
      (x.apply Fin.elim0 = y.apply Fin.elim0 ↔ wide = false) := by
  obtain ⟨a,r,facts⟩ := standard_casts b
  cases Except.ok.inj (ok.symm.trans r)
  obtain ⟨x, hx, _, h⟩ := facts wide true
  obtain ⟨y, hy, _, i⟩ := facts wide false
  refine ⟨x, y, hx, hy, ?_⟩
  rw [← different]
  constructor
  · intro eq; exact eq_of_heq (h.1.symm.trans ((heq_of_eq eq).trans i.1))
  · intro eq; exact eq_of_heq (h.1.trans ((heq_of_eq eq).trans i.1.symm))

open CrossTarget

private noncomputable def bothLinks : Check Bool :=
  (checked Clients.hol).bind fun h => (checked .isabelle).bind fun i =>
    .ok ((compare h i).isOk && h.prepared.layouts.isEmpty && i.prepared.layouts.isEmpty)

set_option maxRecDepth 60000 in
private theorem works : bothLinks = .ok true := by lem_rfl

theorem joint : ∃ d : CrossTarget.Linked sources,
    CrossTarget.linkSources sources (profile := options) = .ok d ∧
      d.hol.prepared.layouts = d.isa.prepared.layouts := by
  obtain ⟨h,ok,_⟩ := Mixed.standard Clients.hol
  obtain ⟨i,on,_⟩ := Mixed.standard .isabelle
  have e := works
  unfold bothLinks at e
  rw [runs, runs, ok, on] at e
  have eq := Except.ok.inj e
  simp only [Bool.and_eq_true, List.isEmpty_iff] at eq
  let d : CrossTarget.Linked sources := ⟨h,i,(compare_iff h i false).mp eq.1.1⟩
  exact ⟨d, (CrossTarget.linkSources_iff d _ _).mpr ⟨ok, on⟩, eq.1.2.trans eq.2.symm⟩

private theorem lookup {b : Backend} {d : Standard.Linked b.target sources}
    (ok : Standard.linkSources b.target sources (profile := options b.target) = .ok d) (wide sign : Bool) :
    ∃ f : (world d).frag.Const (scheme wide),
      (world d).lookup ["Client", name wide sign] = some ⟨scheme wide, f⟩ ∧
        HEq ((world d).runtimeAt d.development.files.extension.types_eq _ f Fin.elim0) (operation wide sign) := by
  obtain ⟨a,r,h⟩ := standard_casts b
  cases Except.ok.inj (ok.symm.trans r)
  obtain ⟨x,_,key,ev⟩ := h wide sign
  exact ⟨x.symbol, (congrArg (world d).lookup key.symm).trans x.found, ev.1⟩

variable {d : CrossTarget.Linked sources} (ok : CrossTarget.linkSources sources (profile := options) = .ok d)
include ok in
theorem cast_binding (wide sign : Bool) :
    ∃ x : (castFragment d).Const (scheme wide), x.key = ["Client", name wide sign] := by
  obtain ⟨h,i⟩ := CrossTarget.runs ok
  obtain ⟨a,hl,_⟩ := lookup (b := Clients.hol) h wide sign
  obtain ⟨b,il,_⟩ := lookup (b := .isabelle) i wide sign
  exact ⟨⟨_,.inl ⟨wide,sign,rfl⟩,a,b,hl,il⟩,rfl⟩

include ok in
theorem primitive_binding (sign : Bool) :
    ∃ x : (castFragment d).Const (external sign).scheme, x.key = (external sign).key := by
  obtain ⟨h,i⟩ := CrossTarget.runs ok
  have provided : Agreement.portable d (external sign) :=
    ⟨Mixed.supplied (b := Clients.hol) h sign, Mixed.supplied (b := .isabelle) i sign, fun _ => trivial⟩
  obtain ⟨x, key⟩ := Agreement.binding d provided
  exact ⟨⟨x.key, .inr x.allowed, x.hol, x.isa, x.left, x.right⟩, key⟩

private theorem across {u : World} {D E : TypeModel}
    (h : u.types = D) (g : u.types = E) {s} (c : u.frag.Const s) (δ : TyEnv s.arity) :
    HEq (u.runtimeAt h s c δ) (u.runtimeAt g s c δ) := by cases h; cases g; rfl

include ok in
private theorem agree {D : TypeModel} (hu : (world d.hol).types = D) (hv : (world d.isa).types = D)
    (s) (c : (castFragment d).Const s) (δ : TyEnv s.arity) :
    (world d.hol).runtimeAt hu s c.hol δ = (world d.isa).runtimeAt hv s c.isa δ := by
  rcases c with ⟨k, allowed, x, y, l, r⟩
  rcases allowed with client | primitive
  swap
  · exact Agreement.value d hu hv (Agreement.size_eq d ok) s ⟨k,primitive,x,y,l,r⟩ δ
  obtain ⟨wide,sign,rfl⟩ := client
  obtain ⟨h,i⟩ := CrossTarget.runs ok
  obtain ⟨a,hl,ha⟩ := lookup (b := Clients.hol) h wide sign
  obtain ⟨b,il,ib⟩ := lookup (b := .isabelle) i wide sign
  cases Option.some.inj (l.symm.trans hl)
  cases Option.some.inj (r.symm.trans il)
  have z : δ = Fin.elim0 := funext fun j => j.elim0
  rw [z]
  apply eq_of_heq
  exact (across hu _ _ _).trans (ha.trans (ib.symm.trans (across _ hv _ _)))

include ok in
theorem reduct_casts :
    (Development.runtime (world d.hol)).reduct (toHOL : Hom (castFragment d) _) =
      (Development.runtime (world d.isa)).reduct toIsa := by
  obtain ⟨a,r,eq⟩ := joint
  cases Except.ok.inj (ok.symm.trans r)
  have same := d.types_eq ok eq
  exact Agreement.reduct_of_values d rfl same.symm (agree ok rfl same.symm)

include ok in
theorem entails_casts (ps : Set (Sentence (castFragment d))) (q : Sentence (castFragment d))
    (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj d.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' (Sentence.map toHOL '' ps)) (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
    (Development.isabelle.I.obj d.isa.signature).Entails
      (ToIsabelle.translate '' (Sentence.map toIsa '' ps)) (ToIsabelle.translate (q.map toIsa)) := by
  obtain ⟨a,r,eq⟩ := joint
  cases Except.ok.inj (ok.symm.trans r)
  have same := d.types_eq ok eq
  exact d.entails_agree rfl same.symm toHOL toIsa (agree ok rfl same.symm) ps q V

end Silmaril.Logic.Lem.Library.Word.Mixed.Proofs
