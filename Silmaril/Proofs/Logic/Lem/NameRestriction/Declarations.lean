module

public import Silmaril.Logic.Lem.NameRestriction.Binders
public import Silmaril.Logic.Lem.Pattern.Occurrence.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Thms

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs
open Core Elaboration Pattern Pattern.Linker

variable {rs : Table} {s : Scope} {w v z : World}
  {ts : Surface.Targets} {b : Surface.Binding Surface.Expr} {pub : Publication} {span : Surface.Span}

private theorem export_after {x} (h : ExportAllowed rs s v x) (f : Extension v z) :
    ExportAllowed rs s z x := by
  unfold ExportAllowed at h ⊢
  cases hv : v.lookup (s.key x) with
  | none => rw [hv] at h; exact h.elim
  | some e => obtain ⟨sig,op⟩ := e; rw [hv] at h; rw [f.lookup hv]; exact h

private theorem pattern_after {d} (h : PatternOK rs s d pub v) (f : Extension v z) :
    PatternOK rs s d pub z := by
  obtain ⟨ts,b,eq,bare,init,names,ok⟩ := h
  exact ⟨ts,b,eq,bare,init,names,fun x hx => export_after (ok x hx) f⟩

theorem pattern {jobs} {code : Code w jobs v} (ok : CodeOK rs code) (after : Extension v z)
    (job : Job.install s ⟨span,.value (.plain ts b)⟩ pub ∈ jobs) (bare : bindingRhs b = none) :
    PatternOK rs s (.value (.plain ts b)) pub z := by
  induction code with
  | done => cases job
  | defn _ _ _ _ _ ih | claim _ _ ih =>
    exact ih ok.2 after ((List.mem_cons.mp job).resolve_left (by simp))
  | install i _ rest ih =>
    rcases List.mem_cons.mp job with eq | more
    · cases eq
      rcases ok.1 with (no | hp) | ⟨_,_,_,_,_,eq,spell,_⟩
      · cases no
      · exact pattern_after hp (rest.extension.comp after)
      · cases eq; rw [bare] at spell; cases spell
    · exact ih ok.2 after more

theorem pattern_binders {I : TypeModel} {O : @Observations I} {F : Fragment} {M : Model F} {a : Ty 0}
    {p : Pat M a} {d hd} {u : Closed F a}
    (ok : PatternOK rs s d (publication p) z) (law : Binds z.frame hd s p u) :
    ∀ o ∈ p.occurrences, Allowed rs o.type o.name := by
  obtain ⟨_,_,_,_,_,_,h⟩ := ok
  obtain ⟨_,_,ex⟩ := law Fin.elim0
  intro o ho
  have mem : (o.name, o.type) ∈ p.scope [] := by
    rw [← p.occurrences_scope]; exact List.mem_map.mpr ⟨o,ho,rfl⟩
  obtain ⟨i,eq⟩ := List.get_of_mem mem
  obtain ⟨op,found,_⟩ := ex i
  have checked := h o.name (List.mem_map.mpr ⟨_,mem,rfl⟩)
  change z.lookup (s.key ((p.scope []).get i).1) = _ at found
  rw [eq] at found
  unfold ExportAllowed at checked
  rw [found] at checked
  have pass : Allowed rs ((p.scope []).ctx i) o.name := checked.2
  rw [Locals.ctx_get] at pass
  change Allowed rs ((p.scope []).get i).2 o.name at pass
  rwa [eq] at pass

private theorem input_names {d src rhs} (ok : PatternOK rs s d pub z)
    (lhs : lhs? s.visible d = some (src,rhs)) : InputNames (n := 0) rs [] Fin.elim0 rhs.val := by
  obtain ⟨ts,⟨head,ann,body⟩,rfl,bare,init,_⟩ := ok
  cases head with
  | function => cases bare
  | value p =>
    unfold lhs? at lhs
    dsimp only at lhs
    split at lhs
    · cases Option.some.inj lhs
      exact (input_iff _).mp ⟨[],init,by simp⟩
    · cases lhs

theorem installed_pattern {rules : Rules} {P : Profile} {d : Surface.DeclNode}
    (ok : PatternOK rs s d pub z) (job : Installed z s ⟨span,d⟩ pub)
    (active : z.rules = some rules) (only : Governed P rules d) :
    ∃ (w : World) (f : Extension w z) (lib : Imports w.frame) (ev : P.Evidence w.frame),
      letI := w.frame.types
      letI := P.observations ev
      ∃ (src : Surface.Pattern) (rhs : Surface.Expr) (a : Ty 0)
        (p : Pat w.frame.runtime a) (hp : p.Linear) (u : Closed w.frag a),
      lhs? s.visible d = some (src,rhs) ∧ (P.resolver ev lib s.visible []).resolve [] src a = .ok ⟨p,hp⟩ ∧
      InputNames (n := 0) rs [] Fin.elim0 rhs.val ∧ Justified w s.visible (child (ps := []) [] rhs u) ∧
      pub = publication p ∧
      Total p ∧ Binds z.frame f.types_eq s p u ∧ ∀ o ∈ p.occurrences, Allowed rs o.type o.name := by
  obtain ⟨w,i,after,_⟩ := job
  obtain ⟨q,h,rule⟩ := i.justified
  let f := i.extension.comp after
  cases Option.some.inj (h.symm.trans (f.rules_eq.symm.trans active))
  rcases rule with bad | ⟨cs,step,children⟩
  · exact (only.direct bad).elim
  obtain ⟨⟨ps,c,used⟩,rfl,decl⟩ := only.children step
  have checked : Justified w s.visible c := children _ (.head _)
  obtain ⟨lib,ev,src,rhs,lhs,hd,a,p,hp,u,res,_,total,published,prem,law⟩ := declaration_after decl after
  let _ := w.frame.types
  let _ := P.observations ev
  have mono : ps = [] := by
    rcases used with mono | ⟨nonempty,_⟩
    · exact mono
    obtain ⟨_,_,_,_,_,_,allowed⟩ := ok
    have ne : (p.scope []) ≠ [] := by intro e; simp [published,publication,e] at nonempty
    let j : Fin (p.scope []).length := ⟨0,List.length_pos_of_ne_nil ne⟩
    obtain ⟨_,_,values⟩ := law (fun _ => ⟨Bool,false⟩)
    obtain ⟨op,found,_⟩ := values j
    have pass := allowed ((p.scope []).get j).1 (by
      simp only [published]; exact List.mem_map.mpr ⟨_,List.get_mem _ j,rfl⟩)
    change z.lookup (s.key ((p.scope []).get j).1) = _ at found
    unfold ExportAllowed at pass
    rw [found] at pass
    exact List.length_eq_zero_iff.mp pass.1
  subst ps
  change c = _ at prem
  rw [prem] at checked
  exact ⟨w,f,lib,ev,src,rhs,a,p,hp,u,lhs,res,input_names ok lhs,checked,published,total,law,
    pattern_binders (published ▸ ok) law⟩

end Silmaril.Logic.Lem.NameRestriction.Proofs
