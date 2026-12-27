import LeanKernel.ApproxFeature
import LeanKernel.Moving
import LeanKernel.Parting
import LeanKernel.Repeats
import LeanKernel.Resized
import LeanKernel.Setback
import Proofs.Joining
import Proofs.Setback

/-!
# Distinct body names

The statements concern body names, in the order of the part. Several faces
of one solid can carry the name of the same feature.

## Main statements

* `splitNames` covers a single cut, declared cuts and cuts by several tools.
* `copyNames` covers every pattern and both modes of the mirror.
* `movedNames` covers copies that are shifted or turned, and bodies that are moved, scaled or made thicker.
* `addedNames` covers parts built by appending a solid or a recipe.
* `editedNames` covers work on existing bodies, including a supplied callback.
* `solidNames` covers operations that make bodies from one solid.
* `machinedNames` covers operations on the material of existing bodies.
* `listNames` covers the underlying cut and overlap check.
* `resolveRecipes`, `distinguishRecipes` and `cutListRecipes` say which bodies get the names.
-/

namespace LeanKernel.Spec

/-- Every successful result names each body individually. -/
def namedResult (r : Res Bodies) : Prop := ∀ c, r = .ok c → c.names.Nodup

/-- Each kind of split takes parts with distinct names to parts with distinct names. -/
def splitNames : Prop :=
  ∀ (b : Bodies), b.names.Nodup →
    ∀ (s : Solid) (tool : Cutter) (tools : List (String × Cutter)) (l : List String) (f : String),
      namedResult (b.split tool l f) ∧ (b.splitAs s f l).names.Nodup ∧
      namedResult (b.splitEach tools l f)

/-- Copying includes linear and circular patterns, six ways, and mirrors. -/
def copyNames : Prop :=
  ∀ (b : Bodies), b.names.Nodup →
    ∀ (p : Pattern) (only without : List String) (f : String) (plane : FaceFrame) (keep : Bool),
      namedResult (b.copied p only without f) ∧ namedResult (b.mirrored plane only keep f)

/-- A copy that a shift or a turn puts beside the bodies gets a name that none of them has. Bodies that are moved, scaled or offset in place keep
their names. -/
def movedNames : Prop :=
  ∀ (b : Bodies), b.names.Nodup →
    ∀ (c : Copy) (shift : Shift) (axis : Axis) (angle : Rat) (k t : Surd) (centre : P3) (only : List String) (keep rounded : Bool) (f : String),
      namedResult (b.putBeside c only f) ∧ namedResult (b.putAt c only keep f) ∧
      namedResult (b.translated shift only keep f) ∧ namedResult (b.rotated axis angle only keep f) ∧
      namedResult (b.duplicated shift only f) ∧ namedResult (b.duplicatedAround axis angle only f) ∧
      namedResult (b.scaledAbout k centre only) ∧ namedResult (b.offsetBy t only rounded)

/-- An explicit new body needs a name of its own. -/
def addedNames : Prop :=
  ∀ (b : Bodies), b.names.Nodup → ∀ (f : String) (s : Solid) (x : Loft.Built),
    namedResult (b.beside f x) ∧ namedResult (b.withBody s f) ∧ namedResult (b.withBody x f)

/-- Changes by name and selections preserve uniqueness. A callback can choose names. -/
def editedNames : Prop :=
  ∀ (b : Bodies), b.names.Nodup →
    ∀ (l : List String) (n : String) (s : Solid) (change : Solid → Res Solid)
      (act : Body → Solid.Seen × Exactness → Res Body),
      namedResult (b.onEach l change) ∧ namedResult (b.on n change) ∧
      namedResult (b.keep l) ∧ namedResult (b.without l) ∧ namedResult (b.met s l act) ∧
      namedResult (Named.called n b)

/-- Parts made directly from one solid or one exact recipe also have distinct names. -/
def solidNames : Prop :=
  ∀ (s new : Solid) (x : Loft.Built) (tool : Cutter) (tools : List (String × Cutter))
    (p : Pattern) (without : List String) (f : String) (plane : FaceFrame),
    (s.bodies f).names.Nodup ∧ namedResult (Res.whole (.ok s)) ∧
    namedResult (s.withBody new f) ∧ namedResult (s.split tool f) ∧
    namedResult (x.split tool f) ∧ namedResult (s.splitEach tools f) ∧
    namedResult (s.copiedApart p without f) ∧ namedResult (s.mirroredApart plane f) ∧
    namedResult (x.bodies f) ∧ namedResult (x.withBody new f) ∧ namedResult (x.withBody x f)

/-- Operations that cut, drill, repeat a cut or set faces back cannot introduce
duplicate names. A pattern here ranges over every direction and count. -/
def machinedNames : Prop :=
  ∀ (b : Bodies), b.names.Nodup →
    ∀ (l only without : List String) (n f : String) (s : Solid) (tools : List Solid)
      (plane : FaceFrame) (face : FacePick) (places : List Solid.P2) (hole : Hole)
      (flip : Bool) (p : Pattern) (d : Surd),
      namedResult (b.cutBy s only n) ∧ namedResult (b.keptIn s only n) ∧
      namedResult (b.joinTo n s f) ∧ namedResult (b.cutByEach tools only n) ∧
      namedResult (b.drilled plane places hole flip only n) ∧
      namedResult (b.drilledOn face places hole only n) ∧
      namedResult (b.repeated l p only without n) ∧ namedResult (b.setback l d only)

/-- The cut of a single body and the overlap check on copies also preserve
distinct names on the lists they return. -/
def listNames : Prop :=
  (∀ (x : Body) (t : Solid) (l : List Carried) (f : String) (xs : List Body),
    x.cut t l f = .ok xs → (xs.map Body.name).Nodup) ∧
  (∀ (ps : List (Body × Bool)) (remarks : List String) (xs : List Body), (ps.map (·.1.name)).Nodup →
    Bodies.apart ps remarks = .ok xs → (xs.map Body.name).Nodup)

/-- Assigning new names preserves the whole ordered list of bodies, names aside. -/
def resolveRecipes : Prop :=
  ∀ (old : List String) (l : List (Body × Bool)),
    List.Forall₂ (fun x y => y.1 = { x.1 with name := y.1.name }) l (Bodies.resolve old l)

/-- Distinguishing copies and final cut pieces changes only their names. -/
def distinguishRecipes : Prop :=
  ∀ (old : List String) (l : List (Body × Bool)),
    List.Forall₂ (fun x y => y.1 = { x.1 with name := y.1.name }) l (Bodies.distinguish old l)

/-- Giving the halves their names leaves the order and every other field unchanged. -/
def cutListRecipes : Prop :=
  ∀ (old : List String) (gs : List (List Body)),
    List.Forall₂ (fun x y => y = { x with name := y.name }) gs.flatten (Bodies.cutList old gs)

/-- A renamed body has the same recipe and the same saved computations. -/
theorem resolveRecipes_holds : resolveRecipes :=
  fun old l => (Bodies.resolve_spec old l).2.imp fun _ _ h => h.2.1

/-- The assignment of names before checking copies preserves each body. -/
theorem distinguishRecipes_holds : distinguishRecipes := Bodies.distinguish_order

/-- Settling the names of halves preserves the bodies in the order of the split. -/
theorem cutListRecipes_holds : cutListRecipes := Bodies.cutList_order

private theorem bound {α β : Type} {x : Res α} {f : α → Res β} {y : β}
    (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩

private theorem split_ok {b : Bodies} (nd : b.names.Nodup) (tool : Cutter) (l : List String)
    (f : String) : namedResult (b.split tool l f) := by
  intro c h
  obtain ⟨_, _, _, gs, _, _, _, hc, shape⟩ := splitBodies_holds b c tool l f h
  unfold Bodies.names
  rw [hc]
  refine Bodies.cutList_nodup _ nd (shape.imp fun x g w => ?_)
  obtain ⟨k, rfl | rfl⟩ := w
  · intro _
    exact congrArg (fun n => [n]) (markedBody_holds x k).1
  · simp [Body.halves]

private theorem each_ok (b : Bodies) (ts : List (String × Cutter)) (l : List String)
    (f : String) : namedResult (b.splitEach ts l f) := by
  intro c h
  unfold Bodies.splitEach at h
  obtain ⟨_, _, h⟩ := bound h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bound h
  cases h
  unfold Bodies.names
  rw [List.map_map]
  exact Bodies.distinguish_nodup _ _

/-- All three ways to cut a part have distinct output names. -/
theorem splitNames_holds : splitNames := by
  intro b nd s tool tools l f
  refine ⟨split_ok nd tool l f, ?_, each_ok b tools l f⟩
  unfold Bodies.names
  rw [splitAsBodies_holds]
  apply Bodies.cutList_nodup _ nd
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro x _
  split
  · simp [Body.halves]
  · exact fun _ => rfl

private theorem apart_ok {ps : List (Body × Bool)} {remarks : List String} {xs : List Body}
    (nd : (ps.map (·.1.name)).Nodup) (h : Bodies.apart ps remarks = .ok xs) :
    (xs.map Body.name).Nodup := by
  unfold Bodies.apart at h
  obtain ⟨_, _, h⟩ := bound h
  cases h
  rw [List.map_map]
  refine (show ∀ ys : List String, ys = ps.map (·.1.name) → ys.Nodup from
    fun ys eq => eq.symm ▸ nd) _ ?_
  apply List.map_congr_left
  intro p _
  exact (markedBody_holds p.1 _).1

/-- A cut replaces one body by itself or by two distinctly named halves.
Checking that copies do not overlap leaves their names in place. -/
theorem listNames_holds : listNames := by
  refine ⟨?_, fun _ _ _ => apart_ok⟩
  intro x t l f xs h
  rcases cutBody_holds x t l f xs h with rfl | rfl
  · exact List.nodup_singleton _
  · exact Bodies.halves_nodup ..

private theorem copied_ok (b : Bodies) (p : Pattern) (only without : List String) (f : String) :
    namedResult (b.copied p only without f) := by
  intro c h
  simp only [Bodies.copied, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bound h
  obtain ⟨_, _, h⟩ := bound h
  obtain ⟨_, _, h⟩ := bound h
  obtain ⟨_, ha, h⟩ := bound h
  cases h
  exact apart_ok (Bodies.distinguish_nodup _ _) ha

private theorem same_names {b c : Bodies} (nd : b.names.Nodup)
    (h : List.Forall₂ (fun x y => y.name = x.name) b.list c.list) : c.names.Nodup := by
  have eq : b.names = c.names := by
    unfold Bodies.names
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.imp fun _ _ k => k.symm
  exact eq ▸ nd

private theorem onEach_ok {b : Bodies} (nd : b.names.Nodup) (l : List String)
    (change : Solid → Res Solid) : namedResult (b.onEach l change) := by
  intro c h
  refine same_names nd ((onEachBodies_holds b c l change h).imp fun _ _ k => ?_)
  rcases k with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

/-- The mirror either makes a pattern of copies or edits the named bodies in place. -/
theorem copyNames_holds : copyNames := by
  intro b nd p only without f plane keep
  refine ⟨copied_ok b p only without f, ?_⟩
  intro c h
  cases keep
  · simp only [Bodies.mirrored, Bool.false_eq_true, ite_false, Res.during_eq_ok] at h
    exact onEach_ok nd _ _ c h
  · simp only [Bodies.mirrored, ite_true, Res.during_eq_ok] at h
    exact copied_ok b _ _ _ _ c h

private theorem putBeside_ok (b : Bodies) (c : Copy) (only : List String) (f : String) : namedResult (b.putBeside c only f) := by
  intro d h
  simp only [Bodies.putBeside] at h
  obtain ⟨_, _, h⟩ := bound h
  obtain ⟨_, _, h⟩ := bound h
  obtain ⟨_, _, h⟩ := bound h
  obtain ⟨_, ha, h⟩ := bound h
  cases h
  exact apart_ok (Bodies.distinguish_nodup _ _) ha

private theorem putAt_ok {b : Bodies} (nd : b.names.Nodup) (c : Copy) (only : List String) (keep : Bool) (f : String) :
    namedResult (b.putAt c only keep f) := by
  cases keep
  · simp only [Bodies.putAt, Bool.false_eq_true, ite_false]
    exact onEach_ok nd _ _
  · simp only [Bodies.putAt, ite_true]
    exact putBeside_ok b c only f

/-- What moves in place is an edit of the bodies, and what is kept gets its copies as a pattern does. -/
theorem movedNames_holds : movedNames := by
  intro b nd c shift axis angle k t centre only keep rounded f
  refine ⟨putBeside_ok b c only f, putAt_ok nd c only keep f, ?_, ?_, ?_, ?_, onEach_ok nd _ _, onEach_ok nd _ _⟩
  · intro d h
    simp only [Bodies.translated, Res.during_eq_ok] at h
    obtain ⟨_, _, h⟩ := bound h
    exact putAt_ok nd _ _ _ _ d h
  · intro d h
    simp only [Bodies.rotated, Res.during_eq_ok] at h
    obtain ⟨_, _, h⟩ := bound h
    exact putAt_ok nd _ _ _ _ d h
  · intro d h
    simp only [Bodies.duplicated, Res.during_eq_ok] at h
    obtain ⟨_, _, h⟩ := bound h
    exact putBeside_ok _ _ _ _ d h
  · intro d h
    simp only [Bodies.duplicatedAround, Res.during_eq_ok] at h
    obtain ⟨_, _, h⟩ := bound h
    exact putBeside_ok _ _ _ _ d h

private theorem appending {b c : Bodies} (nd : b.names.Nodup) {x : Body}
    (hc : c.list = b.list ++ [x]) (fresh : x.name ∉ b.names) : c.names.Nodup := by
  unfold Bodies.names
  rw [hc, List.map_append, List.map_singleton, List.nodup_append_comm, List.singleton_append]
  exact List.nodup_cons.mpr ⟨fresh, nd⟩

private theorem withBody_ok {b : Bodies} (nd : b.names.Nodup) (s : Solid) (f : String) :
    namedResult (b.withBody s f) := by
  intro c h
  obtain ⟨fresh, hc⟩ := withBodyBodies_holds b c s f h
  exact appending nd hc fresh

private theorem withBuilt_ok {b : Bodies} (nd : b.names.Nodup) (x : Loft.Built) (f : String) :
    namedResult (b.withBody x f) := by
  intro c h
  obtain ⟨fresh, y, _, hn, hc⟩ := withBodyBuilt_holds b c x f h
  exact appending nd hc (hn ▸ fresh)

private theorem oneBuilt_ok (x : Loft.Built) (f : String) : namedResult (x.bodies f) := by
  intro c h
  obtain ⟨y, _, hc⟩ := oneBuilt_holds x f c h
  unfold Bodies.names
  rw [hc]
  exact List.nodup_singleton _

/-- Explicitly named additions only succeed with a name of their own. -/
theorem addedNames_holds : addedNames := by
  intro b nd f s x
  refine ⟨?_, withBody_ok nd s f, withBuilt_ok nd x f⟩
  intro c h
  simp only [Bodies.beside] at h
  obtain ⟨y, hy, h⟩ := bound h
  split at h
  · cases h
  rename_i fresh
  cases h
  refine appending nd rfl ?_
  rw [(anyBody_holds _ _ _ hy).1]
  intro m
  exact fresh (by simp [m])

private theorem met_ok (b : Bodies) (s : Solid) (l : List String)
    (act : Body → Solid.Seen × Exactness → Res Body) : namedResult (b.met s l act) := by
  intro c h
  simp only [Bodies.met] at h
  obtain ⟨_, _, h⟩ := bound h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bound h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bound h
  split at h
  · rename_i hd
    cases h
    exact hd
  · cases h

/-- An edit, selection or naming of faces cannot introduce a duplicate. -/
theorem editedNames_holds : editedNames := by
  intro b nd l n s change act
  refine ⟨onEach_ok nd l change, onEach_ok nd [n] change, ?_, ?_, met_ok b s l act, ?_⟩
  · intro c h
    unfold Bodies.names
    rw [(keepBodies_holds b c l h).1]
    exact nd.sublist ((List.filter_sublist ..).map _)
  · intro c h
    unfold Bodies.names
    rw [(withoutBodies_holds b c l h).1]
    exact nd.sublist ((List.filter_sublist ..).map _)
  · intro c h
    exact same_names nd ((calledBodies_holds b c n h).imp fun _ _ k => k.1)

private theorem one (s : Solid) (n : String) : (s.bodies n).names.Nodup :=
  List.nodup_singleton _

/-- Entry points from one solid use the same names as the general operations. -/
theorem solidNames_holds : solidNames := by
  intro s new x tool tools p without f plane
  refine ⟨one s f, ?_, withBody_ok (one s s!"{f}.base") new f, split_ok (one s "") tool [] f, ?_,
    each_ok (s.bodies "") tools [] f, copied_ok (s.bodies "") p [] without f,
    copied_ok (s.bodies "") (.mirror plane) [] [] f, oneBuilt_ok x f, ?_, ?_⟩
  · intro c h
    cases h
    exact one s ""
  · intro c h
    obtain ⟨v, _, hv⟩ := splitBuilt_holds x c tool f h
    exact split_ok (one v "") tool [] f c hv
  · intro c h
    obtain ⟨y, _, h⟩ := bound h
    exact withBody_ok (b := ⟨[y]⟩) (List.nodup_singleton y.name) new f c h
  · intro c h
    obtain ⟨y, _, h⟩ := bound h
    exact withBuilt_ok (b := ⟨[y]⟩) (List.nodup_singleton y.name) x f c h

private theorem cuts_ok {b : Bodies} (nd : b.names.Nodup) (ts : List Solid)
    (only : List String) (n : String) : namedResult (b.cutByEach ts only n) := by
  intro c h
  exact same_names nd ((cutByEachBodies_holds b c ts only n h).imp fun _ _ k => k.1)

/-- Removing material, adding it to a named body and setting faces back preserve distinctness. -/
theorem machinedNames_holds : machinedNames := by
  intro b nd l only without n f s tools plane face places hole flip p d
  refine ⟨?_, ?_, ?_, cuts_ok nd tools only n, ?_, ?_, ?_, ?_⟩
  · intro c h
    simp only [Bodies.cutBy, Res.during_eq_ok] at h
    exact met_ok _ _ _ _ c h
  · intro c h
    simp only [Bodies.keptIn, Res.during_eq_ok] at h
    exact met_ok _ _ _ _ c h
  · intro c h
    exact same_names nd ((joinToBodies_holds b c n s f h).imp fun _ _ k => k.1)
  · intro c h
    exact same_names nd ((drilledBodies_holds b c plane places hole flip only n h).imp
      fun _ _ k => k.1)
  · intro c h
    obtain ⟨_, _, _, _, hs⟩ := drilledOnBodies_holds b c face places hole only n h
    exact same_names nd (hs.imp fun _ _ k => k.1)
  · intro c h
    simp only [Bodies.repeated, Res.asked_eq_ok] at h
    obtain ⟨_, _, h⟩ := bound h
    obtain ⟨_, _, h⟩ := bound h
    exact cuts_ok nd _ _ n c h
  · intro c h
    refine same_names nd ((setbackBodies_holds b c l only d h).imp fun _ _ k => ?_)
    rcases k with rfl | ⟨_, _, _, _, rfl⟩ <;> rfl

end LeanKernel.Spec
