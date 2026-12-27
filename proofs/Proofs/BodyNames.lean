import LeanKernel.ApproxFeature
import LeanKernel.Parting
import LeanKernel.Repeats
import LeanKernel.Setback

/-!
# Distinct body names

The statements concern body names, in the order of the part. Several faces
of one solid can carry the name of the same feature.

## Main statements

* `splitNames` covers a single cut, declared cuts and cuts by several tools.
* `copyNames` covers every pattern and both modes of the mirror.
* `addedNames` covers parts built by appending a solid or a recipe.
* `editedNames` covers work on existing bodies, including a supplied callback.
* `solidNames` covers operations that make bodies from one solid.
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

/-- An explicit new body needs a name of its own. -/
def addedNames : Prop :=
  ∀ (b : Bodies), b.names.Nodup → ∀ (f : String) (s : Solid) (x : Loft.Built),
    namedResult (b.beside f x) ∧ namedResult (b.withBody s f)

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
    namedResult (s.copiedApart p without f) ∧ namedResult (s.mirroredApart plane f)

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
  (∀ (ps : List (Body × Bool)) (xs : List Body), (ps.map (·.1.name)).Nodup →
    Bodies.apart ps = .ok xs → (xs.map Body.name).Nodup)

end LeanKernel.Spec
