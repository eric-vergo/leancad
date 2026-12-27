import LeanKernel.Threading
import Proofs.Threading.Statements

/-!
# The region changed by a thread

Both operations use the selected frame again on each evaluation. The material identities
describe the returned recipes at every point, without any bound on a floating-point leaf.
The exterior results use the bounds in `ThreadedBlank` and `Tapped`.

## Tags

thread, cylinder, material, point membership
-/

namespace LeanKernel.Threading

variable {s : Solid} {edge : EdgePick} {diameter pitch length chamfer clearance : Surd}
  {hand : Approx.Hand} {b : Loft.Built} {f : FaceFrame} {pilot radius : Surd}

private theorem bare_holds (a : Solid) (p : P3) : a.bare.holds p = a.holds p := by
  induction a <;> simp_all [Solid.bare, Solid.holds]

private theorem holds_of_sides {a : Solid} (h : hasSides s a = true) (p : P3) :
    s.holds p = a.holds p := by
  rw [← bare_holds]
  unfold hasSides at h
  generalize s.bare = x at h ⊢
  cases x <;> cases a <;> simp_all [Solid.holds]

private theorem thread_holds (m : Material) (side : Approx.Side)
    (h : Approx.thread diameter pitch length hand side clearance 0 f = .ok b) (p : P3) :
    m.holds p b = m.thread f diameter pitch length hand side clearance p := by
  unfold Approx.thread Res.during Approx.made at h
  dsimp only at h
  split at h
  · cases h
  · cases hs : (Approx.threadOf diameter pitch length hand side clearance 0).sheets {} <;>
      rw [hs] at h <;> cases h
    rfl

/-- Giving a feature its name does not change its material. -/
theorem Material.holds_nameAll (m : Material) (b : Loft.Built) (name : String) (p : P3) :
    m.holds p (b.nameAll name) = m.holds p b := by
  have call (s : Solid) : (s.called name).holds p = s.holds p := by
    rw [← bare_holds, Solid.bare_called, bare_holds]
  induction b <;> simp_all [Loft.Built.nameAll, Material.holds]

/-- The material statements for a successful recipe also describe the named step. -/
theorem Material.of_feature (m : Material) {r : Res Loft.Built} {name : String}
    (h : feature r name = .ok b) :
    ∃ x, r = .ok x ∧ ∀ p, m.holds p b = m.holds p x := by
  cases r with
  | error e => cases h
  | ok x =>
    change Except.mapError _ (match x.no with
      | some why => .error why
      | none => .ok (x.nameAll name)) = .ok b at h
    cases hx : x.no <;> rw [hx] at h <;> cases h
    exact ⟨x, rfl, m.holds_nameAll x name⟩

/-- A successful rod thread has a resolved frame. -/
theorem threaded_resolves
    (hb : s.threaded edge diameter pitch length chamfer clearance hand = .ok b) :
    ∃ f r, prepareRod s edge diameter pitch length chamfer clearance = .ok (f, r) := by
  cases h : prepareRod s edge diameter pitch length chamfer clearance with
  | error e => simp [Solid.threaded, h, Bind.bind, Except.bind] at hb
  | ok pair => exact ⟨pair.1, pair.2, rfl⟩

/-- A successful tap has a resolved frame and pilot radius. -/
theorem tapped_resolves
    (hb : s.tapped edge diameter pitch length chamfer clearance hand = .ok b) :
    ∃ f pilot, prepareHole s edge diameter pitch length chamfer clearance = .ok (f, pilot) := by
  cases h : prepareHole s edge diameter pitch length chamfer clearance with
  | error e => simp [Solid.tapped, h, Bind.bind, Except.bind] at hb
  | ok pair => exact ⟨pair.1, pair.2, rfl⟩

private theorem holds_inter (m : Material) (p : P3) (a : Loft.Built) (c : Solid) :
    m.holds p (a ∩ Loft.Built.solid c) = (m.holds p a && c.holds p) := rfl

/-- The limiter clips the thread to the actual rod where needed. The optional
entry envelope also removes material and never adds it. -/
theorem threaded_material (m : Material)
    (hr : prepareRod s edge diameter pitch length chamfer clearance = .ok (f, radius))
    (hb : s.threaded edge diameter pitch length chamfer clearance hand = .ok b) (p : P3) :
    m.holds p b = (m.thread f diameter pitch length hand .outside clearance p &&
      (!(radius.lt (diameter / 2 - clearance)) || (limit f radius pitch length).holds p) &&
      (chamfer.isZero || (shoulder f radius diameter length chamfer clearance).holds p)) := by
  cases ht : Approx.thread diameter pitch length hand .outside clearance 0 f with
  | error e => simp [Solid.threaded, hr, ht, Bind.bind, Except.bind] at hb
  | ok t =>
    have h := thread_holds m .outside ht p
    cases hc : chamfer.isZero <;> cases hl : radius.lt (diameter / 2 - clearance) <;>
      simp [Solid.threaded, hr, ht, hc, hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at hb <;>
      subst b <;> simp [holds_inter, h]

/-- A successful tap removes the entry cone, if requested, and the inside thread.
The thread starts a pitch before the selected end and finishes a pitch beyond the other. -/
theorem tapped_material (m : Material)
    (hr : prepareHole s edge diameter pitch length chamfer clearance = .ok (f, pilot))
    (hb : s.tapped edge diameter pitch length chamfer clearance hand = .ok b) (p : P3) :
    m.holds p b = (s.holds p &&
      (chamfer.isZero || !(mouth f pilot diameter pitch length chamfer clearance).holds p) &&
      !m.thread (f.offset (-pitch)) diameter pitch (length + 2 * pitch) hand .inside clearance p) := by
  cases ht : Approx.thread diameter pitch (length + 2 * pitch) hand .inside clearance 0
      (f.offset (-pitch)) with
  | error e => simp [Solid.tapped, hr, ht, Bind.bind, Except.bind] at hb
  | ok t =>
    have h := thread_holds m .inside ht p
    cases hc : chamfer.isZero with
    | true =>
      simp [Solid.tapped, hr, ht, hc, Bind.bind, Except.bind, Pure.pure, Except.pure] at hb
      subst b
      change (s.holds p && !m.holds p t) = _
      simp [h]
    | false =>
      simp [Solid.tapped, hr, ht, hc, Bind.bind, Except.bind, Pure.pure, Except.pure] at hb
      subst b
      change (s.holds p &&
        !(mouth f pilot diameter pitch length chamfer clearance).holds p && !m.holds p t) = _
      simp [h]

private theorem bind_ok {α β : Type} {r : Res α} {k : α → Res β} {b : β}
    (h : (r >>= k) = .ok b) : ∃ a, r = .ok a ∧ k a = .ok b := by
  cases r with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem during_ok {α : Type} {r : Res α} {op : String} {a : α}
    (h : Res.during op r = .ok a) : r = .ok a := by
  cases r with
  | error => cases h
  | ok _ => exact h

/-- A positive search identifies a subtracted tool in the recipe. -/
private theorem drilled_empty {limitRadius : Surd}
    (h : drilled f length pilot limitRadius s = .ok true) :
    ∃ t, pilotCut t f length pilot limitRadius = .ok true ∧
      ∀ p, t.holds p = true → s.holds p = false := by
  induction s with
  | prim sides box =>
    rw [drilled] at h
    obtain ⟨_, _, he⟩ := bind_ok h
    cases he
  | diff a b ih _ =>
    rw [drilled] at h
    obtain ⟨found, hfound, h⟩ := bind_ok h
    obtain ⟨here, hhere, h⟩ := bind_ok h
    cases here with
    | true => exact ⟨b, hhere, fun p hp => by simp [Solid.holds, hp]⟩
    | false =>
      cases found with
      | false => cases h
      | true =>
        obtain ⟨t, ht, he⟩ := ih hfound
        exact ⟨t, ht, fun p hp => by simp [Solid.holds, he p hp]⟩
  | _ =>
    rw [drilled] at h
    · cases h
    all_goals
      intro _ _ he
      cases he

/-- The pilot reported by a successful preparation was cut from the stock. -/
theorem prepareHole_empty
    (h : prepareHole s edge diameter pitch length chamfer clearance = .ok (f, pilot)) :
    ∃ t, pilotCut t f length pilot (diameter / 2 + clearance + chamfer) = .ok true ∧
      ∀ p, t.holds p = true → s.holds p = false := by
  unfold prepareHole at h
  have h := during_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨⟨g, r⟩, _, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    obtain ⟨ok, hd, h⟩ := bind_ok h
    cases ok with
    | false => cases h
    | true =>
      change (Except.ok (g, r) : Res _) = Except.ok (f, pilot) at h
      cases h
      obtain ⟨t, ht, he⟩ := drilled_empty hd
      exact ⟨t, ht, fun p hp => by rw [← bare_holds]; exact he p hp⟩
  · cases h

/-- No point in the selected pilot changes, even without geometric bounds on the thread. -/
theorem EmptyPilot_holds
    (hr : prepareHole s edge diameter pitch length chamfer clearance = .ok (f, pilot))
    (hb : s.tapped edge diameter pitch length chamfer clearance hand = .ok b) :
    EmptyPilot s (fun t => pilotCut t f length pilot (diameter / 2 + clearance + chamfer) =
      .ok true) b := by
  have empty (p : P3) (hp : s.holds p = false) (m : Material) : m.holds p b = false := by
    simp [tapped_material m hr hb, hp]
  constructor
  · intro m p hp
    cases hs : s.holds p with
    | true => rfl
    | false => rw [empty p hs m] at hp; contradiction
  · obtain ⟨t, ht, he⟩ := prepareHole_empty hr
    exact ⟨t, ht, fun p hp => ⟨he p hp, empty p (he p hp)⟩⟩

private theorem RodBound.mem {length : Surd} {profile : P3 → Bool}
    {zone limiter : Solid} {clip : Bool} {p : P3}
    (h : RodBound f length profile zone limiter clip)
    (hm : (profile p && (!clip || limiter.holds p)) = true) : zone.holds p = true := by
  cases clip <;> simp [RodBound] at h hm
  · exact h p hm
  · exact h.2 p (h.1 p hm.1) hm.2

/-- No material changes outside the actual checked rod under the bounds on the cut. -/
theorem ThreadedBlank_holds
    (hr : prepareRod s edge diameter pitch length chamfer clearance = .ok (f, radius))
    (hb : s.threaded edge diameter pitch length chamfer clearance hand = .ok b) :
    ThreadedBlank s f radius diameter pitch length clearance hand (limit f radius pitch length) b := by
  obtain ⟨rev, hs⟩ : ∃ rev, ∀ p, s.holds p = (rodCylinder f (2 * radius) length rev).holds p := by
    rcases Bool.or_eq_true_iff.mp (prepareRod_blank hr) with h | h
    · exact ⟨false, holds_of_sides h⟩
    · exact ⟨true, holds_of_sides h⟩
  refine ⟨rev, hs, ?_⟩
  intro m hthread p hp
  rw [threaded_material m hr hb p, hs p, hp]
  apply Bool.eq_false_iff.mpr
  intro h
  have := hthread.mem (p := p) (Bool.and_eq_true_iff.mp h).1
  rw [hp] at this
  contradiction

/-- On a nominal rod it suffices to bound the outside thread by that cylinder. -/
theorem Threaded_holds
    (hr : prepareRod s edge diameter pitch length chamfer clearance = .ok (f, radius))
    (hb : s.threaded edge diameter pitch length chamfer clearance hand = .ok b)
    (hsize : 2 * radius = diameter) :
    Threaded s f diameter pitch length clearance hand b := by
  obtain ⟨rev, hs, _⟩ := ThreadedBlank_holds hr hb
  rw [hsize] at hs
  refine ⟨rev, hs, ?_⟩
  intro m hthread p hp
  have ht := mt (hthread p) (by simp [hp])
  rw [threaded_material m hr hb p, hs p, hp, Bool.eq_false_iff.mpr ht]
  rfl

/-- In the stock slab only the entry and the helical cutter can remove material. -/
theorem Tapped_holds
    (hr : prepareHole s edge diameter pitch length chamfer clearance = .ok (f, pilot))
    (hb : s.tapped edge diameter pitch length chamfer clearance hand = .ok b) :
    Tapped s f diameter pitch length chamfer clearance hand
      (mouth f pilot diameter pitch length chamfer clearance) b := by
  intro hstock hmouth m htap p hp
  rw [tapped_material m hr hb p]
  cases hs : s.holds p with
  | false => simp
  | true =>
    have slab := hstock p hs
    have ht := mt (htap p slab) (by simp [hp])
    cases hc : chamfer.isZero with
    | true => simp [Bool.eq_false_iff.mpr ht]
    | false =>
      have hh := mt (hmouth hc p slab) (by simp [hp])
      simp [Bool.eq_false_iff.mpr hh, Bool.eq_false_iff.mpr ht]

end LeanKernel.Threading
