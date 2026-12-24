import StabilizationAndConvergence.Basic
import StabilizationAndConvergence.Global

/-! # Uniform stabilization and the six epistemic sets -/

namespace StabilizationAndConvergence.Global

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements

universe u v w z
variable {World : Type u} {Atom : Type v} {Agent : Type w}
  {φ ψ : Formula Atom Agent} {i : Agent}

/-- A set-valued observation stabilizes at each point, with the threshold
allowed to depend on the model and the point. -/
def SetStable (φ : Formula Atom Agent)
    (X : ∀ {W : Type u}, Model W Atom Agent → W → Set (Formula Atom Agent)) : Prop :=
  ∀ {W : Type u} (M : Model W Atom Agent) (x : W), ∃ N : Nat, ∀ n ≥ N,
    X (M.iterateUpdate φ n) x = X (M.iterateUpdate φ N) x

/-- The weaker assertion for one membership test. -/
def TestStable (φ : Formula Atom Agent)
    (X : ∀ {W : Type u}, Model W Atom Agent → W → Set (Formula Atom Agent))
    (ψ : Formula Atom Agent) : Prop :=
  ∀ {W : Type u} (M : Model W Atom Agent) (x : W), ∃ N : Nat, ∀ n ≥ N,
    ψ ∈ X (M.iterateUpdate φ n) x ↔ ψ ∈ X (M.iterateUpdate φ N) x

theorem Uniform.setStable (h : Uniform.{u} φ)
    (X : ∀ {W : Type u}, Model W Atom Agent → W → Set (Formula Atom Agent)) :
    SetStable φ X := by
  intro W M x
  obtain ⟨N, hN⟩ := h.tail
  exact ⟨N, fun n hn => congrArg (fun A => X A x) (hN M n hn)⟩

theorem SetStable.test
    {X : ∀ {W : Type u}, Model W Atom Agent → W → Set (Formula Atom Agent)}
    (h : SetStable φ X) (ψ : Formula Atom Agent) : TestStable φ X ψ := by
  intro W M x
  obtain ⟨N, hN⟩ := h M x
  exact ⟨N, fun n hn => Iff.of_eq (congrArg (fun S => ψ ∈ S) (hN n hn))⟩

theorem Uniform.testStable (h : Uniform.{u} φ)
    (X : ∀ {W : Type u}, Model W Atom Agent → W → Set (Formula Atom Agent))
    (ψ : Formula Atom Agent) : TestStable φ X ψ := by
  have hs : SetStable φ X := h.setStable X
  intro W M x
  exact hs.test ψ M x

theorem uniform_of_possible_neg
    (h : TestStable.{u} φ (fun M x => possible M x i) φ.neg) : Uniform.{u} φ := by
  apply uniform_of_box i
  intro W M x
  obtain ⟨N, hN⟩ := h M x
  refine ⟨N, fun n hn => ?_⟩
  have dual (A : Model W Atom Agent) :
      φ.neg ∈ possible A x i ↔ ¬ A.Satisfies x (.box i φ) := by
    change A.Satisfies x (.dia i φ.neg) ↔ _
    simp only [Model.satisfies_dia, Model.satisfies_neg, Model.satisfies_box,
      not_forall, exists_prop]
  exact not_iff_not.mp ((dual _).symm.trans ((hN n hn).trans (dual _)))

/-- Knowing whether the announcement is true differs from believing it
exactly when the next update empties a nonempty successor set. -/
theorem whether_without_belief_iff (M : Model World Atom Agent) (i : Agent)
    (x : World) (φ : Formula Atom Agent) :
    (φ ∈ whether M x i ∧ φ ∉ belief M x i) ↔
      (∃ y, M.rel i x y) ∧ ¬ ∃ y, (M.update φ).rel i x y := by
  constructor
  · rintro ⟨h, hn⟩
    have hneg : φ.neg ∈ belief M x i := Or.resolve_left h hn
    constructor
    · by_contra hnone
      exact hn (fun y hy => (hnone ⟨y,hy⟩).elim)
    · rintro ⟨y, hy, hφ⟩
      exact hneg y hy hφ
  · rintro ⟨⟨y,hy⟩,hn⟩
    exact ⟨Or.inr (fun z hz hφ => hn ⟨z,hz,hφ⟩),
      fun h => hn ⟨y,hy,h y hy⟩⟩

/-- The two membership tests eventually agree at each point, without (U). -/
theorem eventually_whether_iff_belief (M : Model World Atom Agent) (i : Agent)
    (x : World) (φ : Formula Atom Agent) :
    ∃ N : Nat, ∀ n ≥ N, φ ∈ whether (M.iterateUpdate φ n) x i ↔
      φ ∈ belief (M.iterateUpdate φ n) x i := by
  by_cases h : ∀ n, ∃ y, (M.iterateUpdate φ n).rel i x y
  · refine ⟨0, fun n _ => ⟨fun hw => ?_, Or.inl⟩⟩
    by_contra hb
    exact ((whether_without_belief_iff _ _ _ _).mp ⟨hw,hb⟩).2 (h (n+1))
  obtain ⟨N,hN⟩ := not_forall.mp h
  refine ⟨N, fun n hn => ⟨fun _ y hy => ?_, Or.inl⟩⟩
  rw [Model.iterateUpdate_rel_iff] at hy
  exact (hN ⟨y, (M.iterateUpdate_rel_iff φ N i x y).mpr
    ⟨hy.1, M.survives_antitone φ hn hy.2⟩⟩).elim

theorem uniform_of_whether
    (h : TestStable.{u} φ (fun M x => whether M x i) φ) : Uniform.{u} φ := by
  apply uniform_of_box i
  intro W M x
  obtain ⟨N,hN⟩ := h M x
  obtain ⟨L,hL⟩ := eventually_whether_iff_belief M i x φ
  refine ⟨N+L, fun n hn => ?_⟩
  exact (hL n (by omega)).symm.trans ((hN n (by omega)).trans
    ((hN (N+L) (by omega)).symm.trans (hL (N+L) (by omega))))

theorem uniform_of_ignorance
    (h : TestStable.{u} φ (fun M x => ignorance M x i) φ) : Uniform.{u} φ := by
  apply uniform_of_whether (i := i)
  intro W M x
  obtain ⟨N, hN⟩ := h M x
  exact ⟨N, fun n hn => not_iff_not.mp (hN n hn)⟩

/-- Two choices of root valuation allow an arbitrary letter `p`. At odd
stages the respective roots know `p ∨ φ` and `¬p ∨ φ`. If both knowledge
sets stabilize, an old target failing φ would have to satisfy both literals. -/
theorem uniform_of_knowledge (p : Atom)
    (h : SetStable.{u} φ (fun M x => knowledge M x i)) : Uniform.{u} φ := by
  by_contra hn
  obtain ⟨W, M, hl⟩ := exists_losses hn
  let A := oscillating M φ i True
  let B := oscillating M φ i False
  obtain ⟨N, hN⟩ := h A none
  obtain ⟨L, hL⟩ := h B none
  let k := N + L
  obtain ⟨y, hy⟩ := hl (2*k)
  have both (b : Prop) (χ : Formula Atom Agent)
      (hr : ((oscillating M φ i b).iterateUpdate φ (2*k+1)).Satisfies none χ)
      (heq : knowledge ((oscillating M φ i b).iterateUpdate φ (2*k)) none i =
             knowledge ((oscillating M φ i b).iterateUpdate φ (2*k+1)) none i) :
      (M.iterateUpdate φ (2*k)).Satisfies y χ := by
    have hk : Formula.or χ φ ∈ knowledge
        ((oscillating M φ i b).iterateUpdate φ (2*k)) none i := by
      rw [heq]
      exact ⟨(Model.satisfies_or _ _ _ _).mpr (Or.inl hr),
        fun z hz => (Model.satisfies_or _ _ _ _).mpr
          (Or.inr (root_box_odd M φ i b k z hz))⟩
    have harr := (root_arrow M φ i b (2*k) y).mpr ⟨k,hy,le_rfl⟩
    have hs := (rooted_truth M i _ b φ (2*k) y (Formula.or χ φ)).mp (hk.2 (some y) harr)
    exact ((Model.satisfies_or _ _ _ _).mp hs).resolve_right hy.2
  have hp := both True (.atom p) (by
    rw [Model.satisfies_atom, Model.iterateUpdate_val]
    trivial) ((hN (2*k) (by omega)).trans (hN (2*k+1) (by omega)).symm)
  have hnp := both False (.neg (.atom p)) (by
    rw [Model.satisfies_neg, Model.satisfies_atom, Model.iterateUpdate_val]
    exact id) ((hL (2*k) (by omega)).trans (hL (2*k+1) (by omega)).symm)
  exact hnp hp

/-- Each of (1)–(12) is equivalent to the same uniform bound (U). -/
theorem epistemic_stabilization [Nonempty Atom] (φ : Formula Atom Agent) (i : Agent) :
    (SetStable.{u} φ truth ↔ Uniform.{u} φ) ∧
    (SetStable.{u} φ (fun M x => belief M x i) ↔ Uniform.{u} φ) ∧
    (SetStable.{u} φ (fun M x => possible M x i) ↔ Uniform.{u} φ) ∧
    (SetStable.{u} φ (fun M x => knowledge M x i) ↔ Uniform.{u} φ) ∧
    (SetStable.{u} φ (fun M x => whether M x i) ↔ Uniform.{u} φ) ∧
    (SetStable.{u} φ (fun M x => ignorance M x i) ↔ Uniform.{u} φ) ∧
    (TestStable.{u} φ (fun M x => belief M x i) φ ↔ Uniform.{u} φ) ∧
    (TestStable.{u} φ (fun M x => possible M x i) φ.neg ↔ Uniform.{u} φ) ∧
    (TestStable.{u} φ (fun M x => whether M x i) φ ↔ Uniform.{u} φ) ∧
    (TestStable.{u} φ (fun M x => ignorance M x i) φ ↔ Uniform.{u} φ) ∧
    (OmegaConsistent.{u} φ i ↔ Uniform.{u} φ) ∧
    (LimitConsistent.{u} φ i ↔ Uniform.{u} φ) := by
  exact ⟨⟨fun h => uniform_of_box i (h.test (.box i φ)), fun h => h.setStable truth⟩,
    ⟨fun h => uniform_of_box i (h.test φ), fun h => h.setStable (fun M x => belief M x i)⟩,
    ⟨fun h => uniform_of_possible_neg (i := i) (h.test φ.neg),
      fun h => h.setStable (fun M x => possible M x i)⟩,
    ⟨uniform_of_knowledge (i := i) (Classical.arbitrary Atom),
      fun h => h.setStable (fun M x => knowledge M x i)⟩,
    ⟨fun h => uniform_of_whether (i := i) (h.test φ),
      fun h => h.setStable (fun M x => whether M x i)⟩,
    ⟨fun h => uniform_of_ignorance (i := i) (h.test φ),
      fun h => h.setStable (fun M x => ignorance M x i)⟩,
    ⟨fun h => uniform_of_box i h,
      fun h => h.testStable (fun M x => belief M x i) φ⟩,
    ⟨uniform_of_possible_neg (i := i),
      fun h => h.testStable (fun M x => possible M x i) φ.neg⟩,
    ⟨uniform_of_whether (i := i),
      fun h => h.testStable (fun M x => whether M x i) φ⟩,
    ⟨uniform_of_ignorance (i := i),
      fun h => h.testStable (fun M x => ignorance M x i) φ⟩,
    ⟨OmegaConsistent.uniform, fun h => (h.limit i).omega⟩,
    ⟨fun h => OmegaConsistent.uniform (φ := φ) (i := i) h.omega, fun h => h.limit i⟩⟩

/-- (U) implies (13). -/
theorem Uniform.knowledge_test (h : Uniform.{u} φ) (i : Agent) :
    TestStable.{u} φ (fun M x => knowledge M x i) φ :=
  h.testStable (fun M x => knowledge M x i) φ

/-- Membership in the possibility set of the announcement itself always
stabilizes. It is equivalent to nonemptiness at the next stage. -/
theorem possible_test (φ : Formula Atom Agent) (i : Agent) :
    TestStable.{u} φ (fun M x => possible M x i) φ := by
  intro W M x
  have hnext (n : Nat) : φ ∈ possible (M.iterateUpdate φ n) x i ↔
      ∃ y, (M.iterateUpdate φ (n+1)).rel i x y :=
    Model.satisfies_dia _ _ _ _
  by_cases h : ∀ n, φ ∈ possible (M.iterateUpdate φ n) x i
  · exact ⟨0, fun n _ => iff_of_true (h n) (h 0)⟩
  obtain ⟨N,hN⟩ := not_forall.mp h
  refine ⟨N, fun n hn => iff_of_false (fun ht => hN ?_) hN⟩
  obtain ⟨y,hy⟩ := (hnext n).mp ht
  apply (hnext N).mpr
  refine ⟨y, ?_⟩
  rw [Model.iterateUpdate_rel_iff] at hy ⊢
  exact ⟨hy.1, M.survives_antitone φ (Nat.succ_le_succ hn) hy.2⟩

/-- For every ordinal orbit, a common threshold works for every observation
of the current pointed model. This includes the sets in (1)–(6) and all the
membership tests in (7)–(10) and (13). -/
theorem ordinal_observations (M : Model World Atom Agent) (φ : Formula Atom Agent) :
    ∃ α, ∀ β ≥ α, ∀ {T : Type z} (X : Model World Atom Agent → World → T) (x : World),
      X (ordinalUpdate M φ β) x = X (ordinalUpdate M φ α) x := by
  obtain ⟨α,hα⟩ := exists_ordinalUpdate_stableStep M φ
  refine ⟨α, fun β hβ {T} X x => ?_⟩
  rw [ordinalUpdate_eq_of_ge_of_step M φ hα hβ]

namespace DeadEnd

/-- The announcement ◇ᵢ□ᵢ⊥. -/
def announcement [Inhabited Atom] (i : Agent) : Formula Atom Agent :=
  .dia i (.box i Formula.falsum)

variable [Inhabited Atom]

theorem never_known (M : Model World Atom Agent) (i : Agent) (x : World) :
    announcement i ∉ knowledge M x i := by
  rintro ⟨ht,hb⟩
  obtain ⟨y,hy,hleaf⟩ := (Model.satisfies_dia _ _ _ _).mp ht
  obtain ⟨z,hz,_⟩ := (Model.satisfies_dia _ _ _ _).mp (hb y hy)
  exact M.satisfies_falsum z (hleaf z hz)

/-- The strict order on naturals with targets below `n` removed. -/
def stage (i : Agent) (n : Nat) : Model (ULift.{u} Nat) Atom Agent where
  rel j x y := j = i ∧ n ≤ y.down ∧ y.down < x.down
  val _ _ := False

theorem announcement_iff (i : Agent) (n : Nat) (x : ULift.{u} Nat) :
    (stage (Atom := Atom) i n).Satisfies x (announcement i) ↔ n < x.down := by
  rw [announcement, Model.satisfies_dia]
  constructor
  · rintro ⟨y,hy,_⟩
    exact lt_of_le_of_lt hy.2.1 hy.2.2
  · intro hx
    refine ⟨⟨n⟩, ⟨rfl, le_rfl, hx⟩, fun y hy => ?_⟩
    exact (not_lt_of_ge hy.2.1 hy.2.2).elim

theorem iterate_eq (i : Agent) (n : Nat) :
    (stage.{u} (Atom := Atom) i 0).iterateUpdate (announcement i) n = stage i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Model.iterateUpdate_succ, ih]
    apply Model.ext'
    · intro j x y
      rw [Model.update_rel, announcement_iff]
      constructor
      · rintro ⟨⟨hji, _, hyx⟩, hn⟩
        exact ⟨hji, hn, hyx⟩
      · rintro ⟨hji, hn, hyx⟩
        exact ⟨⟨hji, Nat.le_of_succ_le hn, hyx⟩, hn⟩
    · intro p x
      rfl

/-- Condition (13) holds globally for this announcement, while (U) fails. -/
theorem strict (i : Agent) :
    TestStable.{u} (announcement (Atom := Atom) i) (fun M x => knowledge M x i)
      (announcement i) ∧ ¬ Uniform.{u} (announcement (Atom := Atom) i) := by
  constructor
  · intro W M x
    exact ⟨0, fun n _ => iff_of_false (never_known _ i x) (never_known _ i x)⟩
  · rintro ⟨N,hN⟩
    have heq := hN (stage.{u} i 0)
    rw [iterate_eq, iterate_eq] at heq
    have h : (stage.{u} (Atom := Atom) i N).rel i ⟨N+1⟩ ⟨N⟩ :=
      ⟨rfl, le_rfl, Nat.lt_succ_self N⟩
    rw [← heq] at h
    exact Nat.not_succ_le_self N h.2.1

end DeadEnd

end StabilizationAndConvergence.Global
