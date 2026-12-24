import StabilizationAndConvergence.Basic
import PropertiesOfPublicAnnouncementsAsOperators.ImageFinite
import PropertiesOfPublicAnnouncementsAsOperators.OrdinalWitness

/-!
# Separating logical convergence from stabilization

The centre `c` sees the whole chain or just its even levels. In the latter
case `w` observes only `c`. In the former case `w` is an isolated extra point,
so the two constructions can use the same world type.
-/

namespace StabilizationAndConvergence.Examples

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements

inductive State where
  | w
  | c
  | u (height : Nat)

open State

variable {Agent : Type} (i : Agent)

def live : Formula Nat Agent := .dia i .verum

/-- The stage-`n` frame with switchable markers and centre accessibility. -/
def stage (evenOnly marked : Bool) (n : Nat) : Model State Nat Agent where
  rel j x y := j = i ∧ match y with
    | w => False
    | c => x = w ∧ evenOnly = true
    | u k => n ≤ k ∧ (x = u (k+1) ∨ (x = c ∧ (evenOnly = false ∨ k % 2 = 0)))
  val p x := marked = true ∧ x = u p

theorem live_height (e b : Bool) (n k : Nat) :
    (stage i e b n).Satisfies (u k) (live i) ↔ n < k := by
  rw [live, Model.satisfies_dia]
  constructor
  · rintro ⟨y, h, _⟩
    cases y with
    | w => exact h.2.elim
    | c => simp [stage] at h
    | u j => simp [stage] at h; omega
  · intro h
    refine ⟨u (k-1), ?_, Model.satisfies_verum _ _⟩
    exact ⟨rfl, by omega, Or.inl (congrArg u (by omega))⟩

theorem live_centre (e b : Bool) (n : Nat) :
    (stage i e b n).Satisfies c (live i) := by
  rw [live, Model.satisfies_dia]
  exact ⟨u (2*n), ⟨rfl, by omega, Or.inr ⟨rfl, Or.inr (by omega)⟩⟩,
    Model.satisfies_verum _ _⟩

theorem orbit (e b : Bool) (n : Nat) :
    (stage i e b 0).iterateUpdate (live i) n = stage i e b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Model.iterateUpdate_succ, ih]
    apply Model.ext'
    · intro j x y
      rw [Model.update_rel]
      cases y with
      | w => simp [stage]
      | c =>
        rw [and_iff_left (live_centre i e b n)]
        rfl
      | u k =>
        rw [live_height]
        change ((j = i ∧ n ≤ k ∧ _) ∧ n < k) ↔ (j = i ∧ n+1 ≤ k ∧ _)
        exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩,
          fun h => ⟨⟨h.1, Nat.le_of_succ_le h.2.1, h.2.2⟩, h.2.1⟩⟩
    · intro p x
      rfl

/-- Translation of the chain identifies the generated frames at the centre. -/
def shift (n : Nat) : State → State
  | w => w
  | c => c
  | u k => u (k+n)

theorem shift_rel (b : Bool) (n : Nat) (j : Agent) (x y : State) :
    (stage i false b n).rel j (shift n x) (shift n y) ↔
      (stage i false false 0).rel j x y := by
  cases x <;> cases y <;> simp [stage, shift]
  omega

theorem shift_reaches (b : Bool) (n : Nat) (j : Agent) (x y : State)
    (h : (stage i false b n).rel j (shift n x) y) : ∃ z, y = shift n z := by
  cases y with
  | w => exact ⟨w, rfl⟩
  | c => exact ⟨c, rfl⟩
  | u k =>
    have hk : n ≤ k := h.2.1
    exact ⟨u (k-n), congrArg u (by omega)⟩

theorem shift_truth (b : Bool) (n : Nat) (x : State) (χ : Formula Nat Agent)
    (h : ∀ p ∈ χ.atoms, b = true → p < n) :
    (stage i false b n).Satisfies (shift n x) χ ↔
      (stage i false false 0).Satisfies x χ := by
  induction χ generalizing x with
  | atom p =>
    have hp := h p (by simp [Formula.atoms])
    cases x <;> simp [stage, shift]
    intro hb
    have := hp hb
    omega
  | neg χ ih => exact not_congr (ih x h)
  | conj χ ψ ihχ ihψ =>
    exact and_congr (ihχ x fun p hp => h p (Finset.mem_union.mpr (.inl hp)))
      (ihψ x fun p hp => h p (Finset.mem_union.mpr (.inr hp)))
  | box j χ ih =>
    rw [Model.satisfies_box, Model.satisfies_box]
    constructor
    · intro ht y hy
      exact (ih y h).mp (ht _ ((shift_rel i b n j x y).mpr hy))
    · intro ht y hy
      obtain ⟨z, rfl⟩ := shift_reaches i b n j x y hy
      exact (ih z h).mpr (ht z ((shift_rel i b n j x z).mp hy))

theorem isolated_truth (b : Bool) (n m : Nat) (x : State)
    (hn : ∀ j y, ¬ (stage i false b n).rel j x y)
    (hm : ∀ j y, ¬ (stage i false b m).rel j x y) (χ : Formula Nat Agent) :
    (stage i false b n).Satisfies x χ ↔ (stage i false b m).Satisfies x χ := by
  induction χ with
  | atom _ => rfl
  | neg _ ih => exact not_congr ih
  | conj _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | box j _ =>
    exact ⟨fun _ y hy => (hm j y hy).elim, fun _ y hy => (hn j y hy).elim⟩

theorem height_isolated (b : Bool) {k n : Nat} (h : k ≤ n) (j : Agent) (y : State) :
    ¬ (stage i false b n).rel j (u k) y := by
  cases y <;> simp [stage]
  omega

theorem outer_isolated (b : Bool) (n : Nat) (j : Agent) (y : State) :
    ¬ (stage i false b n).rel j w y := by
  cases y <;> simp [stage]

/-- Formula `◇ pₖ` distinguishes stage `k` from every later one. -/
theorem marker (k n : Nat) :
    ((stage i false true 0).iterateUpdate (live i) n).Satisfies c
      (.dia i (.atom k)) ↔ n ≤ k := by
  rw [orbit, Model.satisfies_dia]
  constructor
  · rintro ⟨y, h, hy⟩
    have : y = u k := hy.2
    subst y
    exact h.2.1
  · exact fun h => ⟨u k, ⟨rfl, h, Or.inr ⟨rfl, Or.inl rfl⟩⟩, ⟨rfl, rfl⟩⟩

/-- Agreement with the limit on the marker starts exactly at stage `k+1`. -/
theorem marker_bound (k N : Nat) :
    (∀ n, N ≤ n →
      (((stage i false true 0).iterateUpdate (live i) n).Satisfies c
        (.dia i (.atom k)) ↔ (stage i false false 0).Satisfies c (.dia i (.atom k)))) ↔
    k + 1 ≤ N := by
  have h : ¬ (stage i false false 0).Satisfies c (.dia i (.atom k)) := by
    rw [Model.satisfies_dia]
    simp [stage]
  constructor
  · intro hs
    exact Nat.lt_of_not_ge (fun hn => h ((hs N le_rfl).mp ((marker i k N).mpr hn)))
  · intro hN n hn
    rw [marker]
    exact iff_of_false (by omega) h

/-- The limit at the centre is the model with all markers erased. -/
theorem marked_limit (χ : Formula Nat Agent) :
    ∃ N, ∀ n, N ≤ n →
      (((stage i false true 0).iterateUpdate (live i) n).Satisfies c χ ↔
        (stage i false false 0).Satisfies c χ) := by
  refine ⟨χ.atoms.sup id + 1, fun n hn => ?_⟩
  rw [orbit]
  apply shift_truth i true n c χ
  intro p hp _
  have hp' : p ≤ χ.atoms.sup id := Finset.le_sup (f := id) hp
  omega

theorem marked_logical_limit :
    LogicalLimit (stage i false true 0) c (live i) (stage i false false 0) c :=
  marked_limit i

/-- The global validity of `□ ¬pₙ` changes exactly at the next stage. -/
theorem marker_global_change (n : Nat) :
    (¬ ∀ x, ((stage i false true 0).iterateUpdate (live i) n).Satisfies x
      (.box i (.neg (.atom n)))) ∧
    (∀ x, ((stage i false true 0).iterateUpdate (live i) (n+1)).Satisfies x
      (.box i (.neg (.atom n)))) := by
  constructor
  · intro h
    exact (marker i n n).mpr le_rfl (h c)
  · rw [orbit]
    intro x y hy hp
    have : y = u n := hp.2
    subst y
    exact Nat.not_succ_le_self n hy.2.1

theorem marked_pointwise (x : State) : Pointwise (stage i false true 0) x (live i) := by
  intro χ
  cases x with
  | w =>
    refine ⟨0, fun n _ => ?_⟩
    rw [orbit, orbit]
    exact isolated_truth i true n 0 w (outer_isolated i true n) (outer_isolated i true 0) χ
  | c =>
    obtain ⟨N, h⟩ := marked_limit i χ
    exact ⟨N, fun n hn => (h n hn).trans (h N le_rfl).symm⟩
  | u k =>
    refine ⟨k, fun n hn => ?_⟩
    rw [orbit, orbit]
    exact isolated_truth i true n k (u k)
      (height_isolated i true hn) (height_isolated i true le_rfl) χ

theorem marked_not_stable : ¬ PointStable (stage i false true 0) c (live i) := by
  rintro ⟨N, h⟩
  have hd := h (N+1) (by omega) (.dia i (.atom N))
  rw [marker, marker] at hd
  exact Nat.not_succ_le_self _ (hd.mpr le_rfl)

/-- Strict implications (2) ⇒ (1) for models and (3) ⇒ (2) at a point. -/
theorem pointwise_without_stabilization :
    (∀ x, Pointwise (stage i false true 0) x (live i)) ∧
      ¬ PointStable (stage i false true 0) c (live i) :=
  ⟨marked_pointwise i, marked_not_stable i⟩

/-- Strict implication (5) ⇒ (3) at a point. At each stage the centre
still sees a fresh terminal state, so common belief always fails. -/
theorem stable_without_common :
    PointStable (stage i false false 0) c (live i) ∧
      ¬ ∃ n, Common ((stage i false false 0).iterateUpdate (live i) n) c (live i) := by
  constructor
  · refine ⟨0, fun n _ χ => ?_⟩
    rw [orbit, Model.iterateUpdate_zero]
    exact shift_truth i false n c χ (by simp)
  · rintro ⟨n, h⟩
    rw [orbit] at h
    have hrel : (stage i false false n).rel i c (u n) :=
      ⟨rfl, le_rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    exact Nat.lt_irrefl n ((live_height i false false n n).mp
      (h _ (.single ⟨i, hrel⟩)))

/-- No common bound over states even for the single formula `◇ᵢ ⊤`. -/
theorem live_unbounded :
    ¬ ∃ N, ∀ x n, N ≤ n →
      (((stage i false false 0).iterateUpdate (live i) n).Satisfies x (live i) ↔
       ((stage i false false 0).iterateUpdate (live i) N).Satisfies x (live i)) := by
  rintro ⟨N, h⟩
  have hd := h (u (N+1)) (N+1) (Nat.le_succ N)
  rw [orbit, orbit, live_height, live_height] at hd
  omega

/-! ## Knowing whether without convergence of knowledge -/

theorem outer_successor (n : Nat) (j : Agent) (x : State) :
    (stage i true false n).rel j w x ↔ j = i ∧ x = c := by
  cases x <;> simp [stage]

theorem all_whether (n : Nat) (j : Agent) (χ : Formula Nat Agent) :
    χ ∈ whether (stage i true false n) w j := by
  by_cases h : (stage i true false n).Satisfies c χ
  · left
    intro y hy
    rwa [((outer_successor i n j y).mp hy).2]
  · right
    intro y hy
    rwa [((outer_successor i n j y).mp hy).2, Model.satisfies_neg]

theorem centre_belief (n : Nat) :
    (stage i true false n).Satisfies c (.box i (live i)) ↔ n % 2 = 1 := by
  rw [Model.satisfies_box]
  constructor
  · intro h
    by_contra hodd
    have hrel : (stage i true false n).rel i c (u n) :=
      ⟨rfl, le_rfl, Or.inr ⟨rfl, Or.inr (by omega)⟩⟩
    exact Nat.lt_irrefl n ((live_height i true false n n).mp (h (u n) hrel))
  · intro hn y hy
    cases y with
    | w => simp [stage] at hy
    | c => simp [stage] at hy
    | u k =>
      rw [live_height]
      simp [stage] at hy
      omega

theorem knowledge_alternates (n : Nat) :
    Formula.box i (live i) ∈ knowledge
      ((stage i true false 0).iterateUpdate (live i) n) w i ↔ n % 2 = 1 := by
  rw [orbit]
  constructor
  · intro h
    exact (centre_belief i n).mp (h.2 c ((outer_successor i n i c).mpr ⟨rfl, rfl⟩))
  · intro h
    constructor
    · intro y hy
      rw [((outer_successor i n i y).mp hy).2]
      exact live_centre i true false n
    · intro y hy
      rw [((outer_successor i n i y).mp hy).2]
      exact (centre_belief i n).mpr h

/-- Strict implication (4) ⇒ (5) of the logical convergence theorem.
The initial point witnesses every knowing-whether limit. No set at all
can be the limit of the agent's knowledge. -/
theorem whether_without_knowledge :
    (∀ j, SetLimit
      (fun n => whether ((stage i true false 0).iterateUpdate (live i) n) w j)
      (whether (stage i true false 0) w j)) ∧
    (∀ T, ¬ SetLimit
      (fun n => knowledge ((stage i true false 0).iterateUpdate (live i) n) w i) T) := by
  constructor
  · intro j χ
    refine ⟨0, fun n _ => ?_⟩
    change χ ∈ whether ((stage i true false 0).iterateUpdate (live i) n) w j ↔ _
    rw [orbit]
    exact iff_of_true (all_whether i n j χ) (all_whether i 0 j χ)
  · intro T h
    obtain ⟨N, hN⟩ := h (.box i (live i))
    have hflip := (hN (2*N) (by omega)).trans (hN (2*N+1) (by omega)).symm
    rw [knowledge_alternates, knowledge_alternates] at hflip
    omega

/-! ## A truth change at any prescribed ordinal -/

open PropertiesOfPublicAnnouncementsAsOperators.OrdinalWitness

/-- Ordinals below `α`, with the strict descending relation for agent `i`. -/
def ordinalChain (α : Ordinal.{0}) : Model α.toType Nat Agent where
  rel j x y := j = i ∧ index y < index x
  val _ _ := False

theorem live_ordinal (α β : Ordinal.{0}) (x : α.toType) :
    (ordinalUpdate (ordinalChain i α) (live i) β).Satisfies x (live i) ↔ β < index x := by
  induction β using Ordinal.induction generalizing x with
  | h β ih =>
    change (ordinalUpdate (ordinalChain i α) (live i) β).Satisfies x
      (.dia i .verum) ↔ _
    rw [Model.satisfies_dia]
    constructor
    · rintro ⟨y, hxy, _⟩
      rw [ordinalUpdate_rel_iff] at hxy
      have h : β ≤ index y := (all_lt_iff_le β _).mp
        (fun γ hγ => (ih γ hγ y).mp (hxy.2 γ hγ))
      exact lt_of_le_of_lt h hxy.1.2
    · intro h
      obtain ⟨y, hy⟩ := exists_index (lt_trans h (index_lt x))
      refine ⟨y, ?_, Model.satisfies_verum _ _⟩
      rw [ordinalUpdate_rel_iff]
      refine ⟨⟨rfl, ?_⟩, fun γ hγ => (ih γ hγ y).mpr ?_⟩
      · rw [hy]; exact h
      · rw [hy]; exact hγ

/-- Every proposed ordinal bound fails on a model with top state `α+1`. -/
theorem live_ordinal_unbounded (α : Ordinal.{0}) :
    ∃ (W : Type) (M : Model W Nat Agent) (x : W),
      (ordinalUpdate M (live i) α).Satisfies x (live i) ∧
      ¬ (ordinalUpdate M (live i) (Order.succ α)).Satisfies x (live i) := by
  obtain ⟨x, hx⟩ := exists_index (Order.lt_succ (Order.succ α))
  refine ⟨_, ordinalChain i (Order.succ (Order.succ α)), x, ?_⟩
  rw [live_ordinal, live_ordinal, hx]
  exact ⟨Order.lt_succ α, lt_irrefl _⟩

theorem live_no_uniform_ordinal :
    ¬ ∃ α : Ordinal.{0}, ∀ {World : Type} (M : Model World Nat Agent) (x : World) β,
      α ≤ β → ((ordinalUpdate M (live i) β).Satisfies x (live i) ↔
        (ordinalUpdate M (live i) α).Satisfies x (live i)) := by
  rintro ⟨α, h⟩
  obtain ⟨W, M, x, ha, hs⟩ := live_ordinal_unbounded i α
  exact hs ((h M x (Order.succ α) (Order.le_succ α)).mpr ha)

end StabilizationAndConvergence.Examples
