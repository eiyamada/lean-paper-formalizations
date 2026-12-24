import PropertiesOfPublicAnnouncementsAsOperators.FiniteStabilization

/-!
# Truth stabilization over all models

Failure of a uniform bound yields a single model losing arrows at every step,
by the disjoint-union theorem for BPAL. A new root sees exactly the targets
first lost at even stages. This gives a single oscillating formula and a
failure of nonempty successor sets to persist at the first limit.
-/

namespace StabilizationAndConvergence.Global

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements
open PropertiesOfPublicAnnouncementsAsOperators

universe u v w

variable {World : Type u} {Atom : Type v} {Agent : Type w}
  {φ : Formula Atom Agent}

/-- Condition (7), also called (U) in the proof about epistemic sets. -/
def Uniform (φ : Formula Atom Agent) : Prop :=
  ∃ N : Nat, ∀ {W : Type u} (M : Model W Atom Agent),
    M.iterateUpdate φ (N + 1) = M.iterateUpdate φ N

/-- Condition (8). -/
def Individual (φ : Formula Atom Agent) : Prop :=
  ∀ {W : Type u} (M : Model W Atom Agent), ∃ N : Nat,
    M.iterateUpdate φ (N + 1) = M.iterateUpdate φ N

theorem individual_iff_uniform (φ : Formula Atom Agent) :
    Individual.{u} φ ↔ Uniform.{u} φ := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := bpal_finite_uniform.{u} φ (by
      intro W M
      obtain ⟨n, hn⟩ := h M
      exact ⟨n, (bpalStable_nat_iff M φ n).mpr hn⟩)
    exact ⟨N, fun M => (bpalStable_nat_iff M φ N).mp (hN M)⟩
  · rintro ⟨N,hN⟩ W M
    exact ⟨N, hN M⟩

theorem Uniform.tail (h : Uniform.{u} φ) :
    ∃ N : Nat, ∀ {W : Type u} (M : Model W Atom Agent) (n : Nat), N ≤ n →
      M.iterateUpdate φ n = M.iterateUpdate φ N := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun M n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact M.iterateUpdate_eq_of_step φ (hN M) k

/-- A target first failing the announcement at step `m`. -/
def Lost (M : Model World Atom Agent) (φ : Formula Atom Agent) (m : Nat) (y : World) :
    Prop := M.Survives φ m y ∧ ¬ (M.iterateUpdate φ m).Satisfies y φ

theorem exists_losses (h : ¬ Uniform.{u} φ) :
    ∃ (W : Type u) (M : Model W Atom Agent), ∀ m : Nat, ∃ y, Lost M φ m y := by
  classical
  have hn := mt (individual_iff_uniform.{u} φ).mp h
  unfold Individual at hn
  push_neg at hn
  obtain ⟨W, M, hM⟩ := hn
  refine ⟨W, M, fun m => ?_⟩
  by_contra hnone
  apply hM m
  apply Model.ext'
  · intro i x y
    rw [Model.iterateUpdate_succ, Model.update_rel]
    refine ⟨And.left, fun hxy => ⟨hxy, ?_⟩⟩
    by_contra hy
    exact hnone ⟨y, ((M.iterateUpdate_rel_iff φ m i x y).mp hxy).2, hy⟩
  · intro p x
    rfl

/-- Add a new point `none` with the specified root valuation. There are no
arrows back to it, hence all old worlds retain their original traces. -/
def rooted (M : Model World Atom Agent) (i : Agent) (targets : World → Prop)
    (b : Prop) : Model (Option World) Atom Agent where
  rel j x y := match x, y with
    | some x, some y => M.rel j x y
    | none, some y => j = i ∧ targets y
    | _, none => False
  val p x := match x with
    | some x => M.val p x
    | none => b

theorem rooted_truth (M : Model World Atom Agent) (i : Agent) (targets : World → Prop)
    (b : Prop) (φ : Formula Atom Agent) (n : Nat) (x : World) (ψ : Formula Atom Agent) :
    ((rooted M i targets b).iterateUpdate φ n).Satisfies (some x) ψ ↔
      (M.iterateUpdate φ n).Satisfies x ψ := by
  induction n using Nat.strong_induction_on generalizing x ψ with
  | h n ih =>
    have harrow (j : Agent) (y z : World) :
        ((rooted M i targets b).iterateUpdate φ n).rel j (some y) (some z) ↔
          (M.iterateUpdate φ n).rel j y z := by
      rw [Model.iterateUpdate_rel_iff, Model.iterateUpdate_rel_iff]
      apply and_congr Iff.rfl
      unfold Model.Survives
      exact forall_congr' fun k => forall_congr' fun hk => ih k hk z φ
    induction ψ generalizing x with
    | atom p => simp [Model.satisfies_atom, Model.iterateUpdate_val, rooted]
    | neg ψ ihψ => exact not_congr (ihψ x)
    | conj ψ χ ihψ ihχ => exact and_congr (ihψ x) (ihχ x)
    | box j ψ ihψ =>
      constructor
      · intro h y hxy
        exact (ihψ y).mp (h (some y) ((harrow j x y).mpr hxy))
      · intro h y hxy
        cases y with
        | some y => exact (ihψ y).mpr (h y ((harrow j x y).mp hxy))
        | none => exact False.elim ((Model.iterateUpdate_rel_iff _ _ _ _ _ _).mp hxy).1

/-- Targets at which deletion occurs at an even-numbered step. -/
def evenLoss (M : Model World Atom Agent) (φ : Formula Atom Agent) (y : World) : Prop :=
  ∃ k : Nat, Lost M φ (2*k) y

def oscillating (M : Model World Atom Agent) (φ : Formula Atom Agent)
    (i : Agent) (b : Prop) := rooted M i (evenLoss M φ) b

theorem no_return (M : Model World Atom Agent) (φ : Formula Atom Agent)
    (i : Agent) (b : Prop) (n : Nat) :
    ¬ ((oscillating M φ i b).iterateUpdate φ n).rel i none none := by
  intro h
  exact ((Model.iterateUpdate_rel_iff _ _ _ _ _ _).mp h).1

theorem root_arrow (M : Model World Atom Agent) (φ : Formula Atom Agent)
    (i : Agent) (b : Prop) (n : Nat) (y : World) :
    ((oscillating M φ i b).iterateUpdate φ n).rel i none (some y) ↔
      ∃ k : Nat, Lost M φ (2*k) y ∧ n ≤ 2*k := by
  rw [Model.iterateUpdate_rel_iff]
  constructor
  · rintro ⟨⟨_, k, hl⟩, hs⟩
    refine ⟨k, hl, le_of_not_gt fun hn => hl.2 ?_⟩
    exact (rooted_truth M i _ b φ (2*k) y φ).mp (hs (2*k) hn)
  · rintro ⟨k, hl, hn⟩
    exact ⟨⟨rfl, k, hl⟩, fun m hm =>
      (rooted_truth M i _ b φ m y φ).mpr (hl.1 m (lt_of_lt_of_le hm hn))⟩

theorem root_box_odd (M : Model World Atom Agent) (φ : Formula Atom Agent)
    (i : Agent) (b : Prop) (k : Nat) :
    ((oscillating M φ i b).iterateUpdate φ (2*k + 1)).Satisfies none (.box i φ) := by
  intro y hy
  cases y with
  | none => exact (no_return M φ i b _ hy).elim
  | some y =>
    obtain ⟨m, hl, hn⟩ := (root_arrow M φ i b _ y).mp hy
    exact (rooted_truth M i _ b φ _ y φ).mpr (hl.1 _ (by omega))

theorem root_not_box_even {M : Model World Atom Agent}
    (h : ∀ n, ∃ y, Lost M φ n y) (i : Agent) (b : Prop) (k : Nat) :
    ¬ ((oscillating M φ i b).iterateUpdate φ (2*k)).Satisfies none (.box i φ) := by
  obtain ⟨y, hl⟩ := h (2*k)
  intro hbox
  have hy := (root_arrow M φ i b (2*k) y).mpr ⟨k, hl, le_rfl⟩
  exact hl.2 ((rooted_truth M i _ b φ _ y φ).mp (hbox (some y) hy))

/-- Truth stabilization just for `□ᵢ φ` at all points suffices for (U). -/
theorem uniform_of_box (i : Agent)
    (h : ∀ {W : Type u} (M : Model W Atom Agent) (x : W), ∃ N : Nat, ∀ n ≥ N,
      (M.iterateUpdate φ n).Satisfies x (.box i φ) ↔
      (M.iterateUpdate φ N).Satisfies x (.box i φ)) : Uniform.{u} φ := by
  by_contra hn
  obtain ⟨W, M, hl⟩ := exists_losses hn
  obtain ⟨N, hN⟩ := h (oscillating M φ i False) none
  exact root_not_box_even hl i False N ((hN (2*N) (by omega)).mpr
    ((hN (2*N+1) (by omega)).mp (root_box_odd M φ i False N)))

/-- Truth at a stage agrees with truth at the threshold. -/
def Agrees (M : Model World Atom Agent) (φ ψ : Formula Atom Agent) (x : World)
    (N n : Nat) : Prop :=
  (M.iterateUpdate φ n).Satisfies x ψ ↔ (M.iterateUpdate φ N).Satisfies x ψ

/-- All eight finite quantifier patterns, with (7) as their common equivalent. -/
theorem truth_stabilization [Nonempty Agent] (φ : Formula Atom Agent) :
    ((∀ {W : Type u} (M : Model W Atom Agent) (x : W) ψ, ∃ N, ∀ n ≥ N,
      Agrees M φ ψ x N n) ↔ Uniform.{u} φ) ∧
    ((∀ {W : Type u} (M : Model W Atom Agent) (x : W), ∃ N, ∀ ψ n, N ≤ n →
      Agrees M φ ψ x N n) ↔ Uniform.{u} φ) ∧
    ((∀ {W : Type u} (M : Model W Atom Agent) ψ, ∃ N, ∀ x n, N ≤ n →
      Agrees M φ ψ x N n) ↔ Uniform.{u} φ) ∧
    ((∀ {W : Type u} (M : Model W Atom Agent), ∃ N, ∀ x ψ n, N ≤ n →
      Agrees M φ ψ x N n) ↔ Uniform.{u} φ) ∧
    ((∀ ψ, ∃ N, ∀ {W : Type u} (M : Model W Atom Agent) (x : W) n, N ≤ n →
      Agrees M φ ψ x N n) ↔ Uniform.{u} φ) ∧
    ((∃ N, ∀ ψ, ∀ {W : Type u} (M : Model W Atom Agent) (x : W) n, N ≤ n →
      Agrees M φ ψ x N n) ↔ Uniform.{u} φ) ∧
    (Individual.{u} φ ↔ Uniform.{u} φ) := by
  let i := Classical.arbitrary Agent
  have bound (h : Uniform.{u} φ) :
      ∃ N, ∀ {W : Type u} (M : Model W Atom Agent) x ψ n, N ≤ n → Agrees M φ ψ x N n := by
    obtain ⟨N, hN⟩ := h.tail
    exact ⟨N, fun M x ψ n hn => Model.satisfies_congr (hN M n hn) x ψ⟩
  refine ⟨⟨fun h => uniform_of_box i (fun M x => h M x (.box i φ)), ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, individual_iff_uniform φ⟩
  · intro h W M x ψ
    obtain ⟨N, hN⟩ := bound h
    exact ⟨N, hN M x ψ⟩
  · intro h
    apply uniform_of_box i
    intro W M x
    obtain ⟨N, hN⟩ := h M x
    exact ⟨N, hN (.box i φ)⟩
  · intro h W M x
    obtain ⟨N, hN⟩ := bound h
    exact ⟨N, hN M x⟩
  · intro h
    apply uniform_of_box i
    intro W M x
    obtain ⟨N, hN⟩ := h M (.box i φ)
    exact ⟨N, hN x⟩
  · intro h W M ψ
    obtain ⟨N, hN⟩ := bound h
    exact ⟨N, fun x => hN M x ψ⟩
  · intro h
    apply uniform_of_box i
    intro W M x
    obtain ⟨N, hN⟩ := h M
    exact ⟨N, hN x (.box i φ)⟩
  · intro h W M
    obtain ⟨N, hN⟩ := bound h
    exact ⟨N, hN M⟩
  · intro h
    apply uniform_of_box i
    intro W M x
    obtain ⟨N, hN⟩ := h (.box i φ)
    exact ⟨N, hN M x⟩
  · intro h ψ
    obtain ⟨N, hN⟩ := bound h
    exact ⟨N, fun M x => hN M x ψ⟩
  · rintro ⟨N, hN⟩
    exact uniform_of_box i (fun M x => ⟨N, hN (.box i φ) M x⟩)
  · intro h
    obtain ⟨N, hN⟩ := bound h
    exact ⟨N, fun ψ {W} M x => hN M x ψ⟩

/-- Truth at an ordinal stage agrees with truth at the ordinal threshold. -/
def OrdAgrees (M : Model World Atom Agent) (φ ψ : Formula Atom Agent) (x : World)
    (α β : Ordinal.{max u w}) : Prop :=
  (ordinalUpdate M φ β).Satisfies x ψ ↔ (ordinalUpdate M φ α).Satisfies x ψ

def OrdUniform (φ : Formula Atom Agent) : Prop :=
  ∃ α : Ordinal.{max u w}, ∀ {W : Type u} (M : Model W Atom Agent),
    ordinalUpdate M φ (Order.succ α) = ordinalUpdate M φ α

/-- The transfinite versions of (5)–(7). Stabilization for φ itself forces
model stabilization one step later. -/
theorem ordinal_truth_uniform (φ : Formula Atom Agent) :
    ((∀ ψ, ∃ α, ∀ {W : Type u} (M : Model W Atom Agent) x β, α ≤ β →
      OrdAgrees M φ ψ x α β) ↔ OrdUniform.{u} φ) ∧
    ((∃ α, ∀ ψ, ∀ {W : Type u} (M : Model W Atom Agent) x β, α ≤ β →
      OrdAgrees M φ ψ x α β) ↔ OrdUniform.{u} φ) := by
  have bound (h : OrdUniform.{u} φ) :
      ∃ α, ∀ ψ, ∀ {W : Type u} (M : Model W Atom Agent) x β, α ≤ β →
        OrdAgrees M φ ψ x α β := by
    obtain ⟨α, hα⟩ := h
    exact ⟨α, fun ψ {W} M x _ hβ =>
      Model.satisfies_congr (ordinalUpdate_eq_of_ge_of_step M φ (hα M) hβ) x ψ⟩
  have step (α : Ordinal.{max u w})
      (ha : ∀ {W : Type u} (M : Model W Atom Agent) x β, α ≤ β →
        OrdAgrees M φ φ x α β) : OrdUniform.{u} φ := by
    refine ⟨Order.succ α, fun M => ?_⟩
    rw [ordinalUpdate_succ]
    apply Model.ext'
    · intro i x y
      rw [Model.update_rel]
      refine ⟨And.left, fun hxy => ⟨hxy, ?_⟩⟩
      apply (ha M y _ (Order.le_succ α)).mpr
      rw [ordinalUpdate_succ, Model.update_rel] at hxy
      exact hxy.2
    · intro p x
      rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, bound⟩⟩
  · intro h
    obtain ⟨α, hα⟩ := h φ
    exact step α hα
  · intro h ψ
    obtain ⟨α, hα⟩ := bound h
    exact ⟨α, hα ψ⟩
  · rintro ⟨α,hα⟩
    exact step α (hα φ)

/-- The transfinite versions of (1)–(4) and (8) hold unconditionally. -/
theorem ordinal_truth_individual (φ : Formula Atom Agent) :
    (∀ {W : Type u} (M : Model W Atom Agent) x ψ, ∃ α, ∀ β ≥ α,
      OrdAgrees M φ ψ x α β) ∧
    (∀ {W : Type u} (M : Model W Atom Agent) x, ∃ α, ∀ ψ β, α ≤ β →
      OrdAgrees M φ ψ x α β) ∧
    (∀ {W : Type u} (M : Model W Atom Agent) ψ, ∃ α, ∀ x β, α ≤ β →
      OrdAgrees M φ ψ x α β) ∧
    (∀ {W : Type u} (M : Model W Atom Agent), ∃ α, ∀ x ψ β, α ≤ β →
      OrdAgrees M φ ψ x α β) ∧
    (∀ {W : Type u} (M : Model W Atom Agent), ∃ α,
      ordinalUpdate M φ (Order.succ α) = ordinalUpdate M φ α) := by
  have bound {W : Type u} (M : Model W Atom Agent) :
      ∃ α, ∀ x ψ β, α ≤ β → OrdAgrees M φ ψ x α β := by
    obtain ⟨α, hα⟩ := exists_ordinalUpdate_stableStep M φ
    exact ⟨α, fun x ψ _ hβ =>
      Model.satisfies_congr (ordinalUpdate_eq_of_ge_of_step M φ hα hβ) x ψ⟩
  refine ⟨?_, ?_, ?_, bound, fun M => exists_ordinalUpdate_stableStep M φ⟩
  · intro W M x ψ
    obtain ⟨α, hα⟩ := bound M
    exact ⟨α, hα x ψ⟩
  · intro W M x
    obtain ⟨α, hα⟩ := bound M
    exact ⟨α, hα x⟩
  · intro W M ψ
    obtain ⟨α, hα⟩ := bound M
    exact ⟨α, fun x => hα x ψ⟩

/-- Preservation of consistency of belief at the first limit. -/
def OmegaConsistent (φ : Formula Atom Agent) (i : Agent) : Prop :=
  ∀ {W : Type u} (M : Model W Atom Agent) (x : W),
    (∀ n, ∃ y, (M.iterateUpdate φ n).rel i x y) →
    ∃ y, (ordinalUpdate M φ Ordinal.omega0).rel i x y

/-- Preservation of consistency of belief at every nonzero limit. -/
def LimitConsistent (φ : Formula Atom Agent) (i : Agent) : Prop :=
  ∀ α : Ordinal.{max u w}, Order.IsSuccLimit α →
    ∀ {W : Type u} (M : Model W Atom Agent) (x : W),
      (∀ β < α, ∃ y, (ordinalUpdate M φ β).rel i x y) →
      ∃ y, (ordinalUpdate M φ α).rel i x y

theorem Uniform.limit (h : Uniform.{u} φ) (i : Agent) : LimitConsistent.{u} φ i := by
  obtain ⟨N, hN⟩ := h
  intro α ha W M x hne
  have hlt (n : Nat) : (n : Ordinal.{max u w}) < α := by
    induction n with
    | zero => simpa using ha.bot_lt
    | succ n ih => rw [Ordinal.natCast_succ]; exact ha.succ_lt ih
  have hs : ordinalUpdate M φ (Order.succ (N : Ordinal.{max u w})) =
      ordinalUpdate M φ N := (bpalStable_nat_iff M φ N).mpr (hN M)
  rw [ordinalUpdate_eq_of_ge_of_step M φ hs (hlt N).le]
  exact hne N (hlt N)

theorem LimitConsistent.omega {i : Agent} (h : LimitConsistent.{u} φ i) :
    OmegaConsistent.{u} φ i := by
  intro W M x hne
  apply h Ordinal.omega0 Ordinal.isSuccLimit_omega0 M x
  intro β hβ
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hβ
  rw [ordinalUpdate_natCast]
  exact hne n

theorem OmegaConsistent.uniform {i : Agent} (h : OmegaConsistent.{u} φ i) :
    Uniform.{u} φ := by
  by_contra hn
  obtain ⟨W, M, hl⟩ := exists_losses hn
  let A := oscillating M φ i False
  have hne (n : Nat) : ∃ y, (A.iterateUpdate φ n).rel i none y := by
    obtain ⟨y, hy⟩ := hl (2*n)
    exact ⟨some y, (root_arrow M φ i False n y).mpr ⟨n, hy, by omega⟩⟩
  obtain ⟨y, hy⟩ := h A none hne
  have harr (n : Nat) : (A.iterateUpdate φ n).rel i none y := by
    rw [← ordinalUpdate_natCast]
    exact ordinalUpdate_rel_antitone A φ (Ordinal.nat_lt_omega0 n).le hy
  cases y with
  | none => exact no_return M φ i False 0 (harr 0)
  | some y =>
    obtain ⟨k, hk, _⟩ := (root_arrow M φ i False 0 y).mp (harr 0)
    have hx := harr (2*k + 1)
    rw [Model.iterateUpdate_succ, Model.update_rel] at hx
    exact hk.2 ((rooted_truth M i _ False φ _ y φ).mp hx.2)

end StabilizationAndConvergence.Global
