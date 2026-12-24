import StabilizationAndConvergence.BeliefDynamics

/-! # A knowledge counterexample on an initially S5 model

The equivalence classes in Remark 29 are fibers of three index
functions. The shift by n identifies the original model with the submodel
induced by all states still targeted at stage n.
-/

namespace StabilizationAndConvergence.KnowledgeExample

open ClassificationSigmaValidity

inductive Agent
  | i | j | k
  deriving DecidableEq

open Agent

instance : Fintype Agent := ⟨{i, j, k}, by intro x; cases x <;> simp⟩

abbrev State := Bool × Nat

/-- The states (true, h) and (false, h) denote x_h and y_h. -/
def key : Agent → State → Nat
  | i, _ => 0
  | j, x => if x.1 then x.2 else x.2 + 1
  | k, x => if x.1 then x.2 + 1 else x.2

def stage (n : Nat) : Model State Nat Agent where
  rel a x y := key a x = key a y ∧ n ≤ y.2
  val q x := q = 0 ∧ x.1 = true

def w : State := (true, 1)

def φ : Formula Nat Agent :=
  .or (.conj (.atom 0) (.dia j (.neg (.atom 0))))
      (.conj (.neg (.atom 0)) (.dia k (.atom 0)))

theorem initial_s5 : IsS5 (stage 0) := by
  intro a
  refine ⟨fun x => ⟨rfl, Nat.zero_le _⟩, ?_, ?_⟩
  · exact fun hxy hyz => ⟨hxy.1.trans hyz.1, hyz.2⟩
  · exact fun hxy hxz => ⟨hxy.1.symm.trans hxz.1, hxz.2⟩

theorem announcement (n : Nat) (x : State) : (stage n).Satisfies x φ ↔ n < x.2 := by
  rcases x with ⟨b, h⟩
  cases b <;> simp [φ, stage, key] <;> constructor
  all_goals first | (rintro ⟨r, hr⟩; omega) | (intro hlt; exact ⟨h-1, by omega⟩)

theorem iterate (n : Nat) : (stage 0).iterateUpdate φ n = stage n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Model.iterateUpdate_succ, ih]
    apply Model.ext'
    · intro a x y
      rw [Model.update_rel, announcement]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Nat.le_of_lt h.2⟩, h.2⟩⟩
    · exact fun _ _ => Iff.rfl

def shift (n : Nat) (x : State) : State := (x.1, x.2+n)

theorem rel_shift (n : Nat) (a : Agent) (x y : State) :
    (stage n).rel a (shift n x) (shift n y) ↔ (stage 0).rel a x y := by
  cases a <;> cases hx : x.1 <;> cases hy : y.1 <;>
    simp [stage, key, shift, hx, hy] <;> omega

theorem shift_onto (n : Nat) (y : State) (h : n ≤ y.2) : ∃ x, y = shift n x := by
  exact ⟨(y.1, y.2-n), Prod.ext rfl (Nat.sub_add_cancel h).symm⟩

theorem satisfies_shift (n : Nat) (x : State) (χ : Formula Nat Agent) :
    (stage n).Satisfies (shift n x) χ ↔ (stage 0).Satisfies x χ := by
  induction χ generalizing x with
  | atom p => rfl
  | neg χ ih => exact not_congr (ih x)
  | conj χ ψ ihχ ihψ => exact and_congr (ihχ x) (ihψ x)
  | box a χ ih =>
    constructor
    · intro h y hy
      exact (ih y).mp (h _ ((rel_shift n a x y).mpr hy))
    · intro h y hy
      obtain ⟨z, rfl⟩ := shift_onto n y hy.2
      exact (ih z).mpr (h _ ((rel_shift n a x z).mp hy))

theorem constant_belief (n : Nat) : belief (stage n) w i = belief (stage 0) w i := by
  ext χ
  exact satisfies_shift n w (.box i χ)

def K (n : Nat) := knowledge ((stage 0).iterateUpdate φ n) w i

theorem K_eq (n : Nat) : K n = truth (stage n) w ∩ belief (stage 0) w i := by
  rw [K, iterate, knowledge, constant_belief]

theorem K_initial (n : Nat) (hn : n ≤ 1) : K n = belief (stage 0) w i := by
  rw [K_eq, ← constant_belief n]
  exact Set.inter_eq_self_of_subset_right (fun ⦃_⦄ h => h w ⟨rfl, hn⟩)

def δ (a : Agent) : Formula Nat Agent := .dia a .verum

theorem believes_δ (a : Agent) : δ a ∈ belief (stage 0) w i :=
  fun y _ => (Model.satisfies_dia _ _ _ _).mpr
    ⟨y, ⟨rfl, Nat.zero_le _⟩, Model.satisfies_verum _ _⟩

theorem knows_j (n : Nat) : δ j ∈ K n ↔ n ≤ 1 := by
  rw [K_eq, Set.mem_inter_iff, and_iff_left (believes_δ j)]
  change (stage n).Satisfies w (δ j) ↔ _
  rw [δ, Model.satisfies_dia]
  constructor
  · rintro ⟨⟨b, h⟩, ⟨he, hn⟩, _⟩
    cases b <;> simp [w, key] at he hn <;> omega
  · intro hn
    exact ⟨w, ⟨rfl, hn⟩, Model.satisfies_verum _ _⟩

theorem knows_k (n : Nat) : δ k ∈ K n ↔ n ≤ 2 := by
  rw [K_eq, Set.mem_inter_iff, and_iff_left (believes_δ k)]
  change (stage n).Satisfies w (δ k) ↔ _
  rw [δ, Model.satisfies_dia]
  constructor
  · rintro ⟨⟨b, h⟩, ⟨he, hn⟩, _⟩
    cases b <;> simp [w, key] at he hn <;> omega
  · intro hn
    exact ⟨(false, 2), ⟨rfl, hn⟩, Model.satisfies_verum _ _⟩

theorem knows_imp (n : Nat) :
    Formula.imp (δ k) (δ j) ∈ K n ↔ (δ k ∈ K n → δ j ∈ K n) := by
  have hb : Formula.imp (δ k) (δ j) ∈ belief (stage 0) w i :=
    fun y hy => (Model.satisfies_imp _ _ _ _).mpr fun _ => believes_δ j y hy
  rw [K_eq, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_inter_iff,
    and_iff_left hb, and_iff_left (believes_δ j), and_iff_left (believes_δ k)]
  exact Model.satisfies_imp _ _ _ _

/-- Equality of the first two sets is followed by a proper loss, then
by two incomparable sets. Thus neither direction of propagation for belief
extends to knowledge, and the K45 finite-successor hypothesis is essential. -/
theorem failure :
    K 0 = K 1 ∧ K 2 ⊂ K 1 ∧ ¬ K 2 ⊆ K 3 ∧ ¬ K 3 ⊆ K 2 := by
  have hj : δ j ∈ K 1 := (knows_j 1).mpr le_rfl
  have hj' : δ j ∉ K 2 := fun h => (by decide : ¬ 2 ≤ 1) ((knows_j 2).mp h)
  have hk : δ k ∈ K 2 := (knows_k 2).mpr le_rfl
  have hk' : δ k ∉ K 3 := fun h => (by decide : ¬ 3 ≤ 2) ((knows_k 3).mp h)
  refine ⟨(K_initial 0 (by decide)).trans (K_initial 1 le_rfl).symm,
    ⟨?_, fun h => hj' (h hj)⟩, fun h => hk' (h hk), ?_⟩
  · rw [K_eq 2, K_initial 1 le_rfl]
    exact Set.inter_subset_right
  · intro h
    have hi := (knows_imp 3).mpr fun he => (hk' he).elim
    exact hj' ((knows_imp 2).mp (h hi) hk)

theorem infinite_successors : {y | (stage 0).rel i w y}.Infinite := by
  intro hfin
  have he := BeliefDynamics.knowledge_stable_k45 (stage 0) w i φ
    initial_s5.isK45 hfin 0 (.inl failure.1.le) 2 (by decide)
  exact failure.2.1.2 he.ge

end StabilizationAndConvergence.KnowledgeExample
