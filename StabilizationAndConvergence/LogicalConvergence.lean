import StabilizationAndConvergence.Pointed

/-! # Theorem 26. Logical convergence of the five epistemic observations -/

namespace StabilizationAndConvergence

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements
open PropertiesOfPublicAnnouncementsAsOperators

variable {World Other Atom Agent : Type} {M : Model World Atom Agent}
  {A : Model Other Atom Agent} {x : World} {a : Other} {φ : Formula Atom Agent}

inductive Observation where
  | B | D | K | W | I

namespace Observation

def readAt (o : Observation) (M : Model World Atom Agent) (x : World) (i : Agent) :
    Set (Formula Atom Agent) :=
  match o with
  | B => belief M x i
  | D => possible M x i
  | K => knowledge M x i
  | W => whether M x i
  | I => ignorance M x i

def test (o : Observation) (i : Agent) (ψ : Formula Atom Agent) : Formula Atom Agent :=
  match o with
  | B => .box i ψ
  | D => .dia i ψ
  | K => .conj ψ (.box i ψ)
  | W => .or (.box i ψ) (.box i (.neg ψ))
  | I => .neg (.or (.box i ψ) (.box i (.neg ψ)))

theorem mem_iff (o : Observation) (i : Agent) (ψ : Formula Atom Agent) :
    ψ ∈ o.readAt M x i ↔ M.Satisfies x (o.test i ψ) := by
  cases o with
  | B | D | K => rfl
  | W => exact (Model.satisfies_or _ _ _ _).symm
  | I => exact not_congr (Model.satisfies_or _ _ _ _).symm

end Observation

def ObservedLimit (o : Observation) (M : Model World Atom Agent) (x : World)
    (φ : Formula Atom Agent) (A : Model Other Atom Agent) (a : Other) :=
  ∀ i, SetLimit (fun n => o.readAt (M.iterateUpdate φ n) x i) (o.readAt A a i)

def HasObservation (o : Observation) (M : Model World Atom Agent) (x : World)
    (φ : Formula Atom Agent) :=
  ∃ (V : Type) (N : Model V Atom Agent) (y : V), ObservedLimit o M x φ N y

theorem LogicalLimit.observed (h : LogicalLimit M x φ A a) (o : Observation) :
    ObservedLimit o M x φ A a := by
  intro i ψ
  obtain ⟨N, hN⟩ := h (o.test i ψ)
  exact ⟨N, fun n hn => (o.mem_iff i ψ).trans ((hN n hn).trans (o.mem_iff i ψ).symm)⟩

theorem HasLimit.observed (h : HasLimit M x φ) (o : Observation) :
    HasObservation o M x φ := by
  obtain ⟨V, N, y, hy⟩ := h
  exact ⟨V, N, y, hy.observed o⟩

private def Settles (P : Nat → Prop) := ∃ N, ∀ n ≥ N, P n ↔ P N

private theorem Settles.neg {P : Nat → Prop} (h : Settles P) :
    Settles (fun n => ¬ P n) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn => not_congr (hN n hn)⟩

private theorem combine {P Q : Nat → Prop} (hp : Settles P) (hq : Settles Q)
    (op : Prop → Prop → Prop) : Settles (fun n => op (P n) (Q n)) := by
  obtain ⟨N, hN⟩ := hp
  obtain ⟨K, hK⟩ := hq
  have eq (n) (hn : max N K ≤ n) : op (P n) (Q n) ↔ op (P N) (Q K) := by
    rw [hN n (le_trans (le_max_left _ _) hn), hK n (le_trans (le_max_right _ _) hn)]
  exact ⟨max N K, fun n hn => (eq n hn).trans (eq _ le_rfl).symm⟩

private theorem settles_of_limit {α : Type} {S : Nat → Set α} {T : Set α}
    (h : SetLimit S T) (ψ : α) : Settles (fun n => ψ ∈ S n) := by
  obtain ⟨N, hN⟩ := h ψ
  exact ⟨N, fun n hn => (hN n hn).trans (hN N le_rfl).symm⟩

/-- The box can be recovered from the truth of its argument and two
knowledge tests, even at an irreflexive world. -/
theorem box_iff_knowledge (i : Agent) (ψ : Formula Atom Agent) :
    M.Satisfies x (.box i ψ) ↔
      ψ ∈ knowledge M x i ∨
        (¬ M.Satisfies x ψ) ∧ Formula.or ψ (.box i ψ) ∈ knowledge M x i := by
  constructor
  · intro hb
    by_cases hp : M.Satisfies x ψ
    · exact Or.inl ⟨hp, hb⟩
    · exact Or.inr ⟨hp, (Model.satisfies_or _ _ _ _).mpr (Or.inr hb),
        fun y e => (Model.satisfies_or _ _ _ _).mpr (Or.inl (hb y e))⟩
  · rintro (hk | ⟨hn, hk⟩)
    · exact hk.2
    · exact ((Model.satisfies_or _ _ _ _).mp hk.1).resolve_left hn

private theorem from_boxes
    (hb : ∀ i ψ, Settles (fun n => (M.iterateUpdate φ n).Satisfies x ψ) →
      Settles (fun n => (M.iterateUpdate φ n).Satisfies x (.box i ψ))) :
    HasLimit M x φ := by
  apply hasLimit_iff_pointwise.mpr
  intro ψ
  change Settles (fun n => (M.iterateUpdate φ n).Satisfies x ψ)
  induction ψ with
  | atom p => exact ⟨0, fun n _ => M.iterateUpdate_val φ n p x⟩
  | neg ψ ih => exact ih.neg
  | conj ψ χ ih₁ ih₂ => exact combine ih₁ ih₂ And
  | box i ψ ih => exact hb i ψ ih

theorem belief_limit_iff : HasObservation .B M x φ ↔ HasLimit M x φ := by
  refine ⟨?_, fun h => h.observed .B⟩
  rintro ⟨V, N, y, h⟩
  exact from_boxes fun i ψ _ => settles_of_limit (h i) ψ

theorem possible_limit_iff : HasObservation .D M x φ ↔ HasLimit M x φ := by
  refine ⟨?_, fun h => h.observed .D⟩
  rintro ⟨V, N, y, h⟩
  apply from_boxes
  intro i ψ _
  have dual (n : Nat) :
      (M.iterateUpdate φ n).Satisfies x (.box i ψ) ↔
        ¬ ψ.neg ∈ Observation.D.readAt (M.iterateUpdate φ n) x i := by
    rw [Observation.mem_iff, Observation.test, Model.not_satisfies_dia]
    simp
  obtain ⟨K, hk⟩ := (settles_of_limit (h i) ψ.neg).neg
  exact ⟨K, fun n hn => (dual n).trans ((hk n hn).trans (dual K).symm)⟩

theorem knowledge_limit_iff : HasObservation .K M x φ ↔ HasLimit M x φ := by
  refine ⟨?_, fun h => h.observed .K⟩
  rintro ⟨V, N, y, h⟩
  apply from_boxes
  intro i ψ ih
  obtain ⟨K, hk⟩ := combine (settles_of_limit (h i) ψ)
    (combine ih.neg (settles_of_limit (h i) (ψ.or (.box i ψ))) And) Or
  exact ⟨K, fun n hn => (box_iff_knowledge i ψ).trans
    ((hk n hn).trans (box_iff_knowledge i ψ).symm)⟩

theorem whether_limit_iff : HasObservation .W M x φ ↔ HasObservation .I M x φ := by
  constructor
  · rintro ⟨V, N, y, h⟩
    refine ⟨V, N, y, fun i ψ => ?_⟩
    obtain ⟨K, hk⟩ := h i ψ
    exact ⟨K, fun n hn => not_congr (hk n hn)⟩
  · rintro ⟨V, N, y, h⟩
    refine ⟨V, N, y, fun i ψ => ?_⟩
    obtain ⟨K, hk⟩ := h i ψ
    exact ⟨K, fun n hn => not_iff_not.mp (hk n hn)⟩

theorem logical_convergence (M : Model World Atom Agent) (x : World) (φ : Formula Atom Agent) :
    (HasLimit M x φ ↔ HasObservation .B M x φ) ∧
    (HasObservation .B M x φ ↔ HasObservation .D M x φ) ∧
    (HasObservation .D M x φ ↔ HasObservation .K M x φ) ∧
    (HasObservation .K M x φ → HasObservation .W M x φ) ∧
    (HasObservation .W M x φ ↔ HasObservation .I M x φ) :=
  ⟨belief_limit_iff.symm, belief_limit_iff.trans possible_limit_iff.symm,
    possible_limit_iff.trans knowledge_limit_iff.symm,
    fun h => (knowledge_limit_iff.mp h).observed .W, whether_limit_iff⟩

theorem imageFinite_limits (hf : ImageFinite (M.generatedSubmodel x))
    (φ : Formula Atom Agent) :
    LogicalLimit M x φ (ordinalUpdate M φ Ordinal.omega0) x ∧
    ∀ o, ObservedLimit o M x φ (ordinalUpdate M φ Ordinal.omega0) x :=
  let hl := (generated_imageFinite hf φ).1
  ⟨hl, hl.observed⟩

theorem ordinal_limits (M : Model World Atom Agent) (x : World) (φ : Formula Atom Agent) :
    ∃ α, SetLimit (fun β => truth (ordinalUpdate M φ β) x) (truth (ordinalUpdate M φ α) x) ∧
      ∀ (o : Observation) i, SetLimit (fun β => o.readAt (ordinalUpdate M φ β) x i)
        (o.readAt (ordinalUpdate M φ α) x i) := by
  obtain ⟨α, hs⟩ := exists_ordinalUpdate_stableStep M φ
  refine ⟨α, fun ψ => ⟨α, fun β hβ => ?_⟩, fun o i ψ => ⟨α, fun β hβ => ?_⟩⟩ <;>
    simp only [ordinalUpdate_eq_of_ge_of_step M φ hs hβ]

end StabilizationAndConvergence
