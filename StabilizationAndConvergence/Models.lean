import StabilizationAndConvergence.Pointed
import PropertiesOfPublicAnnouncementsAsOperators.Preservation

/-! # Theorem 18 and Remark 20. Stabilization and convergence of a fixed model -/

namespace StabilizationAndConvergence

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements
open PropertiesOfPublicAnnouncementsAsOperators

variable {World Other Atom Agent : Type}
  {M : Model World Atom Agent} {A : Model Other Atom Agent} {φ : Formula Atom Agent}

def GloballyEquivalent (M : Model World Atom Agent) (A : Model Other Atom Agent) :=
  ∀ ψ, (∀ x, M.Satisfies x ψ) ↔ (∀ y, A.Satisfies y ψ)

def Total (Z : World → Other → Prop) :=
  (∀ x, ∃ y, Z x y) ∧ (∀ y, ∃ x, Z x y)

def TotallyBisimilar (M : Model World Atom Agent) (A : Model Other Atom Agent) :=
  ∃ Z, Bisimulates M A Z ∧ Total Z ∧ ∃ x y, Z x y

def PointedIsomorphic (M : Model World Atom Agent) (x : World)
    (A : Model Other Atom Agent) (a : Other) :=
  ∃ f : World ≃ Other, (∀ p u, M.val p u ↔ A.val p (f u)) ∧
    (∀ i u v, M.rel i u v ↔ A.rel i (f u) (f v)) ∧ f x = a

def PointedBisimilar (M : Model World Atom Agent) (x : World)
    (A : Model Other Atom Agent) (a : Other) :=
  ∃ Z, Bisimulates M A Z ∧ Z x a

def PointedTotallyBisimilar (M : Model World Atom Agent) (x : World)
    (A : Model Other Atom Agent) (a : Other) :=
  ∃ Z, Bisimulates M A Z ∧ Total Z ∧ Z x a

def StatewiseLimit {ι : Type*} [LE ι] (f : ι → Model World Atom Agent)
    (M : Model World Atom Agent) :=
  ∀ x, SetLimit (fun n => truth (f n) x) (truth M x)

def UniformLimit {ι : Type*} [LE ι] (f : ι → Model World Atom Agent)
    (M : Model World Atom Agent) :=
  ∀ ψ, ∃ N, ∀ n, N ≤ n → ∀ x, (f n).Satisfies x ψ ↔ M.Satisfies x ψ

/-- Theorem 18 (8). A single model on the original carrier witnesses
convergence simultaneously at every state. -/
def HasStatewiseLimit (M : Model World Atom Agent) (φ : Formula Atom Agent) :=
  ∃ B : Model World Atom Agent, StatewiseLimit (M.iterateUpdate φ) B

/-- Theorem 18 (9). The bound for each formula works at every state. -/
def HasUniformLimit (M : Model World Atom Agent) (φ : Formula Atom Agent) :=
  ∃ B : Model World Atom Agent, UniformLimit (M.iterateUpdate φ) B

theorem UniformLimit.statewise {ι : Type*} [LE ι] {f : ι → Model World Atom Agent}
    (h : UniformLimit f M) : StatewiseLimit f M := by
  intro x ψ
  obtain ⟨N, hN⟩ := h ψ
  exact ⟨N, fun n hn => hN n hn x⟩

theorem HasUniformLimit.statewise (h : HasUniformLimit M φ) : HasStatewiseLimit M φ := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, hB.statewise⟩

theorem HasStatewiseLimit.pointwise (h : HasStatewiseLimit M φ) (x : World) :
    Pointwise M x φ := by
  obtain ⟨B, hB⟩ := h
  exact hasLimit_iff_pointwise.mp ⟨World, B, x, hB x⟩

theorem Isomorphic.total [Nonempty World] (h : Isomorphic M A) : TotallyBisimilar M A := by
  obtain ⟨f, hv, hr⟩ := h
  refine ⟨fun x y => f x = y, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
    ⟨fun x => ⟨f x, rfl⟩, f.surjective⟩, Classical.arbitrary World, _, rfl⟩
  · rintro x _ rfl p
    exact hv p x
  · rintro x _ rfl i v e
    obtain ⟨y, rfl⟩ := f.surjective v
    exact ⟨y, (hr i x y).mpr e, rfl⟩
  · rintro x _ rfl p
    exact hv p x
  · rintro x _ rfl i y e
    exact ⟨f y, (hr i x y).mp e, rfl⟩

theorem TotallyBisimilar.global (h : TotallyBisimilar M A) : GloballyEquivalent M A := by
  obtain ⟨Z, hb, ⟨hl, hr⟩, _⟩ := h
  intro ψ
  constructor
  · intro ht y
    obtain ⟨x, hx⟩ := hr y
    exact (hb.satisfies_iff hx ψ).mp (ht x)
  · intro ht x
    obtain ⟨y, hy⟩ := hl x
    exact (hb.satisfies_iff hy ψ).mpr (ht y)

theorem iso_refl (M : Model World Atom Agent) : Isomorphic M M :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

def AcrossStates (M : Model World Atom Agent) (φ : Formula Atom Agent) :=
  ∀ ψ, ∃ N, ∀ x n, N ≤ n →
    ((M.iterateUpdate φ n).Satisfies x ψ ↔ (M.iterateUpdate φ N).Satisfies x ψ)

def AcrossBoth (M : Model World Atom Agent) (φ : Formula Atom Agent) :=
  ∃ N, ∀ x ψ n, N ≤ n →
    ((M.iterateUpdate φ n).Satisfies x ψ ↔ (M.iterateUpdate φ N).Satisfies x ψ)

def FiniteFixed (M : Model World Atom Agent) (φ : Formula Atom Agent) :=
  ∃ N, M.iterateUpdate φ N = M.iterateUpdate φ (N+1)

/-- (9) → (3). Compare both stages with the same limit at each state. -/
theorem HasUniformLimit.acrossStates (h : HasUniformLimit M φ) : AcrossStates M φ := by
  obtain ⟨B, hB⟩ := h
  intro ψ
  obtain ⟨N, hN⟩ := hB ψ
  exact ⟨N, fun x n hn => (hN n hn x).trans (hN N le_rfl x).symm⟩

theorem AcrossStates.fixed (h : AcrossStates M φ) : FiniteFixed M φ := by
  obtain ⟨N, hN⟩ := h φ
  refine ⟨N+1, Eq.symm (fixed_iff_mutual.mpr ?_)⟩
  exact fun _ _ y e => (hN y _ (Nat.le_succ N)).mpr e.2

theorem FiniteFixed.tail (h : FiniteFixed M φ) : StableModulo Eq (M.iterateUpdate φ) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [Model.iterateUpdate_succ, ih]; exact hN.symm

/-- (7) → (9) with the stable stage itself as the limit model. -/
theorem uniformLimit_of_stable (h : StableModulo Eq (M.iterateUpdate φ)) :
    HasUniformLimit M φ := by
  obtain ⟨N, hN⟩ := h
  exact ⟨M.iterateUpdate φ N, fun ψ => ⟨N, fun n hn x =>
    Model.satisfies_congr (hN n hn) x ψ⟩⟩

theorem uniformLimit_iff_fixed : HasUniformLimit M φ ↔ FiniteFixed M φ :=
  ⟨fun h => h.acrossStates.fixed, fun h => uniformLimit_of_stable h.tail⟩

/-- Theorem 18. Conditions (3)–(7) and (9) have (6) as their common
equivalent. The last four implications are separated in Separations.lean. -/
theorem model_stabilization (M : Model World Atom Agent) (φ : Formula Atom Agent) :
    (AcrossStates M φ ↔ FiniteFixed M φ) ∧
    (AcrossBoth M φ ↔ FiniteFixed M φ) ∧
    ((∃ N, Mutual (M.iterateUpdate φ N) φ) ↔ FiniteFixed M φ) ∧
    (StableModulo Eq (M.iterateUpdate φ) ↔ FiniteFixed M φ) ∧
    (HasUniformLimit M φ ↔ FiniteFixed M φ) ∧
    (AcrossBoth M φ → ∀ x, PointStable M x φ) ∧
    ((∀ x, PointStable M x φ) → ∀ x, Pointwise M x φ) ∧
    (HasUniformLimit M φ → HasStatewiseLimit M φ) ∧
    (HasStatewiseLimit M φ → ∀ x, Pointwise M x φ) := by
  have both : FiniteFixed M φ → AcrossBoth M φ := by
    intro h
    obtain ⟨N, hN⟩ := h.tail
    exact ⟨N, fun x ψ n hn => Model.satisfies_congr (hN n hn) x ψ⟩
  have states : AcrossBoth M φ → AcrossStates M φ := by
    rintro ⟨N, h⟩ ψ
    exact ⟨N, fun x => h x ψ⟩
  refine ⟨⟨AcrossStates.fixed, fun h => states (both h)⟩,
    ⟨fun h => (states h).fixed, both⟩, ?_, ⟨?_, FiniteFixed.tail⟩,
    uniformLimit_iff_fixed, ?_, fun h x => (h x).pointwise,
    HasUniformLimit.statewise, HasStatewiseLimit.pointwise⟩
  · exact exists_congr fun N => fixed_iff_mutual.symm.trans eq_comm
  · rintro ⟨N, hN⟩
    exact ⟨N, (hN _ (Nat.le_succ N)).symm⟩
  · rintro ⟨N, hN⟩ x
    exact ⟨N, fun n hn ψ => hN x ψ n hn⟩

/-- Remark 20. A comparison with *every* later ordinal includes a fixed
stage. Global validity of each individual box transfers mutual belief back. -/
theorem stable_iff_global_tail (M : Model World Atom Agent) (φ : Formula Atom Agent)
    (α : Ordinal.{0}) :
    BPALStable M φ α ↔ ∀ β ≥ α, GloballyEquivalent (ordinalUpdate M φ β) (ordinalUpdate M φ α) := by
  constructor
  · intro hs β hβ
    rw [ordinalUpdate_eq_of_ge_of_step M φ hs hβ]
    exact fun _ => Iff.rfl
  · intro h
    obtain ⟨ρ, hρ⟩ := exists_ordinalUpdate_stableStep M φ
    have ht := h (max α ρ) (le_max_left _ _)
    rw [ordinalUpdate_eq_of_ge_of_step M φ hρ (le_max_right _ _)] at ht
    exact (stable_iff_mutual _).mpr fun i =>
      (ht (.box i φ)).mp ((stable_iff_mutual ρ).mp hρ i)

theorem stable_iff_structural_tail [Nonempty World] (M : Model World Atom Agent)
    (φ : Formula Atom Agent) (α : Ordinal.{0}) :
    (BPALStable M φ α ↔ ∀ β ≥ α, Isomorphic (ordinalUpdate M φ β) (ordinalUpdate M φ α)) ∧
    (BPALStable M φ α ↔ ∀ β ≥ α, TotallyBisimilar (ordinalUpdate M φ β) (ordinalUpdate M φ α)) := by
  have iso (hs : BPALStable M φ α) (β) (hb : α ≤ β) :
      Isomorphic (ordinalUpdate M φ β) (ordinalUpdate M φ α) := by
    rw [ordinalUpdate_eq_of_ge_of_step M φ hs hb]
    exact iso_refl _
  refine ⟨⟨iso, fun h => (stable_iff_global_tail M φ α).mpr fun β hb =>
    (h β hb).total.global⟩, ⟨fun h β hb => (iso h β hb).total, fun h =>
    (stable_iff_global_tail M φ α).mpr fun β hb => (h β hb).global⟩⟩

/-- Theorems 18 and 21 at ordinal time. One stage works simultaneously
for the whole model and all its generated submodels and observations.
The model at this stage witnesses both (8) and (9) of Theorem 18. -/
theorem ordinal_model_stabilization [Nonempty World] (M : Model World Atom Agent)
    (φ : Formula Atom Agent) :
    ∃ α : Ordinal.{0}, Mutual (ordinalUpdate M φ α) φ ∧
      (∀ x, Common (ordinalUpdate M φ α) x φ) ∧
      UniformLimit (ordinalUpdate M φ) (ordinalUpdate M φ α) ∧
      StatewiseLimit (ordinalUpdate M φ) (ordinalUpdate M φ α) ∧
      ∀ β ≥ α, ordinalUpdate M φ β = ordinalUpdate M φ α ∧
        Isomorphic (ordinalUpdate M φ β) (ordinalUpdate M φ α) ∧
        TotallyBisimilar (ordinalUpdate M φ β) (ordinalUpdate M φ α) ∧
        GloballyEquivalent (ordinalUpdate M φ β) (ordinalUpdate M φ α) ∧
        ∀ x, SameGenerated (ordinalUpdate M φ α) (ordinalUpdate M φ β) x ∧
          EquivalentAt (ordinalUpdate M φ β) x (ordinalUpdate M φ α) x := by
  obtain ⟨α, hs, hc⟩ := ordinal_stabilization M φ
  have ht := fun β (hβ : α ≤ β) => ordinalUpdate_eq_of_ge_of_step M φ hs hβ
  refine ⟨α, (stable_iff_mutual α).mp hs, hc,
    fun ψ => ⟨α, fun β hβ x => Model.satisfies_congr (ht β hβ) x ψ⟩,
    fun x ψ => ⟨α, fun β hβ => Model.satisfies_congr (ht β hβ) x ψ⟩, ?_⟩
  intro β hb
  rw [ht β hb]
  exact ⟨rfl, iso_refl _, (iso_refl _).total, fun _ => Iff.rfl,
    fun _ => ⟨⟨rfl, Model.locallyAgrees_refl _ _⟩, fun _ => Iff.rfl⟩⟩

end StabilizationAndConvergence
