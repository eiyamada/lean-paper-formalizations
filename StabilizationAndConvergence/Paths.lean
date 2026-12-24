import StabilizationAndConvergence.Examples
import Mathlib.Logic.Denumerable

/-!
# Finite paths with unbounded stabilization times

The triple `(d,m,j)` denotes height `j` on copy `m` of the path of length
`d+j`. Every arrow preserves the sum of the first and last coordinates.
At stage `n` the nontrivial paths translate down by `n` levels. The isolated
points at each stage form a countably infinite set.
-/

namespace StabilizationAndConvergence.Paths

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements
open StabilizationAndConvergence.Examples (live)

abbrev Vertex := Nat × Nat × Nat

def path (n : Nat) : Model Vertex Nat Unit where
  rel _ x y := y.1 = x.1 + 1 ∧ y.2.1 = x.2.1 ∧ x.2.2 = y.2.2 + 1 ∧ n ≤ y.2.2
  val _ _ := False

theorem path_live (n : Nat) (x : Vertex) :
    (path n).Satisfies x (live ()) ↔ n < x.2.2 := by
  rw [live, Model.satisfies_dia]
  constructor
  · rintro ⟨y, ⟨_, _, h, h'⟩, _⟩
    omega
  · intro h
    refine ⟨(x.1 + 1, x.2.1, x.2.2 - 1), ⟨rfl, rfl, ?_⟩, Model.satisfies_verum _ _⟩
    change x.2.2 = x.2.2 - 1 + 1 ∧ n ≤ x.2.2 - 1
    omega

theorem path_orbit (n : Nat) : (path 0).iterateUpdate (live ()) n = path n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Model.iterateUpdate_succ, ih]
    apply Model.ext'
    · intro j x y
      rw [Model.update_rel, path_live]
      simp only [path]
      omega
    · intro p x
      rfl

def Isolated (n : Nat) (x : Vertex) : Prop :=
  x.2.2 < n ∨ (x.2.2 = n ∧ x.1 = 0)

theorem endpoints {x y : Vertex} {n : Nat} {j : Unit} (h : (path n).rel j x y) :
    ¬ Isolated n x ∧ ¬ Isolated n y := by
  simp only [path, Isolated] at *
  omega

theorem isolated_infinite (n : Nat) : Infinite {x // Isolated n x} := by
  let f : Nat → {x // Isolated n x} := fun m => ⟨(0, m, n), Or.inr ⟨rfl, rfl⟩⟩
  exact Infinite.of_injective f (fun _ _ h => congrArg (fun x => x.val.2.1) h)

noncomputable def isolatedEquiv (n : Nat) :
    {x // Isolated n x} ≃ {x // Isolated 0 x} := by
  letI := isolated_infinite n
  letI := isolated_infinite 0
  exact Classical.choice inferInstance

open scoped Classical in
noncomputable def lower (n : Nat) (x : Vertex) : Vertex :=
  if h : Isolated n x then (isolatedEquiv n ⟨x, h⟩).val else (x.1, x.2.1, x.2.2 - n)

theorem lower_isolated (n : Nat) (x : Vertex) :
    Isolated 0 (lower n x) ↔ Isolated n x := by
  by_cases h : Isolated n x
  · rw [lower, dif_pos h]
    exact iff_of_true (isolatedEquiv n ⟨x,h⟩).property h
  · rw [lower, dif_neg h]
    simp only [Isolated] at *
    omega

theorem lower_bijective (n : Nat) : Function.Bijective (lower n) := by
  constructor
  · intro x y h
    have hxy : Isolated n x ↔ Isolated n y := by
      rw [← lower_isolated, ← lower_isolated n y, h]
    by_cases hx : Isolated n x
    · have hy := hxy.mp hx
      rw [lower, lower, dif_pos hx, dif_pos hy] at h
      exact congrArg Subtype.val ((isolatedEquiv n).injective (Subtype.ext h))
    · have hy := mt hxy.mpr hx
      rw [lower, lower, dif_neg hx, dif_neg hy] at h
      simp only [Prod.mk.injEq, Isolated] at h hx hy
      exact Prod.ext h.1 (Prod.ext h.2.1 (by omega))
  · intro y
    by_cases h : Isolated 0 y
    · obtain ⟨x, hx⟩ := (isolatedEquiv n).surjective ⟨y,h⟩
      refine ⟨x.val, ?_⟩
      rw [lower, dif_pos x.property]
      exact congrArg Subtype.val hx
    · have hn : ¬ Isolated n (y.1, y.2.1, y.2.2+n) := by
        simp only [Isolated] at *
        omega
      refine ⟨(y.1, y.2.1, y.2.2+n), ?_⟩
      rw [lower, dif_neg hn]
      simp

theorem path_isomorphic (n : Nat) :
    Isomorphic ((path 0).iterateUpdate (live ()) n) (path 0) := by
  rw [path_orbit]
  refine ⟨Equiv.ofBijective (lower n) (lower_bijective n), fun _ _ => Iff.rfl, ?_⟩
  intro j x y
  change (path n).rel j x y ↔ (path 0).rel j (lower n x) (lower n y)
  by_cases hx : Isolated n x
  · exact iff_of_false (fun h => (endpoints h).1 hx)
      (fun h => (endpoints h).1 ((lower_isolated n x).mpr hx))
  by_cases hy : Isolated n y
  · exact iff_of_false (fun h => (endpoints h).2 hy)
      (fun h => (endpoints h).2 ((lower_isolated n y).mpr hy))
  rw [lower, lower, dif_neg hx, dif_neg hy]
  simp only [Isolated, path] at *
  omega

theorem path_stable_modulo :
    StableModulo Isomorphic ((path 0).iterateUpdate (live ())) :=
  ⟨0, fun n _ => path_isomorphic n⟩

theorem path_unequal (n : Nat) :
    (path 0).iterateUpdate (live ()) n ≠ (path 0).iterateUpdate (live ()) (n+1) := by
  rw [path_orbit, path_orbit]
  intro h
  have ha : (path n).rel () (0,0,n+1) (1,0,n) := ⟨rfl, rfl, rfl, le_rfl⟩
  rw [h] at ha
  exact Nat.not_succ_le_self n ha.2.2.2

theorem path_stable (x : Vertex) : PointStable (path 0) x (live ()) := by
  refine ⟨x.2.2, fun n hn χ => ?_⟩
  rw [path_orbit, path_orbit]
  induction χ with
  | atom _ => rfl
  | neg _ ih => exact not_congr ih
  | conj _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | box j _ =>
    simp only [Model.satisfies_box, path]
    constructor <;> intro _ y hy <;> omega

/-- Strict implication (7) ⇒ (2) in the theorem for a single model. -/
theorem point_stable_without_model_stability :
    (∀ x, PointStable (path 0) x (live ())) ∧
    ¬ ∃ N, ∀ n, N ≤ n →
      (path 0).iterateUpdate (live ()) n = (path 0).iterateUpdate (live ()) N := by
  refine ⟨path_stable, ?_⟩
  rintro ⟨N, h⟩
  exact path_unequal N (h (N+1) (by omega)).symm

theorem path_omega_empty (x y : Vertex) :
    ¬ (ordinalUpdate (path 0) (live ()) Ordinal.omega0).rel () x y := by
  intro h
  have hn := (PropertiesOfPublicAnnouncementsAsOperators.omega_rel_iff _ _ _ _ _).mp h
    (y.2.2 + 1)
  rw [path_orbit] at hn
  exact Nat.not_succ_le_self y.2.2 hn.2.2.2

theorem path_limit_change :
    (∀ x, (ordinalUpdate (path 0) (live ()) Ordinal.omega0).Satisfies x
      (.box () .falsum)) ∧ ¬ ∀ x, (path 0).Satisfies x (.box () .falsum) := by
  refine ⟨fun x y hy => (path_omega_empty x y hy).elim, fun h => ?_⟩
  exact Model.satisfies_falsum (path 0) (1,0,0)
    (h (0,0,1) (1,0,0) ⟨rfl, rfl, rfl, le_rfl⟩)

end StabilizationAndConvergence.Paths
