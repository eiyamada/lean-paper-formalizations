# Paper-to-Lean correspondence

**Stabilization and Convergence of Models, Truth, and Knowledge under Iterated
Public Announcements**, by Eiji Yamada. The manuscript at revision
`5941adaede0ddfd56af5f8e23a192f6173e7ed61` uses a single counter for its
29 numbered items. The SHA-256 of `stabilization_convergence_models_truth_knowledge.tex`
with LF line endings is
`4b7fa6ed17abaa6137b781e4f4f726e0afcde91f94a0429a2629a2a8e05cbfb1`.

[StabilizationAndConvergence.lean](../StabilizationAndConvergence.lean) imports
the complete development. Names below are in `StabilizationAndConvergence`
unless a reused library is identified. The Lean statements give the precise
quantifier order and hypotheses.

## Conventions

- Each update keeps all worlds and valuations and removes arrows whose targets
  falsify the announcement. Common belief uses positive reachability. The
  generated submodel also contains the starting world.
- The main results are over arbitrary K models. The K45 parts of Theorem 28
  assume transitivity and Euclideanness only in the initial model. The S5
  example in Remark 29 adds reflexivity in that model.
- The main compactness and comparison statements use `World Atom Agent : Type`
  (universe zero), which allows arbitrary infinite carriers. The global
  stabilization results are universe polymorphic, with ordinals in
  `Ordinal.{max u w}` for world universe `u` and agent universe `w`.
- The manuscript uses countably many atoms and finitely many agents, with at
  least one agent. Take `Atom := Nat` and any finite nonempty `Agent`. Where
  possible, the proofs drop cardinality hypotheses. The strictness statements
  give concrete witnesses. A chosen point supplies nonemptiness of its carrier.
  Total bisimilarity additionally requires a related pair.
- A successor equality may be written with the later stage on the left.
  `SameGenerated` compares domains and the restricted valuations and relations
  on the common ambient carrier. This expresses literal equality of generated
  submodels while avoiding casts between dependent types.

## Syntax, semantics and observations

| Paper | Lean declarations |
| --- | --- |
| Definitions 1–3 | `ClassificationSigmaValidity.Formula`, `BPALFormula` and `Formula.modalDepth` in [Syntax.lean](../ClassificationSigmaValidity/Syntax.lean). The same library's `Expressivity` module eliminates dynamic announcements. |
| Definitions 4–7 | `Model`, `Model.Satisfies`, `Model.truthSet` and `Model.update` in [Semantics.lean](../ClassificationSigmaValidity/Semantics.lean). `Model.restrict`, `IsSubmodel`, `generatedSet` and `generatedSubmodel` are in [Locality.lean](../ClassificationSigmaValidity/Locality.lean). Dynamic semantics uses `BPAL.Satisfies`. Mutual belief at a point is satisfaction of all the individual boxes. `Mutual` quantifies over the whole model. `Common` comes from the eventual-notions library. |
| Definition 8 | `Model.iterateUpdate` and [ordinalUpdate](../EventualAndStrongEventualNotionsInPublicAnnouncements/OrdinalDynamics.lean), including the natural-stage, successor and limit-intersection equations. |
| Definition 9 | `bit`, `sigma`, `bit_eq_iff` and `sigma_nat` in [Sequences.lean](Sequences.lean). Equality of bits translates to an equivalence of satisfaction propositions. |
| Definitions 10–11 | `Isomorphic` and `StableModulo` in [Basic.lean](Basic.lean). `TotallyBisimilar`, `GloballyEquivalent` in [Models.lean](Models.lean) use the operator library's `Bisimulates`. [Comparisons.lean](Comparisons.lean) supplies `Bisimilar`, the example `bisimilar_not_transitive` and `stable_below_iff` for an ordinal initial segment. |
| Definitions 12–13 | `StatewiseLimit`, `UniformLimit`, `PointedIsomorphic`, `PointedBisimilar`, `PointedTotallyBisimilar`, `EquivalentAt` and `pointed_equality`. Model and point equality are Lean equality. |
| Definitions 14–15 | `PointedLimit` allows the carrier and point to vary. `pointedLimit_orbit` specializes it to `LogicalLimit`. `bit_convergence` proves equivalence with discrete convergence via `Filter.Tendsto`. `Pointwise` and `PointStable` distinguish a formula-dependent threshold from a common threshold. |
| Definitions 24–25 | `truth`, `belief`, `possible`, `knowledge`, `whether`, `ignorance` and `SetLimit` in [Basic.lean](Basic.lean). Knowledge is true belief. Knowing whether means believing either the formula or its negation. Finite stabilization is `StableModulo Eq` with a natural threshold including zero. `positive_threshold` proves the equivalent positive-bound formulation. |

## Model and truth stabilization

| Paper | Lean declarations and proof content |
| --- | --- |
| Remark 16 | [Examples.lean](Examples.lean) proves `marked_logical_limit`, `marker_bound` (exactly `k+1`), `marker_global_change` and `marked_not_stable`. [Separations.lean](Separations.lean) combines them in `marked_separation`. The marker model shares a carrier with the parity example and has one extra isolated point. |
| Lemma 17(1) | [Iteration.lean](Iteration.lean) proves `fixed_iff_mutual` and `stable_iff_mutual`. Reused `ordinalUpdate_eq_of_ge_of_step` and `exists_ordinalUpdate_stableStep` prove persistence and existence for arbitrary K frames. |
| Lemma 17(2) | `common_iff_generated_fixed`, `generated_step_iff_common`, `common_sameGenerated` and `ordinal_restrict`. The last holds for any initially forward-closed set, in particular the initial generated domain. |
| Lemma 17(3–4) | `EquivalentAt.update` and `LogicalLimit.fixed` use `Model.satisfies_announcementReduce`. `imageFinite_omega` combines the operator library's [image-finite convergence proof](../PropertiesOfPublicAnnouncementsAsOperators/ImageFinite.lean) with fixedness at omega. |
| Theorem 18, finite stages | `model_stabilization` in [Models.lean](Models.lean) proves (3)–(7) and (9) equivalent through `FiniteFixed`, together with (4) → (2) → (1) and (9) → (8) → (1). Both `HasStatewiseLimit` (8) and `HasUniformLimit` (9) quantify over one limit model on the original carrier. In (8) the threshold may depend on the state and formula. In (9) it may depend only on the formula. |
| Theorem 18, convergence | `uniformLimit_of_stable` uses the stable stage as the witness for (9). `HasUniformLimit.acrossStates` proves (9) → (3). `UniformLimit.statewise` keeps the same witness in (9) → (8), and `HasStatewiseLimit.pointwise` proves (8) → (1). |
| Theorem 18, strictness | In [Separations.lean](Separations.lean), `path_strictness` proves (2) and (8) while refuting (4) and (9) on the image-finite paths of Remark 19. The limit is the stage at ω. `marked_strictness` proves (1) while refuting (2) and (8) on the model of Remark 16. In `marked_no_statewise_limit` each state eventually falsifies χ = ◇ᵢ⊤ ∧ ¬◇ᵢ◇ᵢ⊤, yet the centre always satisfies ◇ᵢχ. |
| Theorem 18, ordinal stages | `ordinal_model_stabilization` supplies one threshold for all nine conditions, using the fixed model at that threshold for (8) and (9). It also proves stabilization modulo isomorphism, total bisimilarity and global logical equivalence. |
| Remarks 19–20 | [Paths.lean](Paths.lean) uses coordinates `(d,m,j)` for height `j` on copy `m` of the path of length `d+j`. `path_orbit`, `path_isomorphic`, `path_unequal` and `path_omega_empty` prove the change at the limit. `path_separation` gives all three comparison failures. `stable_iff_global_tail` and `stable_iff_structural_tail` prove the specified-stage equivalences. |
| Theorem 21 | [Compactness.lean](Compactness.lean) proves `realize_eventual_theory` and `hasLimit_iff_pointwise` by first-order compactness, using only the modal translations at the distinguished point. [Pointed.lean](Pointed.lean) proves `pointed_stabilization`, `generated_imageFinite` and `pointStable_iff_of_imageFinite`. `EquivalentAt.common` transfers nested boxes along a given positive path. `marked_separation` and `Examples.stable_without_common` witness strictness. `ordinal_model_stabilization` supplies all five ordinal conclusions. |
| Theorem 22 | [SingleFormula.lean](SingleFormula.lean) proves `SingleFormula.finite` by a dependent disjoint union and `SingleFormula.transfinite` by ordinal persistence. `finite_strict` and `transfinite_strict` use the same announcement and test ◇ᵢ⊤. `Examples.live_ordinal_unbounded` witnesses a change immediately after any candidate ordinal. |
| Theorem 23 | [Global.lean](Global.lean) proves the eight finite conditions in `Global.truth_stabilization`, with (7) as their common equivalent. `Global.ordinal_truth_uniform` and `Global.ordinal_truth_individual` cover the ordinal cases. The operator library's `bpal_finite_uniform` yields one model losing an arrow at every finite stage. A new root sees the targets first lost at even stages. `Global.root_box_odd` and `Global.root_not_box_even` prove oscillation. |

## Epistemic sets and their dynamics

| Paper | Lean declarations and proof content |
| --- | --- |
| Theorem 26 | [LogicalConvergence.lean](LogicalConvergence.lean) proves `logical_convergence`, `imageFinite_limits` and `ordinal_limits`. `box_iff_knowledge` reconstructs belief using two knowledge tests. `whether_not_knowledge` in [Separations.lean](Separations.lean) uses the explicit oscillation in `Examples.knowledge_alternates`. |
| Theorem 27(1–12) | `Global.epistemic_stabilization` in [GlobalSets.lean](GlobalSets.lean) relates all twelve conditions to the uniform model bound. `Global.OmegaConsistent` and `Global.LimitConsistent` use actual ordinal intersections. `Global.uniform_of_knowledge` uses two choices of valuation at the new root to avoid requiring a fresh atom. |
| Theorem 27(13) and remaining assertions | `Global.Uniform.knowledge_test` and `Global.DeadEnd.strict` prove the implication and its strictness using ◇ᵢ□ᵢ⊥. `Global.possible_test` proves unconditional stabilization of possibility of the announcement. `Global.ordinal_observations` covers all the transfinite observations at once. |
| Theorem 28(1–3) | [BeliefDynamics.lean](BeliefDynamics.lean) proves `BeliefDynamics.belief_subset_iff_possible_subset`, `belief_monotonicity`, `possible_monotonicity`, `belief_possible_stable_k45`, `knowledge_monotonicity` and `knowledge_stable_k45`. The two knowledge directions use the distinct starting indices of the theorem. Only the initial successor set at the chosen point and agent needs to be finite for the K45 knowledge result. |
| Theorem 28(4–5) | [Prescribed.lean](Prescribed.lean) proves `Prescribed.prescribed_sequence` and `Prescribed.prescribed_announcement` for every `Nat → Bool`. The same formulas work for all sequences. In (5) the unused extra root is isolated outside the generated component. |
| Remark 29 | [KnowledgeExample.lean](KnowledgeExample.lean) proves `KnowledgeExample.initial_s5`, `iterate`, `constant_belief`, `failure` and `infinite_successors`. The first two knowledge sets agree, the third is a proper subset, and the third and fourth are incomparable. `BeliefDynamics.impossible_tail` proves the permanent loss of possibilities and vacuity of belief after the announcement becomes impossible. |
| Concluding remarks | `marked_knowledge_gain` in [Separations.lean](Separations.lean) proves that each truthful announcement in Remark 16 adds knowledge of ¬pₙ. In [Anticipation.lean](Anticipation.lean), `Prescribed.forecast` reduces χₙ = [↑φ]ⁿψ to a static formula. `Prescribed.anticipation_iff` and `Prescribed.anticipation` show that at stage zero the agent knows the correct sign of every future observation in Theorem 28(4). |

## Verification

From the repository root after obtaining the mathlib cache, run

```text
lake build StabilizationAndConvergence
lake env lean scripts/StabilizationAndConvergenceAxiomAudit.lean
```

The audit traverses dependencies of every declaration in the paper namespace
and permits only `propext`, `Classical.choice` and `Quot.sound`.
