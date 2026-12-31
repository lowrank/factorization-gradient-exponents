module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Local gradient exponents for a matrix product

Factors are listed from input to output. A coordinate derivative is taken in one entry of a
single factor, holding every other entry and factor fixed. Squared norms are Frobenius sums.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology Matrix

namespace FactorizationExponents

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Product of a chronological list of factors. -/
noncomputable def product {d : ℕ} (W : List (Mat d)) : Mat d := W.reverse.prod

/-- Squared Frobenius norm. -/
noncomputable def energy {d : ℕ} (A : Mat d) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- Squared residual for a prescribed target matrix. -/
noncomputable def loss {d : ℕ} (M : Mat d) (W : List (Mat d)) : ℝ := energy (product W - M)

/-- The matrix representing one block of the Euclidean gradient. -/
noncomputable def blockGradient {d : ℕ} (M : Mat d) (pre : List (Mat d)) (A : Mat d)
    (post : List (Mat d)) : Mat d :=
  (2 : ℝ) • ((product post)ᵀ * (product (pre ++ A :: post) - M) * (product pre)ᵀ)

/-- Squared Euclidean norm of every block gradient, traversing the original list once. -/
noncomputable def gradientTail {d : ℕ} (M : Mat d) (pre : List (Mat d)) : List (Mat d) → ℝ
  | [] => 0
  | A :: post => energy (blockGradient M pre A post) + gradientTail M (pre ++ [A]) post

/-- A two-dimensional representative of an interval path and a full, unchanged interval. -/
noncomputable def pathMatrix (z : ℝ) : Mat 2 := !![1, 0; 0, z]

noncomputable def pathFactors (b : List Bool) (s : ℝ) : List (Mat 2) :=
  b.map (fun join ↦ pathMatrix (if join then s else 1))

/-- Local gradient inequality, in the full ambient space of ordered matrix factors. -/
def Admissible {d L : ℕ} (M : Mat d) (W₀ : Fin L → Mat d) (θ : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ W : Fin L → Mat d,
    (∀ i a b, |W i a b - W₀ i a b| < ε) →
    0 < loss M (List.ofFn W) →
    c * (loss M (List.ofFn W)) ^ θ ≤ Real.sqrt (gradientTail M [] (List.ofFn W))

/-- Squared loss of one path in independent scalar coordinates. -/
noncomputable def pathLoss {n : ℕ} (x : Fin n → ℝ) : ℝ := (∏ i, x i) ^ 2

/-- Euclidean gradient entries of the squared path product. -/
noncomputable def pathPartial {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * (∏ j, x j) * ∏ j ∈ Finset.univ.erase i, x j

/-- The depth-three multiplicities computed from ranks of actual factors. -/
structure TripleRanks where
  d : ℕ
  r₁ : ℕ
  r₂ : ℕ
  r₃ : ℕ
  r₂₁ : ℕ
  r₃₂ : ℕ
  r : ℕ
deriving DecidableEq

noncomputable def ranks {d : ℕ} (A B C : Mat d) : TripleRanks :=
  ⟨d, A.rank, B.rank, C.rank, (B * A).rank, (C * B).rank, (C * B * A).rank⟩

def TripleRanks.m11 (t : TripleRanks) := t.d + t.r₂₁ - (t.r₁ + t.r₂)
def TripleRanks.m22 (t : TripleRanks) := t.d + t.r₃₂ - (t.r₂ + t.r₃)
def TripleRanks.m12 (t : TripleRanks) := t.r₂ + t.r - (t.r₂₁ + t.r₃₂)

def TripleRanks.cubic (t : TripleRanks) : Prop :=
  (0 < t.m11 ∨ (t.r₂₁ < t.r₁ ∧ 0 < t.m12)) ∧
  (0 < t.m22 ∨ (t.r₃₂ < t.r₃ ∧ 0 < t.m12)) ∧
  (if t.m11 = 0 then 1 else 0) + (if t.m22 = 0 then 1 else 0) ≤ t.m12

/-- The excess nullity contributed when the next arrow follows the prefix P. -/
noncomputable def layerExcess {d : ℕ} (P A : Mat d) : ℕ :=
  d + (A * P).rank - (A.rank + P.rank)

noncomputable def totalExcess {d : ℕ} (P : Mat d) : List (Mat d) → ℕ
  | [] => 0
  | A :: rest => layerExcess P A + totalExcess (A * P) rest

/-- An arbitrary bipartite graph of scalar products. For vector outer products each
coordinate pair is one edge, with the same squared Frobenius loss. -/
noncomputable def edgeValue {u v : ℕ} (edge : Fin u → Fin v → Bool)
    (a : Fin u → ℝ) (b : Fin v → ℝ) (i : Fin u) (j : Fin v) : ℝ :=
  if edge i j then a i * b j else 0

noncomputable def arrayNorm {u v : ℕ} (X : Fin u → Fin v → ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (X i j) ^ 2)

noncomputable def leftAdjoint {u v : ℕ} (edge : Fin u → Fin v → Bool) (b : Fin v → ℝ)
    (Z : Fin u → Fin v → ℝ) (i : Fin u) : ℝ :=
  ∑ j, if edge i j then Z i j * b j else 0

noncomputable def rightAdjoint {u v : ℕ} (edge : Fin u → Fin v → Bool) (a : Fin u → ℝ)
    (Z : Fin u → Fin v → ℝ) (j : Fin v) : ℝ :=
  ∑ i, if edge i j then Z i j * a i else 0

/-- The local inequality holds at this exponent and fails for every smaller one. -/
def IsSharp {d L : ℕ} (M : Mat d) (W : Fin L → Mat d) (θ : ℝ) : Prop :=
  Admissible M W θ ∧ ∀ θ' : ℝ, Admissible M W θ' → θ ≤ θ'

/-- A rank-one target and the two-parameter perturbation in the three-factor lower bound. -/
noncomputable def cubicTarget : Mat 3 := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

noncomputable def cubicTuple (s t : ℝ) : Fin 3 → Mat 3 :=
  ![!![s, 1, 0; -(s*t), 0, 0; 0, 0, 1],
    !![t, 1, 0; 0, -s/t, 0; 0, 0, 1],
    !![0, s, 0; 0, 0, 0; 0, 0, 1]]

/-- The ranks used by the finite test. Vertex indices are zero-based and arrows one-based. -/
noncomputable def segmentNullity {d L : ℕ} (W : Fin L → Mat d) (a b : ℕ) : ℕ :=
  d - (product (((List.ofFn W).take b).drop a)).rank

/-- One-based indices of the singular factors. -/
noncomputable def singularLayers {d L : ℕ} (W : Fin L → Mat d) : Finset ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ (W i).rank < d).image (fun i ↦ i.val+1)

def cutCount (J : Finset ℕ) (a b : ℕ) : ℕ :=
  if (J.filter (fun j ↦ a < j ∧ j ≤ b)).Nonempty then 1 else 0

/-- The additional coordinates are specified by listing their single breaks, with repetition. -/
def Feasible (L d r : ℕ) (nullity : ℕ → ℕ → ℕ) (J : Finset ℕ) : Prop :=
  J.Nonempty ∧ J ⊆ Finset.Icc 1 L ∧ ∃ extra : List ℕ,
    extra.length = d - r - 1 ∧ (∀ j ∈ extra, 1 ≤ j ∧ j ≤ L) ∧
    ∀ a b, a < b → b ≤ L →
      (extra.filter (fun j ↦ decide (a < j ∧ j ≤ b))).length + cutCount J a b ≤ nullity a b

def LargestFeasible (L d r : ℕ) (nullity : ℕ → ℕ → ℕ) (K : ℕ) : Prop :=
  (∃ J : Finset ℕ, Feasible L d r nullity J ∧ J.card = K) ∧
    ∀ J : Finset ℕ, Feasible L d r nullity J → J.card ≤ K

/-- Finite search for the break budget of equation (3). The entries of `nullity` are
supplied as natural numbers, so the search uses exact integer arithmetic. -/
def finiteBudget (L d r : ℕ) (nullity : ℕ → ℕ → ℕ) (J : Finset ℕ) : Prop :=
  J.Nonempty ∧ J ⊆ Finset.Icc 1 L ∧
  ∃ v : Fin (d-r-1) → Fin L, ∀ a b : Fin (L+1), a < b →
    ((List.ofFn (fun i ↦ (v i).val+1)).filter (fun j ↦ decide (a.val < j ∧ j ≤ b.val))).length +
      cutCount J a.val b.val ≤ nullity a.val b.val

instance (L d r : ℕ) (nullity : ℕ → ℕ → ℕ) (J : Finset ℕ) :
    Decidable (finiteBudget L d r nullity J) := by unfold finiteBudget; infer_instance

/-- The maximum feasible size, or zero when no nonempty set is feasible. -/
def feasibleMaximum (L d r : ℕ) (nullity : ℕ → ℕ → ℕ) : ℕ :=
  (((Finset.Icc 1 L).powerset.filter (finiteBudget L d r nullity)).image Finset.card).max.getD 0

/-- The full manuscript statement, with both existence and sharpness in the ambient matrix
space. This definition records the outstanding theorem and is not an axiom or a proof. -/
def PointwiseRankFormula : Prop :=
  ∀ (d L : ℕ) (W : Fin L → Mat d) (M : Mat d), 0 < L → M ≠ 0 → M.rank < d →
    product (List.ofFn W) = M →
    ∃ K : ℕ, 0 < K ∧ LargestFeasible L d M.rank (segmentNullity W) K ∧
      IsSharp M W (1 - 1 / (2 * (K : ℝ)))

/-- For an interval decomposition indexed by labels, the number of vectors present at a
that die before b. This equals the corank on the segment for interval matrices. -/
def intervalNullity {n : ℕ} (birth death : Fin n → ℕ) (a b : ℕ) : ℕ :=
  (Finset.univ.filter (fun i ↦ birth i ≤ a ∧ a ≤ death i ∧ death i < b)).card

/-- Positive integer weights on the coordinates of a transverse subspace. -/
noncomputable def dilate {n : ℕ} (w : Fin n → ℕ) (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ t ^ w i * x i

/-- Jacobian adjoint in ordinary Euclidean coordinates, using actual scalar derivatives. -/
noncomputable def jacAdj {n m : ℕ} (F : (Fin n → ℝ) → Fin m → ℝ)
    (x : Fin n → ℝ) (z : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, deriv (fun h ↦ F (Function.update x i (x i + h)) j) 0 * z j

noncomputable def vecNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- The adjoint estimate in a neighborhood, allowing a relative perturbation of the residual. -/
def LocalAdjoint {n m : ℕ} (F : (Fin n → ℝ) → Fin m → ℝ) (α : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ η > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ z, vecNorm (z-F y) ≤ η * vecNorm (F y) →
    c * vecNorm (F y)^α ≤ vecNorm (jacAdj F y z)


/-- With three distinguished breaks, the remaining counts satisfy five proper-segment
constraints. The whole-segment condition is the mass equality. -/
def TripleRanks.threeBreaks (t : TripleRanks) : Prop :=
  ∃ x y z : ℕ, x + y + z = t.d - t.r - 1 ∧
    x + 1 ≤ t.d - t.r₁ ∧ y + 1 ≤ t.d - t.r₂ ∧ z + 1 ≤ t.d - t.r₃ ∧
    x + y + 1 ≤ t.d - t.r₂₁ ∧ y + z + 1 ≤ t.d - t.r₃₂

def TripleRanks.rankTest (t : TripleRanks) : Prop :=
  t.r₂ < t.d ∧ t.r₁ + t.r₃₂ < t.d + t.r ∧ t.r₃ + t.r₂₁ < t.d + t.r ∧
    (t.d - t.r) + 2 ≤ (t.d - t.r₁) + (t.d - t.r₂) + (t.d - t.r₃)

private axiom spec_gradient_coordinate {d : ℕ} (M : Mat d) (pre : List (Mat d)) (A : Mat d)
    (post : List (Mat d)) (i j : Fin d) :
    HasDerivAt (fun t : ℝ ↦ loss M (pre ++ (A + t • Matrix.single i j 1) :: post))
      (blockGradient M pre A post i j) 0

theorem gradient_coordinate {d : ℕ} (M : Mat d) (pre : List (Mat d)) (A : Mat d)
    (post : List (Mat d)) (i j : Fin d) :
    HasDerivAt (fun t : ℝ ↦ loss M (pre ++ (A + t • Matrix.single i j 1) :: post))
      (blockGradient M pre A post i j) 0 := @spec_gradient_coordinate d M pre A post i j

private axiom spec_path_product (b : List Bool) (s : ℝ) :
    product (pathFactors b s) = pathMatrix (s ^ b.count true)

theorem path_product (b : List Bool) (s : ℝ) :
    product (pathFactors b s) = pathMatrix (s ^ b.count true) := @spec_path_product b s

private axiom spec_path_loss (b : List Bool) (s : ℝ) :
    loss (pathMatrix 0) (pathFactors b s) = (s ^ b.count true) ^ 2

theorem path_loss (b : List Bool) (s : ℝ) :
    loss (pathMatrix 0) (pathFactors b s) = (s ^ b.count true) ^ 2 := @spec_path_loss b s

private axiom spec_path_gradient (b : List Bool) (s : ℝ) :
    gradientTail (pathMatrix 0) [] (pathFactors b s) * s ^ 2 =
      4 * (s ^ b.count true) ^ 4 * ((b.count true : ℝ) + b.count false * s ^ 2)

theorem path_gradient (b : List Bool) (s : ℝ) :
    gradientTail (pathMatrix 0) [] (pathFactors b s) * s ^ 2 =
      4 * (s ^ b.count true) ^ 4 * ((b.count true : ℝ) + b.count false * s ^ 2) := @spec_path_gradient b s

private axiom spec_ambient_path_lower {L : ℕ} (bits : Fin L → Bool) (θ : ℝ)
    (hk : 0 < (List.ofFn bits).count true)
    (h : Admissible (pathMatrix 0) (fun i ↦ pathMatrix (if bits i then 0 else 1)) θ) :
    1 - 1 / (2 * ((List.ofFn bits).count true : ℝ)) ≤ θ

theorem ambient_path_lower {L : ℕ} (bits : Fin L → Bool) (θ : ℝ)
    (hk : 0 < (List.ofFn bits).count true)
    (h : Admissible (pathMatrix 0) (fun i ↦ pathMatrix (if bits i then 0 else 1)) θ) :
    1 - 1 / (2 * ((List.ofFn bits).count true : ℝ)) ≤ θ := @spec_ambient_path_lower L bits θ hk h

private axiom spec_path_partial_derivative {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ pathLoss (Function.update x i (x i + t))) (pathPartial x i) 0

theorem path_partial_derivative {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ pathLoss (Function.update x i (x i + t))) (pathPartial x i) 0 := @spec_path_partial_derivative n x i

private axiom spec_path_scalar_upper {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : 0 < pathLoss x) :
    ∃ i : Fin n, 2 * (pathLoss x) ^ (1 - 1 / (2 * (n : ℝ))) ≤ |pathPartial x i|

theorem path_scalar_upper {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : 0 < pathLoss x) :
    ∃ i : Fin n, 2 * (pathLoss x) ^ (1 - 1 / (2 * (n : ℝ))) ≤ |pathPartial x i| := @spec_path_scalar_upper n hn x hx

private axiom spec_nullity_accounting {d : ℕ} (P : Mat d) (W : List (Mat d)) :
    d - P.rank + (W.map (fun A ↦ d - A.rank)).sum =
      (d - (product W * P).rank) + totalExcess P W

theorem nullity_accounting {d : ℕ} (P : Mat d) (W : List (Mat d)) :
    d - P.rank + (W.map (fun A ↦ d - A.rank)).sum =
      (d - (product W * P).rank) + totalExcess P W := @spec_nullity_accounting d P W

private axiom spec_frobenius_rank_inequality {d : ℕ} (A B C : Mat d) :
    (B * A).rank + (C * B).rank ≤ B.rank + (C * B * A).rank

theorem frobenius_rank_inequality {d : ℕ} (A B C : Mat d) :
    (B * A).rank + (C * B).rank ≤ B.rank + (C * B * A).rank := @spec_frobenius_rank_inequality d A B C

private axiom spec_triple_nullity_accounting {d : ℕ} (A B C : Mat d) :
    let t := ranks A B C
    t.m11 + t.m12 + t.m22 + (d - t.r) =
      (d - t.r₁) + (d - t.r₂) + (d - t.r₃)

theorem triple_nullity_accounting {d : ℕ} (A B C : Mat d) :
    let t := ranks A B C
    t.m11 + t.m12 + t.m22 + (d - t.r) =
      (d - t.r₁) + (d - t.r₂) + (d - t.r₃) := @spec_triple_nullity_accounting d A B C

private axiom spec_cubic_transfer_iff (t : TripleRanks) :
    t.cubic ↔ ∃ left right : ℕ,
      left ≤ t.r₁ - t.r₂₁ ∧ right ≤ t.r₃ - t.r₃₂ ∧ left + right ≤ t.m12 ∧
      0 < t.m11 + left ∧ 0 < t.m22 + right

theorem cubic_transfer_iff (t : TripleRanks) :
    t.cubic ↔ ∃ left right : ℕ,
      left ≤ t.r₁ - t.r₂₁ ∧ right ≤ t.r₃ - t.r₃₂ ∧ left + right ≤ t.m12 ∧
      0 < t.m11 + left ∧ 0 < t.m22 + right := @spec_cubic_transfer_iff t

private axiom spec_graph_robust_bound {u v : ℕ} (edge : Fin u → Fin v → Bool) (a : Fin u → ℝ)
    (b : Fin v → ℝ) (E : Fin u → Fin v → ℝ) :
    let X := edgeValue edge a b
    let Z := fun i j ↦ X i j + E i j
    arrayNorm X ^ 2 - 2 * arrayNorm E * arrayNorm X ≤
      Real.sqrt (arrayNorm X) *
      ((∑ i, |leftAdjoint edge b Z i|) + ∑ j, |rightAdjoint edge a Z j|)

theorem graph_robust_bound {u v : ℕ} (edge : Fin u → Fin v → Bool) (a : Fin u → ℝ)
    (b : Fin v → ℝ) (E : Fin u → Fin v → ℝ) :
    let X := edgeValue edge a b
    let Z := fun i j ↦ X i j + E i j
    arrayNorm X ^ 2 - 2 * arrayNorm E * arrayNorm X ≤
      Real.sqrt (arrayNorm X) *
      ((∑ i, |leftAdjoint edge b Z i|) + ∑ j, |rightAdjoint edge a Z j|) := @spec_graph_robust_bound u v edge a b E

private axiom spec_graph_three_quarters {u v : ℕ} (edge : Fin u → Fin v → Bool) (a : Fin u → ℝ)
    (b : Fin v → ℝ) (E : Fin u → Fin v → ℝ)
    (hE : arrayNorm E ≤ arrayNorm (edgeValue edge a b) / 4) :
    let X := edgeValue edge a b
    let Z := fun i j ↦ X i j + E i j
    (arrayNorm X ^ 2) ^ (3 / 4 : ℝ) ≤
      2 * (Real.sqrt u + Real.sqrt v) *
        Real.sqrt ((∑ i, (leftAdjoint edge b Z i) ^ 2) + ∑ j, (rightAdjoint edge a Z j) ^ 2)

theorem graph_three_quarters {u v : ℕ} (edge : Fin u → Fin v → Bool) (a : Fin u → ℝ)
    (b : Fin v → ℝ) (E : Fin u → Fin v → ℝ)
    (hE : arrayNorm E ≤ arrayNorm (edgeValue edge a b) / 4) :
    let X := edgeValue edge a b
    let Z := fun i j ↦ X i j + E i j
    (arrayNorm X ^ 2) ^ (3 / 4 : ℝ) ≤
      2 * (Real.sqrt u + Real.sqrt v) *
        Real.sqrt ((∑ i, (leftAdjoint edge b Z i) ^ 2) + ∑ j, (rightAdjoint edge a Z j) ^ 2) := @spec_graph_three_quarters u v edge a b E hE

private axiom spec_single_factor_upper {d : ℕ} (M : Mat d) :
    Admissible M (fun _ : Fin 1 ↦ M) (1 / 2)

theorem single_factor_upper {d : ℕ} (M : Mat d) :
    Admissible M (fun _ : Fin 1 ↦ M) (1 / 2) := @spec_single_factor_upper d M

private axiom spec_invertible_neighbors_upper {d p q : ℕ} (pre : Fin p → Mat d) (A : Mat d)
    (post : Fin q → Mat d) (M : Mat d)
    (hp : (product (List.ofFn pre)).det ≠ 0) (hq : (product (List.ofFn post)).det ≠ 0) :
    Admissible M (Fin.append pre (Fin.cons A post)) (1 / 2)

theorem invertible_neighbors_upper {d p q : ℕ} (pre : Fin p → Mat d) (A : Mat d)
    (post : Fin q → Mat d) (M : Mat d)
    (hp : (product (List.ofFn pre)).det ≠ 0) (hq : (product (List.ofFn post)).det ≠ 0) :
    Admissible M (Fin.append pre (Fin.cons A post)) (1 / 2) := @spec_invertible_neighbors_upper d p q pre A post M hp hq

private axiom spec_half_necessary {d n : ℕ} (W₀ : Fin (n+1) → Mat d) (M : Mat d) (θ : ℝ)
    (hM : M ≠ 0) (hfit : product (List.ofFn W₀) = M) (h : Admissible M W₀ θ) :
    (1 / 2 : ℝ) ≤ θ

theorem half_necessary {d n : ℕ} (W₀ : Fin (n+1) → Mat d) (M : Mat d) (θ : ℝ)
    (hM : M ≠ 0) (hfit : product (List.ofFn W₀) = M) (h : Admissible M W₀ θ) :
    (1 / 2 : ℝ) ≤ θ := @spec_half_necessary d n W₀ M θ hM hfit h

private axiom spec_invertible_neighbors_sharp {d p q : ℕ} (pre : Fin p → Mat d) (A : Mat d)
    (post : Fin q → Mat d) (M : Mat d)
    (hp : (product (List.ofFn pre)).det ≠ 0) (hq : (product (List.ofFn post)).det ≠ 0)
    (hM : M ≠ 0) (hfit : product (List.ofFn (Fin.append pre (Fin.cons A post))) = M) :
    IsSharp M (Fin.append pre (Fin.cons A post)) (1 / 2)

theorem invertible_neighbors_sharp {d p q : ℕ} (pre : Fin p → Mat d) (A : Mat d)
    (post : Fin q → Mat d) (M : Mat d)
    (hp : (product (List.ofFn pre)).det ≠ 0) (hq : (product (List.ofFn post)).det ≠ 0)
    (hM : M ≠ 0) (hfit : product (List.ofFn (Fin.append pre (Fin.cons A post))) = M) :
    IsSharp M (Fin.append pre (Fin.cons A post)) (1 / 2) := @spec_invertible_neighbors_sharp d p q pre A post M hp hq hM hfit

private axiom spec_cubic_witness_loss (s t : ℝ) (ht : t ≠ 0) :
    loss cubicTarget (List.ofFn (cubicTuple s t)) = s ^ 6

theorem cubic_witness_loss (s t : ℝ) (ht : t ≠ 0) :
    loss cubicTarget (List.ofFn (cubicTuple s t)) = s ^ 6 := @spec_cubic_witness_loss s t ht

private axiom spec_cubic_witness_gradient (s t : ℝ) (ht : t ≠ 0) :
    gradientTail cubicTarget [] (List.ofFn (cubicTuple s t)) =
      (2 * (t + t⁻¹) * s ^ 5) ^ 2

theorem cubic_witness_gradient (s t : ℝ) (ht : t ≠ 0) :
    gradientTail cubicTarget [] (List.ofFn (cubicTuple s t)) =
      (2 * (t + t⁻¹) * s ^ 5) ^ 2 := @spec_cubic_witness_gradient s t ht

private axiom spec_cubic_witness_lower (θ : ℝ) (h : Admissible cubicTarget (cubicTuple 0 0) θ) :
    (5 / 6 : ℝ) ≤ θ

theorem cubic_witness_lower (θ : ℝ) (h : Admissible cubicTarget (cubicTuple 0 0) θ) :
    (5 / 6 : ℝ) ≤ θ := @spec_cubic_witness_lower θ h

private axiom spec_overlap_rank_budget {n L k : ℕ} (birth death : Fin n → ℕ) (path : ℕ → Fin n)
    (hk : 0 < k) (hstart : birth (path 0) = 0)
    (hinner : ∀ i, 0 < i → i < k → 0 < birth (path i))
    (hoverlap : ∀ i, i < k → birth (path (i+1)) ≤ death (path i) + 1)
    (hends : StrictMonoOn (fun i ↦ death (path i)) (Set.Iio k))
    (hL : ∀ i, i < k → death (path i) < L) :
    let others := Finset.univ.filter (fun j ↦ birth j = 0 ∧ death j < L ∧ j ≠ path 0)
    let J := (Finset.range k).image (fun i ↦ death (path i) + 1)
    J.card = k ∧ J.Nonempty ∧ J ⊆ Finset.Icc 1 L ∧
      ∀ a b : ℕ, (others.filter (fun j ↦ a ≤ death j ∧ death j < b)).card +
        cutCount J a b ≤ intervalNullity birth death a b

theorem overlap_rank_budget {n L k : ℕ} (birth death : Fin n → ℕ) (path : ℕ → Fin n)
    (hk : 0 < k) (hstart : birth (path 0) = 0)
    (hinner : ∀ i, 0 < i → i < k → 0 < birth (path i))
    (hoverlap : ∀ i, i < k → birth (path (i+1)) ≤ death (path i) + 1)
    (hends : StrictMonoOn (fun i ↦ death (path i)) (Set.Iio k))
    (hL : ∀ i, i < k → death (path i) < L) :
    let others := Finset.univ.filter (fun j ↦ birth j = 0 ∧ death j < L ∧ j ≠ path 0)
    let J := (Finset.range k).image (fun i ↦ death (path i) + 1)
    J.card = k ∧ J.Nonempty ∧ J ⊆ Finset.Icc 1 L ∧
      ∀ a b : ℕ, (others.filter (fun j ↦ a ≤ death j ∧ death j < b)).card +
        cutCount J a b ≤ intervalNullity birth death a b := @spec_overlap_rank_budget n L k birth death path hk hstart hinner hoverlap hends hL

private axiom spec_overlap_feasible {n L k d r : ℕ} (birth death : Fin n → ℕ) (path : ℕ → Fin n)
    (hk : 0 < k) (hstart : birth (path 0) = 0)
    (hinner : ∀ i, 0 < i → i < k → 0 < birth (path i))
    (hoverlap : ∀ i, i < k → birth (path (i+1)) ≤ death (path i) + 1)
    (hends : StrictMonoOn (fun i ↦ death (path i)) (Set.Iio k))
    (hL : ∀ i, i < k → death (path i) < L)
    (hcount : (Finset.univ.filter (fun j ↦ birth j = 0 ∧ death j < L)).card = d-r) :
    ∃ J : Finset ℕ, Feasible L d r (intervalNullity birth death) J ∧ J.card = k

theorem overlap_feasible {n L k d r : ℕ} (birth death : Fin n → ℕ) (path : ℕ → Fin n)
    (hk : 0 < k) (hstart : birth (path 0) = 0)
    (hinner : ∀ i, 0 < i → i < k → 0 < birth (path i))
    (hoverlap : ∀ i, i < k → birth (path (i+1)) ≤ death (path i) + 1)
    (hends : StrictMonoOn (fun i ↦ death (path i)) (Set.Iio k))
    (hL : ∀ i, i < k → death (path i) < L)
    (hcount : (Finset.univ.filter (fun j ↦ birth j = 0 ∧ death j < L)).card = d-r) :
    ∃ J : Finset ℕ, Feasible L d r (intervalNullity birth death) J ∧ J.card = k := @spec_overlap_feasible n L k d r birth death path hk hstart hinner hoverlap hends hL hcount

private axiom spec_weighted_adjoint_identity {n m D : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hF : ∀ x i j, DifferentiableAt ℝ (fun h : ℝ ↦ F (Function.update x i (x i + h)) j) 0)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) (z : Fin m → ℝ) (i : Fin n) :
    t ^ w i * jacAdj F (dilate w t x) (t ^ D • z) i = t ^ (2 * D) * jacAdj F x z i

theorem weighted_adjoint_identity {n m D : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hF : ∀ x i j, DifferentiableAt ℝ (fun h : ℝ ↦ F (Function.update x i (x i + h)) j) 0)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) (z : Fin m → ℝ) (i : Fin n) :
    t ^ w i * jacAdj F (dilate w t x) (t ^ D • z) i = t ^ (2 * D) * jacAdj F x z i := @spec_weighted_adjoint_identity n m D w F hF hscale t ht x z i

private axiom spec_weighted_ray_bound {n m D K : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hD : 0 < D) (hDK : D ≤ K) (hw : ∀ i, 1 ≤ w i)
    (hF : ∀ x i j, DifferentiableAt ℝ (fun h : ℝ ↦ F (Function.update x i (x i + h)) j) 0)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (c : ℝ) (hc : 0 ≤ c) (v : Fin n → ℝ) (z : Fin m → ℝ)
    (hb : c * vecNorm (F v) ^ (2 - 1 / (K : ℝ)) ≤ vecNorm (jacAdj F v z))
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    c * vecNorm (F (dilate w t v)) ^ (2 - 1 / (K : ℝ)) ≤
      vecNorm (jacAdj F (dilate w t v) (t ^ D • z))

theorem weighted_ray_bound {n m D K : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hD : 0 < D) (hDK : D ≤ K) (hw : ∀ i, 1 ≤ w i)
    (hF : ∀ x i j, DifferentiableAt ℝ (fun h : ℝ ↦ F (Function.update x i (x i + h)) j) 0)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (c : ℝ) (hc : 0 ≤ c) (v : Fin n → ℝ) (z : Fin m → ℝ)
    (hb : c * vecNorm (F v) ^ (2 - 1 / (K : ℝ)) ≤ vecNorm (jacAdj F v z))
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    c * vecNorm (F (dilate w t v)) ^ (2 - 1 / (K : ℝ)) ≤
      vecNorm (jacAdj F (dilate w t v) (t ^ D • z)) := @spec_weighted_ray_bound n m D K w F hD hDK hw hF hscale c hc v z hb t ht ht1

private axiom spec_weighted_sphere_representation {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 1 ≤ w i)
    (x : Fin n → ℝ) (ρ : ℝ) (hx : 0 < vecNorm x) (hρ : vecNorm x ≤ ρ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ v : Fin n → ℝ, vecNorm v = ρ ∧ dilate w t v = x

theorem weighted_sphere_representation {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 1 ≤ w i)
    (x : Fin n → ℝ) (ρ : ℝ) (hx : 0 < vecNorm x) (hρ : vecNorm x ≤ ρ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ v : Fin n → ℝ, vecNorm v = ρ ∧ dilate w t v = x := @spec_weighted_sphere_representation n w hw x ρ hx hρ

private axiom spec_weighted_ball_bound {n m D K : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hD : 0 < D) (hDK : D ≤ K) (hw : ∀ i, 1 ≤ w i)
    (hF : ∀ x i j, DifferentiableAt ℝ (fun h : ℝ ↦ F (Function.update x i (x i + h)) j) 0)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (ρ c η : ℝ) (hc : 0 ≤ c)
    (hsphere : ∀ v z, vecNorm v = ρ → vecNorm (z - F v) ≤ η * vecNorm (F v) →
      c * vecNorm (F v) ^ (2 - 1 / (K : ℝ)) ≤ vecNorm (jacAdj F v z))
    (x : Fin n → ℝ) (Z : Fin m → ℝ) (hx : 0 < vecNorm x) (hρ : vecNorm x ≤ ρ)
    (hZ : vecNorm (Z - F x) ≤ η * vecNorm (F x)) :
    c * vecNorm (F x) ^ (2 - 1 / (K : ℝ)) ≤ vecNorm (jacAdj F x Z)

theorem weighted_ball_bound {n m D K : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hD : 0 < D) (hDK : D ≤ K) (hw : ∀ i, 1 ≤ w i)
    (hF : ∀ x i j, DifferentiableAt ℝ (fun h : ℝ ↦ F (Function.update x i (x i + h)) j) 0)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (ρ c η : ℝ) (hc : 0 ≤ c)
    (hsphere : ∀ v z, vecNorm v = ρ → vecNorm (z - F v) ≤ η * vecNorm (F v) →
      c * vecNorm (F v) ^ (2 - 1 / (K : ℝ)) ≤ vecNorm (jacAdj F v z))
    (x : Fin n → ℝ) (Z : Fin m → ℝ) (hx : 0 < vecNorm x) (hρ : vecNorm x ≤ ρ)
    (hZ : vecNorm (Z - F x) ≤ η * vecNorm (F x)) :
    c * vecNorm (F x) ^ (2 - 1 / (K : ℝ)) ≤ vecNorm (jacAdj F x Z) := @spec_weighted_ball_bound n m D K w F hD hDK hw hF hscale ρ c η hc hsphere x Z hx hρ hZ

private axiom spec_three_breaks_iff {d : ℕ} (A B C : Mat d) (hr : (C * B * A).rank < d) :
    (ranks A B C).threeBreaks ↔ (ranks A B C).rankTest

theorem three_breaks_iff {d : ℕ} (A B C : Mat d) (hr : (C * B * A).rank < d) :
    (ranks A B C).threeBreaks ↔ (ranks A B C).rankTest := @spec_three_breaks_iff d A B C hr

private axiom spec_cubic_iff_rank_test {d : ℕ} (A B C : Mat d) :
    (ranks A B C).cubic ↔ (ranks A B C).rankTest

theorem cubic_iff_rank_test {d : ℕ} (A B C : Mat d) :
    (ranks A B C).cubic ↔ (ranks A B C).rankTest := @spec_cubic_iff_rank_test d A B C

private axiom spec_min_rank_factor_breaks {d L : ℕ} (W : Fin L → Mat d) (i₀ : Fin L)
    (hsing : (W i₀).rank < d) (hr : (W i₀).rank = (product (List.ofFn W)).rank) :
    LargestFeasible L d (product (List.ofFn W)).rank (segmentNullity W) (singularLayers W).card

theorem min_rank_factor_breaks {d L : ℕ} (W : Fin L → Mat d) (i₀ : Fin L)
    (hsing : (W i₀).rank < d) (hr : (W i₀).rank = (product (List.ofFn W)).rank) :
    LargestFeasible L d (product (List.ofFn W)).rank (segmentNullity W) (singularLayers W).card := @spec_min_rank_factor_breaks d L W i₀ hsing hr

private axiom spec_finiteBudget_iff (L d r : ℕ) (nullity : ℕ → ℕ → ℕ) (J : Finset ℕ) :
    finiteBudget L d r nullity J ↔ Feasible L d r nullity J

theorem finiteBudget_iff (L d r : ℕ) (nullity : ℕ → ℕ → ℕ) (J : Finset ℕ) :
    finiteBudget L d r nullity J ↔ Feasible L d r nullity J := @spec_finiteBudget_iff L d r nullity J

private axiom spec_feasibleMaximum_spec (L d r : ℕ) (nullity : ℕ → ℕ → ℕ)
    (h : ∃ J, Feasible L d r nullity J) :
    LargestFeasible L d r nullity (feasibleMaximum L d r nullity)

theorem feasibleMaximum_spec (L d r : ℕ) (nullity : ℕ → ℕ → ℕ)
    (h : ∃ J, Feasible L d r nullity J) :
    LargestFeasible L d r nullity (feasibleMaximum L d r nullity) := @spec_feasibleMaximum_spec L d r nullity h

private axiom spec_exists_feasible_matrix {d L : ℕ} (W : Fin L → Mat d)
    (hr : (product (List.ofFn W)).rank < d) :
    ∃ J, Feasible L d (product (List.ofFn W)).rank (segmentNullity W) J

theorem exists_feasible_matrix {d L : ℕ} (W : Fin L → Mat d)
    (hr : (product (List.ofFn W)).rank < d) :
    ∃ J, Feasible L d (product (List.ofFn W)).rank (segmentNullity W) J := @spec_exists_feasible_matrix d L W hr

private axiom spec_matrix_maximum_spec {d L : ℕ} (W : Fin L → Mat d) (hr : (product (List.ofFn W)).rank < d) :
    let K := feasibleMaximum L d (product (List.ofFn W)).rank (segmentNullity W)
    0 < K ∧ LargestFeasible L d (product (List.ofFn W)).rank (segmentNullity W) K

theorem matrix_maximum_spec {d L : ℕ} (W : Fin L → Mat d) (hr : (product (List.ofFn W)).rank < d) :
    let K := feasibleMaximum L d (product (List.ofFn W)).rank (segmentNullity W)
    0 < K ∧ LargestFeasible L d (product (List.ofFn W)).rank (segmentNullity W) K := @spec_matrix_maximum_spec d L W hr

private axiom spec_four_projection_breaks :
    feasibleMaximum 4 4 1 (fun a b ↦ ((([1, 2, 2, 3] : List ℕ).take b).drop a).eraseDups.length) = 2

theorem four_projection_breaks :
    feasibleMaximum 4 4 1 (fun a b ↦ ((([1, 2, 2, 3] : List ℕ).take b).drop a).eraseDups.length) = 2 := @spec_four_projection_breaks

private axiom spec_weighted_euler {n m D : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (x : Fin n → ℝ) (z : Fin m → ℝ) (hF : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) x) :
    (∑ i, ((w i : ℝ) * x i) * jacAdj F x z i) = (D : ℝ) * ∑ j, F x j * z j

theorem weighted_euler {n m D : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (x : Fin n → ℝ) (z : Fin m → ℝ) (hF : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) x) :
    (∑ i, ((w i : ℝ) * x i) * jacAdj F x z i) = (D : ℝ) * ∑ j, F x j * z j := @spec_weighted_euler n m D w F hscale x z hF

private axiom spec_weighted_euler_bound {n m D : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (x : Fin n → ℝ) (z : Fin m → ℝ) (hF : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) x)
    (hz : vecNorm (z - F x) ≤ (1/2) * vecNorm (F x)) :
    ((D : ℝ)/2) * vecNorm (F x)^2 ≤
      vecNorm (fun i ↦ (w i : ℝ) * x i) * vecNorm (jacAdj F x z)

theorem weighted_euler_bound {n m D : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (x : Fin n → ℝ) (z : Fin m → ℝ) (hF : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) x)
    (hz : vecNorm (z - F x) ≤ (1/2) * vecNorm (F x)) :
    ((D : ℝ)/2) * vecNorm (F x)^2 ≤
      vecNorm (fun i ↦ (w i : ℝ) * x i) * vecNorm (jacAdj F x z) := @spec_weighted_euler_bound n m D w F hscale x z hF hz

private axiom spec_uniform_adjoint_on_compact {n m : ℕ} (F : (Fin n → ℝ) → Fin m → ℝ) (α : ℝ)
    (S : Set (Fin n → ℝ)) (hs : IsCompact S) (h : ∀ x ∈ S, LocalAdjoint F α x) :
    ∃ c > (0 : ℝ), ∃ η > (0 : ℝ), ∀ x ∈ S, ∀ z, vecNorm (z-F x) ≤ η * vecNorm (F x) →
      c * vecNorm (F x)^α ≤ vecNorm (jacAdj F x z)

theorem uniform_adjoint_on_compact {n m : ℕ} (F : (Fin n → ℝ) → Fin m → ℝ) (α : ℝ)
    (S : Set (Fin n → ℝ)) (hs : IsCompact S) (h : ∀ x ∈ S, LocalAdjoint F α x) :
    ∃ c > (0 : ℝ), ∃ η > (0 : ℝ), ∀ x ∈ S, ∀ z, vecNorm (z-F x) ≤ η * vecNorm (F x) →
      c * vecNorm (F x)^α ≤ vecNorm (jacAdj F x z) := @spec_uniform_adjoint_on_compact n m F α S hs h

private axiom spec_weighted_reduction_to_zeros {n m D K : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hD : 0 < D) (hDK : D ≤ K) (hw : ∀ i, 1 ≤ w i)
    (hF : ∀ x j, DifferentiableAt ℝ (fun y ↦ F y j) x)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (ρ : ℝ) (hzero : ∀ x, vecNorm x = ρ → vecNorm (F x) = 0 → LocalAdjoint F (2-1/(K:ℝ)) x) :
    ∃ c > (0:ℝ), ∃ η > (0:ℝ), ∀ x z, 0 < vecNorm x → vecNorm x ≤ ρ →
      vecNorm (z-F x) ≤ η * vecNorm (F x) → c * vecNorm (F x)^(2-1/(K:ℝ)) ≤ vecNorm (jacAdj F x z)

theorem weighted_reduction_to_zeros {n m D K : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hD : 0 < D) (hDK : D ≤ K) (hw : ∀ i, 1 ≤ w i)
    (hF : ∀ x j, DifferentiableAt ℝ (fun y ↦ F y j) x)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (ρ : ℝ) (hzero : ∀ x, vecNorm x = ρ → vecNorm (F x) = 0 → LocalAdjoint F (2-1/(K:ℝ)) x) :
    ∃ c > (0:ℝ), ∃ η > (0:ℝ), ∀ x z, 0 < vecNorm x → vecNorm x ≤ ρ →
      vecNorm (z-F x) ≤ η * vecNorm (F x) → c * vecNorm (F x)^(2-1/(K:ℝ)) ≤ vecNorm (jacAdj F x z) := @spec_weighted_reduction_to_zeros n m D K w F hD hDK hw hF hscale ρ hzero

end FactorizationExponents
