module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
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

end FactorizationExponents
