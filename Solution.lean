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

-- BEGIN PROOFS

theorem product_split {d : ℕ} (pre : List (Mat d)) (A : Mat d) (post : List (Mat d)) :
    product (pre ++ A :: post) = product post * A * product pre := by
  simp [product, Matrix.mul_assoc]

theorem gradient_coordinate {d : ℕ} (M : Mat d) (pre : List (Mat d)) (A : Mat d)
    (post : List (Mat d)) (i j : Fin d) :
    HasDerivAt (fun t : ℝ ↦ loss M (pre ++ (A + t • Matrix.single i j 1) :: post))
      (blockGradient M pre A post i j) 0 := by
  let U := product post
  let V := product pre
  let R := U * A * V - M
  have hentry (a b : Fin d) :
      HasDerivAt (fun t : ℝ ↦ R a b + t * (U a i * V j b)) (U a i * V j b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (U a i * V j b)).const_add (R a b)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ ↦ (hentry a b).pow 2))
  have hs (t : ℝ) : loss M (pre ++ (A + t • Matrix.single i j 1) :: post) =
      ∑ a, ∑ b, (R a b + t * (U a i * V j b)) ^ 2 := by
    unfold loss energy
    rw [product_split]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    simp [R, U, V, Matrix.mul_add, Matrix.add_mul, Matrix.single_apply, Matrix.mul_apply,
      Finset.sum_mul, ite_and]
    ring
  simp_rw [hs]
  convert hsum using 1
  simp [blockGradient, product_split, U, V, R, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem path_mul (x y : ℝ) : pathMatrix x * pathMatrix y = pathMatrix (x * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pathMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem path_one : pathMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pathMatrix, Matrix.one_apply]

theorem path_product (b : List Bool) (s : ℝ) :
    product (pathFactors b s) = pathMatrix (s ^ b.count true) := by
  induction b with
  | nil => simp [pathFactors, product, path_one]
  | cons a b ih =>
    have h : product (pathFactors (a :: b) s) =
        product (pathFactors b s) * pathMatrix (if a then s else 1) := by
      simp [pathFactors, product]
    rw [h, ih, path_mul]
    cases a <;> simp [pow_succ]

theorem path_loss (b : List Bool) (s : ℝ) :
    loss (pathMatrix 0) (pathFactors b s) = (s ^ b.count true) ^ 2 := by
  simp [loss, path_product, energy, pathMatrix, Fin.sum_univ_two]

private theorem path_block (p q z : ℝ) :
    energy ((2 : ℝ) • ((pathMatrix q)ᵀ * (pathMatrix (q * z * p) - pathMatrix 0) *
      (pathMatrix p)ᵀ)) = (2 * q * (q * z * p) * p) ^ 2 := by
  simp [energy, pathMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem path_gradient_tail (pre post : List Bool) (s : ℝ) :
    gradientTail (pathMatrix 0) (pathFactors pre s) (pathFactors post s) * s ^ 2 =
      4 * (s ^ (pre.count true + post.count true)) ^ 4 *
        ((post.count true : ℝ) + post.count false * s ^ 2) := by
  induction post generalizing pre with
  | nil => simp [gradientTail, pathFactors]
  | cons b bs ih =>
    have hs : pathFactors (b :: bs) s =
        pathMatrix (if b then s else 1) :: pathFactors bs s := rfl
    have ht : pathFactors pre s ++ [pathMatrix (if b then s else 1)] =
        pathFactors (pre ++ [b]) s := by simp [pathFactors]
    rw [hs, gradientTail, add_mul, ht, ih]
    unfold blockGradient
    rw [product_split, path_product, path_product, path_mul, path_mul, path_block]
    cases b <;> simp [List.count_append, pow_add, pow_succ] <;> ring

theorem path_gradient (b : List Bool) (s : ℝ) :
    gradientTail (pathMatrix 0) [] (pathFactors b s) * s ^ 2 =
      4 * (s ^ b.count true) ^ 4 * ((b.count true : ℝ) + b.count false * s ^ 2) := by
  simpa [pathFactors] using path_gradient_tail [] b s

private theorem gradientTail_nonneg {d : ℕ} (M : Mat d) (pre post : List (Mat d)) :
    0 ≤ gradientTail M pre post := by
  induction post generalizing pre with
  | nil => rfl
  | cons A post ih =>
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (ih _)

private theorem exponent_necessary {a b c D δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (h : ∀ s : ℝ, 0 < s → s < δ → c * s ^ a ≤ D * s ^ b) : b ≤ a := by
  by_contra! hba
  have lim : Tendsto (fun s : ℝ ↦ D * s ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const (0 : ℝ) (b - a) (.inr (sub_nonneg.mpr hba.le)))
    simpa [Real.zero_rpow (sub_ne_zero.mpr hba.ne')] using
      (tendsto_const_nhds (x := D)).mul (hp.tendsto.mono_left nhdsWithin_le_nhds)
  have bad : c ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds]
      with s hs hsδ
    have hpos : 0 < s := hs
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hpos a)).mp
    simpa [mul_assoc, ← Real.rpow_add hpos] using h s hpos hsδ
  linarith

/-- The path rules out every smaller exponent even when arbitrary nondiagonal factors are
allowed in the neighborhood in the definition of admissibility. -/
theorem ambient_path_lower {L : ℕ} (bits : Fin L → Bool) (θ : ℝ)
    (hk : 0 < (List.ofFn bits).count true)
    (h : Admissible (pathMatrix 0) (fun i ↦ pathMatrix (if bits i then 0 else 1)) θ) :
    1 - 1 / (2 * ((List.ofFn bits).count true : ℝ)) ≤ θ := by
  let b := List.ofFn bits
  let k : ℕ := b.count true
  let m : ℕ := b.count false
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨c, hc, ε, hε, h⟩ := h
  have hexp : 4 * (k : ℝ) ≤ 4 * k * θ + 2 := by
    apply exponent_necessary (c := c ^ 2) (D := 4 * (k + (m : ℝ)))
      (δ := min ε 1) (sq_pos_of_pos hc) (lt_min hε zero_lt_one)
    intro s hs hδ
    have hε' := lt_of_lt_of_le hδ (min_le_left _ _)
    have h1 := lt_of_lt_of_le hδ (min_le_right _ _)
    let W : Fin L → Mat 2 := fun i ↦ pathMatrix (if bits i then s else 1)
    have hW : List.ofFn W = pathFactors b s := by
      simp [W, pathFactors, b, List.map_ofFn, Function.comp_def]
    have hnear (i : Fin L) (a j : Fin 2) :
        |W i a j - pathMatrix (if bits i then 0 else 1) a j| < ε := by
      cases hi : bits i <;> fin_cases a <;> fin_cases j <;> simp [W, hi, pathMatrix, abs_of_pos hs, hε, hε']
    have hloss : loss (pathMatrix 0) (List.ofFn W) = (s ^ k) ^ 2 := by
      rw [hW, path_loss]
    have hgrad := h W hnear (hloss.symm ▸ by positivity)
    rw [hloss, hW] at hgrad
    have hsq := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hgrad
    rw [Real.sq_sqrt (gradientTail_nonneg ..)] at hsq
    have he := mul_le_mul_of_nonneg_right hsq (sq_nonneg s)
    rw [path_gradient] at he
    have hm : (k : ℝ) + m * s ^ 2 ≤ k + (m : ℝ) := by
      have ht : s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h1.le)]
      exact add_le_add_right (by simpa using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)) _
    have he' := he.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    change (c * ((s ^ k) ^ 2) ^ θ) ^ 2 * s ^ 2 ≤
      4 * (s ^ k) ^ 4 * ((k : ℝ) + m) at he'
    have hpow (x : ℝ) (n : ℕ) : (s ^ x) ^ n = s ^ (x * n) := by
      rw [Real.rpow_mul hs.le, Real.rpow_natCast]
    rw [mul_pow, ← Real.rpow_natCast s k, hpow, ← Real.rpow_mul hs.le, hpow,
      ← Real.rpow_natCast s 2, mul_assoc, ← Real.rpow_add hs, hpow] at he'
    convert he' using 1 <;> ring_nf
  change 1 - 1 / (2 * (k : ℝ)) ≤ θ
  have hn : 0 < 2 * (k : ℝ) := by positivity
  have hdiv : 1 - θ ≤ 1 / (2 * (k : ℝ)) := (le_div_iff₀ hn).mpr (by linarith)
  linarith

theorem path_partial_derivative {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ pathLoss (Function.update x i (x i + t))) (pathPartial x i) 0 := by
  let B := ∏ j ∈ Finset.univ.erase i, x j
  have hprod (t : ℝ) : (∏ j, Function.update x i (x i + t) j) = (x i + t) * B := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  have hd := (((hasDerivAt_id (0 : ℝ)).const_add (x i)).mul_const B).pow 2
  have hpi : x i * B = ∏ j, x j := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  simpa [pathLoss, pathPartial, hprod, hpi, Pi.pow_def, B] using hd

/-- An actual gradient inequality in independent path coordinates, with the sharp exponent. -/
theorem path_scalar_upper {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : 0 < pathLoss x) :
    ∃ i : Fin n, 2 * (pathLoss x) ^ (1 - 1 / (2 * (n : ℝ))) ≤ |pathPartial x i| := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P := |∏ j, x j|
  have hP : 0 < P := abs_pos.mpr (fun h ↦ by simp [pathLoss, h] at hx)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image (fun j ↦ |x j|) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have hmin : |x i| ^ n ≤ P := by
    change |x i| ^ n ≤ |∏ j, x j|
    rw [Finset.abs_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ abs_nonneg (x i)) hi
  have hroot : |x i| ≤ P ^ (n : ℝ)⁻¹ := by
    apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hP.le hn').mpr
    simpa only [Real.rpow_natCast] using hmin
  have hid : |pathPartial x i| * |x i| = 2 * P ^ 2 := by
    rw [← abs_mul]
    have hmul : pathPartial x i * x i = 2 * (∏ j, x j) ^ 2 := by
      unfold pathPartial
      rw [mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, x j) (x i),
        Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      ring
    rw [hmul, abs_of_nonneg (by positivity)]
    simp [P, sq_abs]
  have hgain : 2 * P ^ (2 - (n : ℝ)⁻¹) ≤ |pathPartial x i| := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hP ((n : ℝ)⁻¹))).mp
    rw [mul_assoc, ← Real.rpow_add hP, sub_add_cancel, Real.rpow_two, ← hid]
    exact mul_le_mul_of_nonneg_left hroot (abs_nonneg _)
  have hLoss : pathLoss x = P ^ 2 := by simp [pathLoss, P, sq_abs]
  rw [hLoss, ← Real.rpow_two P, ← Real.rpow_mul hP.le]
  convert hgain using 1
  field_simp

theorem nullity_accounting {d : ℕ} (P : Mat d) (W : List (Mat d)) :
    d - P.rank + (W.map (fun A ↦ d - A.rank)).sum =
      (d - (product W * P).rank) + totalExcess P W := by
  induction W generalizing P with
  | nil => simp [product, totalExcess]
  | cons A rest ih =>
    have h := ih (A * P)
    have hSyl := Matrix.rank_mul_ge A P
    simp only [Fintype.card_fin] at hSyl
    have hprod : product (A :: rest) * P = product rest * (A * P) := by
      simp [product, Matrix.mul_assoc]
    simp only [List.map_cons, List.sum_cons, totalExcess, hprod, layerExcess]
    have := Matrix.rank_le_width A
    have := Matrix.rank_le_width P
    have := Matrix.rank_le_width (A * P)
    omega

private theorem restricted_rank_inequality {d : ℕ} (f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    {S T : Submodule ℝ (Fin d → ℝ)} (hST : S ≤ T) :
    Module.finrank ℝ (T.map f) + Module.finrank ℝ S ≤
      Module.finrank ℝ (S.map f) + Module.finrank ℝ T := by
  let inc : (f.domRestrict S).ker →ₗ[ℝ] (f.domRestrict T).ker :=
    { toFun := fun x ↦ ⟨⟨x.val.val, hST x.val.property⟩, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective inc := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val.val) h))
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  have hS := (f.domRestrict S).finrank_range_add_finrank_ker
  have hT := (f.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hS hT
  omega

theorem frobenius_rank_inequality {d : ℕ} (A B C : Mat d) :
    (B * A).rank + (C * B).rank ≤ B.rank + (C * B * A).rank := by
  have hST : (B * A).mulVecLin.range ≤ B.mulVecLin.range := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have h := restricted_rank_inequality C.mulVecLin hST
  rw [Matrix.mul_assoc]
  unfold Matrix.rank
  rw [Matrix.mulVecLin_mul C B, Matrix.mulVecLin_mul C (B * A),
    LinearMap.range_comp, LinearMap.range_comp]
  omega

theorem triple_nullity_accounting {d : ℕ} (A B C : Mat d) :
    let t := ranks A B C
    t.m11 + t.m12 + t.m22 + (d - t.r) =
      (d - t.r₁) + (d - t.r₂) + (d - t.r₃) := by
  dsimp [TripleRanks.m11, TripleRanks.m22, TripleRanks.m12, ranks]
  have h₁ := Matrix.rank_mul_ge B A
  have h₂ := Matrix.rank_mul_ge C B
  simp only [Fintype.card_fin] at h₁ h₂
  have h₃ := frobenius_rank_inequality A B C
  have := Matrix.rank_le_width A
  have := Matrix.rank_le_width B
  have := Matrix.rank_le_width C
  have := Matrix.rank_le_width (C * B * A)
  omega

theorem cubic_transfer_iff (t : TripleRanks) :
    t.cubic ↔ ∃ left right : ℕ,
      left ≤ t.r₁ - t.r₂₁ ∧ right ≤ t.r₃ - t.r₃₂ ∧ left + right ≤ t.m12 ∧
      0 < t.m11 + left ∧ 0 < t.m22 + right := by
  unfold TripleRanks.cubic
  constructor
  · intro h
    refine ⟨if t.m11 = 0 then 1 else 0, if t.m22 = 0 then 1 else 0, ?_⟩
    split_ifs at * <;> omega
  · rintro ⟨i, j, h⟩
    split_ifs <;> omega

private theorem sq_arrayNorm {u v : ℕ} (X : Fin u → Fin v → ℝ) :
    arrayNorm X ^ 2 = ∑ i, ∑ j, X i j ^ 2 := Real.sq_sqrt (by positivity)

private theorem abs_entry_le {u v : ℕ} (X : Fin u → Fin v → ℝ) (i : Fin u) (j : Fin v) :
    |X i j| ≤ arrayNorm X := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  change |X i j| ^ 2 ≤ arrayNorm X ^ 2
  rw [sq_abs, sq_arrayNorm]
  exact (Finset.single_le_sum (f := fun j ↦ X i j ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, X i j ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- The vertex-cover estimate on the adjoint derivative. The perturbation is arbitrary.
All constants are independent of the values and signs of the factors. -/
theorem graph_robust_bound {u v : ℕ} (edge : Fin u → Fin v → Bool) (a : Fin u → ℝ)
    (b : Fin v → ℝ) (E : Fin u → Fin v → ℝ) :
    let X := edgeValue edge a b
    let Z := fun i j ↦ X i j + E i j
    arrayNorm X ^ 2 - 2 * arrayNorm E * arrayNorm X ≤
      Real.sqrt (arrayNorm X) *
      ((∑ i, |leftAdjoint edge b Z i|) + ∑ j, |rightAdjoint edge a Z j|) := by
  classical
  let X := edgeValue edge a b
  let Z := fun i j ↦ X i j + E i j
  let x := arrayNorm X
  let t := Real.sqrt x
  let U := fun i ↦ if |a i| ≤ t then (1 : ℝ) else 0
  let V := fun j ↦ if |b j| ≤ t then (1 : ℝ) else 0
  let g := leftAdjoint edge b Z
  let h := rightAdjoint edge a Z
  change x ^ 2 - 2 * arrayNorm E * x ≤ t * ((∑ i, |g i|) + ∑ j, |h j|)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = x := Real.sq_sqrt hx
  have hg (i) : g i * a i = ∑ j, Z i j * X i j := by
    simp only [g, leftAdjoint, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    cases he : edge i j <;> simp [X, edgeValue, he]
    ring
  have hh (j) : h j * b j = ∑ i, Z i j * X i j := by
    simp only [h, rightAdjoint, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    cases he : edge i j <;> simp [X, edgeValue, he]
    ring
  have hcauchy : ∑ i, ∑ j, |E i j| * |X i j| ≤ arrayNorm E * x := by
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin u × Fin v))
      (fun ij ↦ |E ij.1 ij.2|) (fun ij ↦ |X ij.1 ij.2|)
    simpa [Fintype.sum_prod_type, arrayNorm, x, sq_abs] using hCS
  have hpoint (i j) :
      X i j ^ 2 - 2 * (|E i j| * |X i j|) ≤ (U i + V j) * (Z i j * X i j) := by
    by_cases he : edge i j = true
    · have hval : X i j = a i * b j := by simp [X, edgeValue, he]
      have hcover : |a i| ≤ t ∨ |b j| ≤ t := by
        by_contra! bad
        have hbig := mul_lt_mul_of_pos_right bad.1 (lt_of_le_of_lt ht bad.2)
        have hsm := mul_le_mul_of_nonneg_left bad.2.le ht
        have heq := abs_entry_le X i j
        rw [hval, abs_mul] at heq
        change |a i| * |b j| ≤ x at heq
        nlinarith
      have habs := neg_abs_le (E i j * X i j)
      rw [abs_mul] at habs
      have hnn := mul_nonneg (abs_nonneg (E i j)) (abs_nonneg (X i j))
      dsimp [U, V, Z]
      split_ifs <;> first | nlinarith [sq_nonneg (X i j)] | tauto
    · simp [X, edgeValue, he]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpoint i j
  have htot :
      ∑ i, ∑ j, (U i + V j) * (Z i j * X i j) =
        (∑ i, U i * (g i * a i)) + ∑ j, V j * (h j * b j) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [hg, Finset.mul_sum]
    · rw [Finset.sum_comm]
      simp_rw [hh, Finset.mul_sum]
  have hleft (i) : U i * (g i * a i) ≤ t * |g i| := by
    dsimp [U]
    split_ifs with hsmall
    · simpa [mul_comm] using (le_abs_self (g i * a i)).trans
        (by rw [abs_mul, mul_comm t]; exact mul_le_mul_of_nonneg_left hsmall (abs_nonneg _))
    · simp [mul_nonneg ht]
  have hright (j) : V j * (h j * b j) ≤ t * |h j| := by
    dsimp [V]
    split_ifs with hsmall
    · simpa [mul_comm] using (le_abs_self (h j * b j)).trans
        (by rw [abs_mul, mul_comm t]; exact mul_le_mul_of_nonneg_left hsmall (abs_nonneg _))
    · simp [mul_nonneg ht]
  rw [htot] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [← sq_arrayNorm] at hsum
  have hL := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hleft i
  have hR := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hright j
  rw [← Finset.mul_sum] at hL hR
  change x ^ 2 - 2 * _ ≤ _ at hsum
  linarith

/-- The quantitative Euclidean version of the outer-product estimate in the paper. -/
theorem graph_three_quarters {u v : ℕ} (edge : Fin u → Fin v → Bool) (a : Fin u → ℝ)
    (b : Fin v → ℝ) (E : Fin u → Fin v → ℝ)
    (hE : arrayNorm E ≤ arrayNorm (edgeValue edge a b) / 4) :
    let X := edgeValue edge a b
    let Z := fun i j ↦ X i j + E i j
    (arrayNorm X ^ 2) ^ (3 / 4 : ℝ) ≤
      2 * (Real.sqrt u + Real.sqrt v) *
        Real.sqrt ((∑ i, (leftAdjoint edge b Z i) ^ 2) + ∑ j, (rightAdjoint edge a Z j) ^ 2) := by
  let X := edgeValue edge a b
  let x := arrayNorm X
  let Z := fun i j ↦ X i j + E i j
  let g := leftAdjoint edge b Z
  let h := rightAdjoint edge a Z
  let G := Real.sqrt ((∑ i, (g i) ^ 2) + ∑ j, (h j) ^ 2)
  change (x ^ 2) ^ (3 / 4 : ℝ) ≤ 2 * (Real.sqrt u + Real.sqrt v) * G
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  by_cases h0 : x = 0
  · simp [h0, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
    dsimp [G]
    positivity
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx'
  have hL := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin u ↦ (1 : ℝ)) (fun i ↦ |g i|)
  have hR := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin v ↦ (1 : ℝ)) (fun j ↦ |h j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hL hR
  have hGL : Real.sqrt (∑ i, (g i) ^ 2) ≤ G := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hGR : Real.sqrt (∑ j, (h j) ^ 2) ≤ G := Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  have hsize : (∑ i, |g i|) + ∑ j, |h j| ≤ (Real.sqrt u + Real.sqrt v) * G := by
    rw [add_mul]
    exact add_le_add (hL.trans (mul_le_mul_of_nonneg_left hGL (Real.sqrt_nonneg _)))
      (hR.trans (mul_le_mul_of_nonneg_left hGR (Real.sqrt_nonneg _)))
  have hcover := graph_robust_bound edge a b E
  change x ^ 2 - 2 * arrayNorm E * x ≤ Real.sqrt x * ((∑ i, |g i|) + ∑ j, |h j|) at hcover
  change arrayNorm E ≤ x / 4 at hE
  have herror := mul_le_mul_of_nonneg_right hE hx
  have hpow : (x ^ 2) ^ (3 / 4 : ℝ) * Real.sqrt x = x ^ 2 := by
    rw [← Real.rpow_two x, ← Real.rpow_mul hx, Real.sqrt_eq_rpow, ← Real.rpow_add hx']
    norm_num
  apply (mul_le_mul_iff_left₀ hs).mp
  rw [hpow]
  nlinarith [hcover.trans (mul_le_mul_of_nonneg_left hsize hs.le)]

theorem single_factor_upper {d : ℕ} (M : Mat d) :
    Admissible M (fun _ : Fin 1 ↦ M) (1 / 2) := by
  refine ⟨2, by norm_num, 1, by norm_num, ?_⟩
  intro W _ _
  let R := W 0 - M
  have hE : 0 ≤ energy R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hscale : energy ((2 : ℝ) • R) = 4 * energy R := by
    simp only [energy, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    norm_num
  have hl : loss M (List.ofFn W) = energy R := by simp [R, loss, List.ofFn_succ, product]
  have hg : gradientTail M [] (List.ofFn W) = 4 * energy R := by
    simpa [List.ofFn_succ, gradientTail, blockGradient, product, R] using hscale
  rw [hl, hg, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]

private theorem sq_matNorm {d : ℕ} (A : Mat d) :
    arrayNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem arrayNorm_mul {d : ℕ} (A B : Mat d) :
    arrayNorm (A * B) ≤ arrayNorm A * arrayNorm B := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  change arrayNorm (A * B) ^ 2 ≤ (arrayNorm A * arrayNorm B) ^ 2
  rw [mul_pow, sq_matNorm, sq_matNorm, sq_matNorm]
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j k ↦ B k j ^ 2), Finset.sum_mul]

private theorem arrayNorm_scale {d : ℕ} (t : ℝ) (A : Mat d) :
    arrayNorm (t • A) = |t| * arrayNorm A := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
  change arrayNorm (t • A) ^ 2 = (|t| * arrayNorm A) ^ 2
  simp only [mul_pow, sq_matNorm, Matrix.smul_apply, smul_eq_mul, sq_abs, Finset.mul_sum]

private theorem adjugate_bound {d : ℕ} (U V R : Mat d) :
    |U.det * V.det| * arrayNorm R ≤ arrayNorm U.adjugate * arrayNorm V.adjugate *
      arrayNorm (U * R * V) := by
  have heq : U.adjugate * (U * R * V) * V.adjugate = (U.det * V.det) • R := by
    rw [← Matrix.mul_assoc U.adjugate, ← Matrix.mul_assoc U.adjugate, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc R V,
      Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have first := arrayNorm_mul (U.adjugate * (U * R * V)) V.adjugate
  have second := arrayNorm_mul U.adjugate (U * R * V)
  rw [heq, arrayNorm_scale] at first
  calc
    _ ≤ _ := first
    _ ≤ (arrayNorm U.adjugate * arrayNorm (U * R * V)) * arrayNorm V.adjugate :=
      mul_le_mul_of_nonneg_right second (show 0 ≤ arrayNorm V.adjugate from Real.sqrt_nonneg _)
    _ = _ := mul_right_comm _ _ _

private theorem block_energy_le {d : ℕ} (M : Mat d) (start left : List (Mat d))
    (A : Mat d) (right : List (Mat d)) :
    energy (blockGradient M (start ++ left) A right) ≤ gradientTail M start (left ++ A :: right) := by
  induction left generalizing start with
  | nil => simpa [gradientTail] using
      (le_add_of_nonneg_right (a := energy (blockGradient M start A right))
        (gradientTail_nonneg M (start ++ [A]) right))
  | cons B bs ih =>
    rw [List.cons_append, gradientTail]
    have h := ih (start ++ [B])
    rw [List.append_assoc] at h
    exact h.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private theorem product_continuous {d n : ℕ} {T : Type*} [TopologicalSpace T]
    (W : Fin n → T → Mat d) (hW : ∀ i, Continuous (W i)) :
    Continuous fun t ↦ product (List.ofFn (fun i ↦ W i t)) := by
  induction n with
  | zero => simp [product, continuous_const]
  | succ n ih =>
    simp only [List.ofFn_succ, product, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact (ih (fun i ↦ W i.succ) (fun i ↦ hW i.succ)).matrix_mul (hW 0)

private theorem continuous_arrayNorm {d : ℕ} : Continuous (arrayNorm (u := d) (v := d)) := by
  unfold arrayNorm
  fun_prop

private theorem box_of_eventually {d n : ℕ} (W₀ : Fin n → Mat d) (P : (Fin n → Mat d) → Prop)
    (h : ∀ᶠ W in 𝓝 W₀, P W) :
    ∃ ε > (0 : ℝ), ∀ W : Fin n → Mat d, (∀ i a b, |W i a b - W₀ i a b| < ε) → P W := by
  change ∀ᶠ W in 𝓝 (show Fin n → Fin d → Fin d → ℝ from W₀), P W at h
  have hn : {W : Fin n → Fin d → Fin d → ℝ | P W} ∈
      𝓝 (show Fin n → Fin d → Fin d → ℝ from W₀) := h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε, hε, fun W hW ↦ hball ?_⟩
  change dist (show Fin n → Fin d → Fin d → ℝ from W) W₀ < ε
  apply (dist_pi_lt_iff (X := fun _ : Fin n ↦ Fin d → Fin d → ℝ) hε).mpr
  intro i
  apply (dist_pi_lt_iff (X := fun _ : Fin d ↦ Fin d → ℝ) hε).mpr
  intro a
  apply (dist_pi_lt_iff (X := fun _ : Fin d ↦ ℝ) hε).mpr
  exact hW i a

/-- If the products on either side of a layer are invertible at the central tuple, the
square-root inequality holds in a neighborhood in the full space of matrix entries. -/
theorem invertible_neighbors_upper {d p q : ℕ} (pre : Fin p → Mat d) (A : Mat d)
    (post : Fin q → Mat d) (M : Mat d)
    (hp : (product (List.ofFn pre)).det ≠ 0) (hq : (product (List.ofFn post)).det ≠ 0) :
    Admissible M (Fin.append pre (Fin.cons A post)) (1 / 2) := by
  let W₀ := Fin.append pre (Fin.cons A post)
  let l := fun W : Fin (p + (q+1)) → Mat d ↦ List.ofFn fun i : Fin p ↦ W (i.castAdd (q+1))
  let r := fun W : Fin (p + (q+1)) → Mat d ↦ List.ofFn fun j : Fin q ↦ W (Fin.natAdd p j.succ)
  let A' := fun W : Fin (p + (q+1)) → Mat d ↦ W (Fin.natAdd p 0)
  let U := fun W ↦ (product (r W))ᵀ
  let V := fun W ↦ (product (l W))ᵀ
  have hU : Continuous U := (product_continuous _ (fun j ↦ continuous_apply (Fin.natAdd p j.succ))).matrix_transpose
  have hV : Continuous V := (product_continuous _ (fun i ↦ continuous_apply (i.castAdd (q+1)))).matrix_transpose
  let D := fun W ↦ |(U W).det * (V W).det|
  let K := fun W ↦ arrayNorm (U W).adjugate * arrayNorm (V W).adjugate + 1
  have hD : Continuous D := (hU.matrix_det.mul hV.matrix_det).abs
  have hK : Continuous K :=
    ((continuous_arrayNorm.comp hU.matrix_adjugate).mul
      (continuous_arrayNorm.comp hV.matrix_adjugate)).add continuous_const
  have hD₀ : 0 < D W₀ := by
    apply abs_pos.mpr
    simpa only [U, V, W₀, l, r, Matrix.det_transpose, Fin.append_left, Fin.append_right,
      Fin.cons_succ] using mul_ne_zero hq hp
  have hK₀ : 0 < K W₀ + 1 := by dsimp [K, arrayNorm]; positivity
  let c := D W₀ / (2 * (K W₀ + 1))
  have hc : 0 < c := div_pos hD₀ (by positivity)
  have hev : ∀ᶠ W in 𝓝 W₀, D W₀ / 2 < D W ∧ K W < K W₀ + 1 :=
    Filter.Eventually.and
      (hD.continuousAt (lt_mem_nhds (by linarith : D W₀ / 2 < D W₀)))
      (hK.continuousAt (gt_mem_nhds (by linarith : K W₀ < K W₀ + 1)))
  obtain ⟨ε, hε, hbox⟩ := box_of_eventually W₀ _ hev
  refine ⟨c, hc, ε, hε, ?_⟩
  intro W hclose _
  obtain ⟨hDW, hKW⟩ := hbox W hclose
  have hsplit : List.ofFn W = l W ++ A' W :: r W := by
    have hw : W = Fin.append (fun i : Fin p ↦ W (i.castAdd (q+1)))
        (fun j ↦ W (Fin.natAdd p j)) := (Fin.append_castAdd_natAdd (f := W)).symm
    conv_lhs => rw [hw, List.ofFn_fin_append, List.ofFn_succ]
  let R := product (List.ofFn W) - M
  let B := U W * R * V W
  have hgr := block_energy_le M [] (l W) (A' W) (r W)
  have hb : blockGradient M (l W) (A' W) (r W) = (2 : ℝ) • B := by
    simp only [B, U, V, R, blockGradient, hsplit]
  simp only [List.nil_append, hb, ← hsplit] at hgr
  have hg : arrayNorm B ≤ Real.sqrt (gradientTail M [] (List.ofFn W)) := by
    have hrt := Real.sqrt_le_sqrt hgr
    change arrayNorm ((2 : ℝ) • B) ≤ _ at hrt
    rw [arrayNorm_scale, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hrt
    linarith [show 0 ≤ arrayNorm B from Real.sqrt_nonneg _]
  have hadj := adjugate_bound (U W) (V W) R
  change D W * arrayNorm R ≤ _ * _ * arrayNorm B at hadj
  have hratio : c * arrayNorm R ≤ arrayNorm B := by
    apply (le_of_mul_le_mul_left · hK₀)
    have hmul : (K W₀ + 1) * c = D W₀ / 2 := by dsimp [c]; field_simp
    rw [← mul_assoc, hmul]
    exact (mul_le_mul_of_nonneg_right hDW.le (Real.sqrt_nonneg _)).trans
      (hadj.trans (mul_le_mul_of_nonneg_right (by dsimp [K] at hKW; linarith)
        (Real.sqrt_nonneg _)))
  rw [← Real.sqrt_eq_rpow]
  exact hratio.trans hg

private noncomputable def residualTail {d : ℕ} (R : Mat d) (pre : List (Mat d)) :
    List (Mat d) → ℝ
  | [] => 0
  | A :: post => energy ((2 : ℝ) • ((product post)ᵀ * R * (product pre)ᵀ)) +
      residualTail R (pre ++ [A]) post

private theorem residual_exact {d : ℕ} (M : Mat d) (pre post : List (Mat d)) :
    gradientTail M pre post = residualTail (product (pre ++ post) - M) pre post := by
  induction post generalizing pre with
  | nil => rfl
  | cons A post ih => simp [gradientTail, residualTail, blockGradient, ih, List.append_assoc]

private theorem energy_scale {d : ℕ} (t : ℝ) (M : Mat d) : energy (t • M) = t ^ 2 * energy M := by
  simp only [energy, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem residual_scale {d : ℕ} (t : ℝ) (M : Mat d) (pre post : List (Mat d)) :
    residualTail (t • M) pre post = t ^ 2 * residualTail M pre post := by
  induction post generalizing pre with
  | nil => simp [residualTail]
  | cons A post ih =>
    simp only [residualTail, Matrix.mul_smul, Matrix.smul_mul, smul_comm (2 : ℝ) t,
      energy_scale, ih, mul_add]

private theorem continuous_eval_product {d : ℕ} (f : List (ℝ → Mat d))
    (hf : ∀ g ∈ f, Continuous g) : Continuous fun s ↦ product (f.map (fun g ↦ g s)) := by
  induction f with
  | nil => simp [product, continuous_const]
  | cons A tail ih =>
    simp only [List.map_cons, product, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact (ih fun g h ↦ hf g (List.mem_cons_of_mem _ h)).matrix_mul (hf A (List.mem_cons_self ..))

private theorem continuous_residual {d : ℕ} (M : Mat d) (pre post : List (ℝ → Mat d))
    (hp : ∀ g ∈ pre, Continuous g) (hq : ∀ g ∈ post, Continuous g) :
    Continuous fun s ↦ residualTail M (pre.map (fun g ↦ g s)) (post.map (fun g ↦ g s)) := by
  induction post generalizing pre with
  | nil => exact continuous_const
  | cons A post ih =>
    have ht : ∀ g ∈ post, Continuous g := fun g h ↦ hq g (List.mem_cons_of_mem _ h)
    have hp' : ∀ g ∈ pre ++ [A], Continuous g := by
      intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with h | rfl
      · exact hp g h
      · exact hq _ (List.mem_cons_self ..)
    have hcu := continuous_eval_product post ht
    have hcv := continuous_eval_product pre hp
    have he : Continuous (energy (d := d)) := by unfold energy; fun_prop
    have hm : Continuous fun s ↦ (2 : ℝ) • ((product (post.map (fun g ↦ g s)))ᵀ * M *
        (product (pre.map (fun g ↦ g s)))ᵀ) :=
      ((hcu.matrix_transpose.matrix_mul (continuous_const (y := M))).matrix_mul
        hcv.matrix_transpose).const_smul (2 : ℝ)
    simpa only [List.map_cons, residualTail, List.map_append, List.map_nil, Pi.add_def,
      Function.comp_def] using
      (he.comp hm).add (ih (pre ++ [A]) hp' ht)

private theorem energy_pos {d : ℕ} {M : Mat d} (hM : M ≠ 0) : 0 < energy M := by
  by_contra! h
  apply hM
  ext i j
  have hnorm : arrayNorm M ^ 2 = energy M := sq_matNorm M
  have hentry := abs_entry_le (fun a b ↦ M a b) i j
  change |M i j| ≤ arrayNorm M at hentry
  have hz : arrayNorm M = 0 := by nlinarith [Real.sqrt_nonneg (energy M), sq_nonneg (arrayNorm M)]
  rw [hz] at hentry
  exact abs_nonpos_iff.mp hentry

/-- The square-root exponent is a necessary lower bound at every exact fit of a nonzero
matrix, even when all factors are singular. -/
theorem half_necessary {d n : ℕ} (W₀ : Fin (n+1) → Mat d) (M : Mat d) (θ : ℝ)
    (hM : M ≠ 0) (hfit : product (List.ofFn W₀) = M) (h : Admissible M W₀ θ) :
    (1 / 2 : ℝ) ≤ θ := by
  obtain ⟨c, hc, ε, hε, h⟩ := h
  let fs : List (ℝ → Mat d) :=
    (fun s : ℝ ↦ (1 + s) • W₀ 0) :: List.ofFn (fun j : Fin n ↦ fun _ : ℝ ↦ W₀ j.succ)
  let W : ℝ → Fin (n+1) → Mat d := fun s ↦ Fin.cons ((1 + s) • W₀ 0) (fun j ↦ W₀ j.succ)
  have hlist (s : ℝ) : List.ofFn (W s) = fs.map (fun g ↦ g s) := by
    simp [W, fs, List.ofFn_succ, List.map_ofFn, Function.comp_def]
  have hr (s : ℝ) : product (List.ofFn (W s)) - M = s • M := by
    have hbase : product (List.ofFn fun i : Fin n ↦ W₀ i.succ) * W₀ 0 = M := by
      simpa [List.ofFn_succ, product] using hfit
    have hw : product (List.ofFn (W s)) =
        product (List.ofFn fun i : Fin n ↦ W₀ i.succ) * ((1 + s) • W₀ 0) := by
      simp [W, List.ofFn_succ, product]
    rw [hw, Matrix.mul_smul, hbase, add_smul, one_smul, add_sub_cancel_left]
  have hfs : ∀ g ∈ fs, Continuous g := by
    intro g hg
    simp only [fs, List.mem_cons, List.mem_ofFn] at hg
    rcases hg with rfl | ⟨i, rfl⟩
    · exact (continuous_const.add continuous_id).smul continuous_const
    · exact continuous_const
  let F := fun s : ℝ ↦ residualTail M [] (fs.map (fun g ↦ g s))
  have hF : Continuous F := continuous_residual M [] fs (by simp) hfs
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i a b, |W s i a b - W₀ i a b| < ε := by
    simp only [Filter.eventually_all]
    intro i a b
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hh : Continuous fun s : ℝ ↦ |(1+s) * W₀ 0 a b - W₀ 0 a b| := by fun_prop
      have hzero : |(1+(0:ℝ)) * W₀ 0 a b - W₀ 0 a b| < ε := by simpa using hε
      exact hh.continuousAt (gt_mem_nhds hzero)
    · simpa [W] using (Filter.Eventually.of_forall (p := fun _ : ℝ ↦ 0 < ε) (fun _ ↦ hε) :
          ∀ᶠ _ in 𝓝 (0 : ℝ), 0 < ε)
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), F s < F 0 + 1 :=
    hF.continuousAt (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp (hn.and hb)
  have hE := energy_pos hM
  have horder : (1 : ℝ) ≤ 2 * θ := by
    apply exponent_necessary (c := c * (energy M) ^ θ) (D := Real.sqrt (F 0 + 1))
      (δ := δ) (by positivity) hδ
    intro s hs hsδ
    obtain ⟨hnear, hbound⟩ := hδball (show s ∈ Metric.ball (0 : ℝ) δ by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs] using hsδ)
    have hl : loss M (List.ofFn (W s)) = s ^ 2 * energy M := by rw [loss, hr, energy_scale]
    have hgrad : gradientTail M [] (List.ofFn (W s)) = s ^ 2 * F s := by
      rw [residual_exact, List.nil_append, hr, residual_scale, hlist]
    have hh := h (W s) hnear (hl.symm ▸ by positivity)
    rw [hl, hgrad, Real.mul_rpow (sq_nonneg _) hE.le, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hs.le, ← Real.rpow_two s, ← Real.rpow_mul hs.le] at hh
    rw [Real.rpow_one]
    calc
      _ = c * (s ^ (2 * θ) * (energy M) ^ θ) := by ring
      _ ≤ _ := hh
      _ ≤ _ := by rw [mul_comm (Real.sqrt (F 0 + 1)) s]; gcongr
  linarith

theorem invertible_neighbors_sharp {d p q : ℕ} (pre : Fin p → Mat d) (A : Mat d)
    (post : Fin q → Mat d) (M : Mat d)
    (hp : (product (List.ofFn pre)).det ≠ 0) (hq : (product (List.ofFn post)).det ≠ 0)
    (hM : M ≠ 0) (hfit : product (List.ofFn (Fin.append pre (Fin.cons A post))) = M) :
    IsSharp M (Fin.append pre (Fin.cons A post)) (1 / 2) := by
  refine ⟨invertible_neighbors_upper pre A post M hp hq, fun θ hθ ↦ ?_⟩
  exact half_necessary (n := p+q) _ M θ hM hfit hθ

theorem cubic_witness_loss (s t : ℝ) (ht : t ≠ 0) :
    loss cubicTarget (List.ofFn (cubicTuple s t)) = s ^ 6 := by
  simp [loss, energy, product, cubicTuple, cubicTarget, Fin.sum_univ_three, List.ofFn_succ]
  field_simp

theorem cubic_witness_gradient (s t : ℝ) (ht : t ≠ 0) :
    gradientTail cubicTarget [] (List.ofFn (cubicTuple s t)) =
      (2 * (t + t⁻¹) * s ^ 5) ^ 2 := by
  simp [gradientTail, blockGradient, energy, product, cubicTuple, cubicTarget, Matrix.mul_apply,
    Fin.sum_univ_three, List.ofFn_succ, Matrix.vecMul, dotProduct]
  field_simp
  ring

theorem cubic_witness_lower (θ : ℝ) (h : Admissible cubicTarget (cubicTuple 0 0) θ) :
    (5 / 6 : ℝ) ≤ θ := by
  obtain ⟨c, hc, ε, hε, h⟩ := h
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : t < ε := by dsimp [t]; linarith
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i a b,
      |cubicTuple s t i a b - cubicTuple 0 0 i a b| < ε := by
    simp only [Filter.eventually_all]
    intro i a b
    have hcont : Continuous fun s ↦ |cubicTuple s t i a b - cubicTuple 0 0 i a b| := by
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [cubicTuple] <;> fun_prop
    have h0 : |cubicTuple 0 t i a b - cubicTuple 0 0 i a b| < ε := by
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [cubicTuple, abs_of_pos ht, htε, hε]
    exact hcont.continuousAt (gt_mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  have he : (5 : ℝ) ≤ 6 * θ := by
    apply exponent_necessary (c := c) (D := 2 * (t + t⁻¹)) (δ := δ) hc hδ
    intro s hs hsδ
    have hnear := hball (show s ∈ Metric.ball (0 : ℝ) δ by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs] using hsδ)
    have hL := cubic_witness_loss s t ht.ne'
    have hθ := h (cubicTuple s t) hnear (hL.symm ▸ by positivity)
    rw [hL, cubic_witness_gradient s t ht.ne', Real.sqrt_sq (by positivity),
      ← Real.rpow_natCast s 6, ← Real.rpow_mul hs.le] at hθ
    norm_num at hθ ⊢
    exact hθ
  linarith

/-- The overlapping-path lemma.  One distinguished break is charged to an interval that is
alive at a and dead before b. All the other breaks are charged to different input intervals. -/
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
        cutCount J a b ≤ intervalNullity birth death a b := by
  classical
  let others := Finset.univ.filter fun j ↦ birth j = 0 ∧ death j < L ∧ j ≠ path 0
  let cut := fun i ↦ death (path i) + 1
  let J := (Finset.range k).image cut
  change J.card = k ∧ J.Nonempty ∧ J ⊆ Finset.Icc 1 L ∧ _
  have hmono : StrictMonoOn cut (Set.Iio k) := fun _ hi _ hj hij ↦
    Nat.add_lt_add_right (hends hi hj hij) 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    simpa [Finset.coe_range] using hmono.injOn
  · exact ⟨cut 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hL i (Finset.mem_range.mp hi)⟩
  · intro a b
    let S := others.filter (fun j ↦ a ≤ death j ∧ death j < b)
    let T := Finset.univ.filter (fun j ↦ birth j ≤ a ∧ a ≤ death j ∧ death j < b)
    change S.card + cutCount J a b ≤ T.card
    have hST : S ⊆ T := by
      intro j hj
      obtain ⟨hj', hd⟩ := Finset.mem_filter.mp hj
      obtain ⟨_, hb, _⟩ := Finset.mem_filter.mp hj'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ Nat.zero_le _, hd⟩
    unfold cutCount
    split_ifs with hit
    · obtain ⟨j, hj⟩ := hit
      obtain ⟨hjJ, hjab⟩ := Finset.mem_filter.mp hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hjJ
      let I := (Finset.range k).filter (fun i ↦ a < cut i ∧ cut i ≤ b)
      have hI : I.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hjab⟩⟩
      let t := I.min' hI
      obtain ⟨htk, hlt, hle⟩ := Finset.mem_filter.mp (I.min'_mem hI)
      have htk' : t < k := Finset.mem_range.mp htk
      have hborn : birth (path t) ≤ a := by
        by_cases ht : t = 0
        · simpa only [ht, hstart] using Nat.zero_le a
        · have hprev : t-1 < t := by omega
          have htcut : cut (t-1) < cut t := hmono (lt_trans hprev htk') htk' hprev
          have hc : cut (t-1) ≤ a := by
            by_contra! bad
            have hmem : t-1 ∈ I := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (lt_trans hprev htk'), bad, htcut.le.trans hle⟩
            exact (not_le_of_gt hprev) (Finset.min'_le _ _ hmem)
          have hstep := hoverlap (t-1) (lt_trans hprev htk')
          rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hstep
          exact hstep.trans hc
      have hT : path t ∈ T := by
        change a < death (path t) + 1 at hlt
        change death (path t) + 1 ≤ b at hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hborn, by omega, by omega⟩
      have hnot : path t ∉ S := by
        intro hm
        obtain ⟨hm', _⟩ := Finset.mem_filter.mp hm
        obtain ⟨_, hzero, _, hne⟩ := Finset.mem_filter.mp hm'
        by_cases ht : t = 0
        · exact hne (congrArg path ht)
        · have hpos := hinner t (Nat.pos_of_ne_zero ht) htk'
          omega
      simpa [hnot] using Finset.card_le_card (Finset.insert_subset hT hST)
    · simpa using Finset.card_le_card hST

theorem weighted_adjoint_identity {n m D : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hF : ∀ x i j, DifferentiableAt ℝ (fun h : ℝ ↦ F (Function.update x i (x i + h)) j) 0)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) (z : Fin m → ℝ) (i : Fin n) :
    t ^ w i * jacAdj F (dilate w t x) (t ^ D • z) i = t ^ (2 * D) * jacAdj F x z i := by
  let u := dilate w t x
  have hup (h : ℝ) : Function.update u i (u i + t ^ w i * h) =
      dilate w t (Function.update x i (x i + h)) := by
    funext a
    by_cases he : a = i
    · subst a; simp [u, dilate, mul_add]
    · simp [u, dilate, Function.update_of_ne he]
  have hd (j : Fin m) :
      deriv (fun h ↦ F (Function.update u i (u i + h)) j) 0 * t ^ w i =
        t ^ D * deriv (fun h ↦ F (Function.update x i (x i + h)) j) 0 := by
    let g := fun h : ℝ ↦ F (Function.update u i (u i + h)) j
    let f := fun h : ℝ ↦ F (Function.update x i (x i + h)) j
    have hg : HasDerivAt g (deriv g 0) (t ^ w i * 0) := by
      simpa [g] using (hF u i j).hasDerivAt
    have hinner : HasDerivAt (fun h : ℝ ↦ t ^ w i * h) (t ^ w i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (t ^ w i)
    have hfg : (fun h : ℝ ↦ g (t ^ w i * h)) = (fun h : ℝ ↦ t ^ D * f h) := by
      funext h
      simp only [g, f, hup, hscale t ht, Pi.smul_apply, smul_eq_mul]
    have hcomp := hg.comp 0 hinner
    change HasDerivAt (fun h : ℝ ↦ g (t ^ w i * h)) _ 0 at hcomp
    rw [hfg] at hcomp
    exact hcomp.unique ((hF x i j).hasDerivAt.const_mul (t ^ D))
  change t ^ w i * jacAdj F u (t ^ D • z) i = _
  simp only [jacAdj, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show 2 * D = D + D by omega, pow_add]
  linear_combination t ^ D * z j * hd j

private theorem norm_smul_vec {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : vecNorm (c • x) = |c| * vecNorm x := by
  simp only [vecNorm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem vecNorm_le_abs {n : ℕ} {x y : Fin n → ℝ} (h : ∀ i, |x i| ≤ |y i|) :
    vecNorm x ≤ vecNorm y := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (h i)

/-- Radial propagation of the upper bound. The bound at a point v on a transverse sphere
passes to every point on the entire weighted ray inside it. The exponent is preserved. -/
theorem weighted_ray_bound {n m D K : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hD : 0 < D) (hDK : D ≤ K) (hw : ∀ i, 1 ≤ w i)
    (hF : ∀ x i j, DifferentiableAt ℝ (fun h : ℝ ↦ F (Function.update x i (x i + h)) j) 0)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (c : ℝ) (hc : 0 ≤ c) (v : Fin n → ℝ) (z : Fin m → ℝ)
    (hb : c * vecNorm (F v) ^ (2 - 1 / (K : ℝ)) ≤ vecNorm (jacAdj F v z))
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    c * vecNorm (F (dilate w t v)) ^ (2 - 1 / (K : ℝ)) ≤
      vecNorm (jacAdj F (dilate w t v) (t ^ D • z)) := by
  let α := 2 - 1 / (K : ℝ)
  let G := jacAdj F v z
  let G' := jacAdj F (dilate w t v) (t ^ D • z)
  have hcompare : vecNorm ((t ^ (2*D)) • G) ≤ vecNorm (t • G') := by
    apply vecNorm_le_abs
    intro i
    have he := weighted_adjoint_identity w F hF hscale t ht v z i
    change t ^ w i * G' i = t ^ (2*D) * G i at he
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← he, abs_mul, abs_mul, abs_of_pos (pow_pos ht _), abs_of_pos ht]
    have hw' : t ^ w i ≤ t ^ 1 := pow_le_pow_of_le_one ht.le ht1 (hw i)
    exact mul_le_mul_of_nonneg_right (by simpa using hw') (abs_nonneg _)
  rw [norm_smul_vec, norm_smul_vec, abs_of_pos ht, abs_of_pos (pow_pos ht _)] at hcompare
  have hK : (0 : ℝ) < K := by exact_mod_cast lt_of_lt_of_le hD hDK
  have hD' : (D : ℝ) ≤ K := by exact_mod_cast hDK
  have hexp : (2 * D : ℝ) ≤ D * α + 1 := by
    dsimp [α]
    field_simp
    nlinarith
  have hpow : t * (t ^ D) ^ α ≤ t ^ (2*D) := by
    calc
      _ = t ^ (D * α + 1) := by rw [Real.rpow_add ht, Real.rpow_mul ht.le, Real.rpow_natCast,
          Real.rpow_one, mul_comm]
      _ ≤ t ^ (2 * (D : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht ht1 hexp
      _ = _ := by norm_cast
  change c * vecNorm (F (dilate w t v)) ^ α ≤ vecNorm G'
  rw [hscale t ht, norm_smul_vec, abs_of_pos (pow_pos ht _),
    Real.mul_rpow (pow_nonneg ht.le D) (show 0 ≤ vecNorm (F v) from Real.sqrt_nonneg _)]
  apply (le_of_mul_le_mul_left · ht)
  calc
    t * (c * ((t ^ D) ^ α * vecNorm (F v) ^ α)) =
        (t * (t ^ D) ^ α) * (c * vecNorm (F v) ^ α) := by ring
    _ ≤ t ^ (2*D) * vecNorm G := mul_le_mul hpow hb (by dsimp [vecNorm]; positivity)
        (pow_nonneg ht.le _)
    _ ≤ t * vecNorm G' := hcompare

theorem three_breaks_iff {d : ℕ} (A B C : Mat d) (hr : (C * B * A).rank < d) :
    (ranks A B C).threeBreaks ↔ (ranks A B C).rankTest := by
  let t := ranks A B C
  have h₁ : t.r₁ ≤ d := Matrix.rank_le_width A
  have h₂ : t.r₂ ≤ d := Matrix.rank_le_width B
  have h₃ : t.r₃ ≤ d := Matrix.rank_le_width C
  have h₄ : t.r ≤ t.r₃₂ := Matrix.rank_mul_le_left _ _
  have h₅ : t.r ≤ t.r₂₁ := by
    change (C * B * A).rank ≤ (B * A).rank
    rw [Matrix.mul_assoc]; exact Matrix.rank_mul_le_right _ _
  have h₆ : t.r₂₁ + t.r₃₂ ≤ t.r₂ + t.r := frobenius_rank_inequality A B C
  have h₇ : t.r < d := hr
  have h₈ : t.d = d := rfl
  change t.threeBreaks ↔ t.rankTest
  unfold TripleRanks.threeBreaks TripleRanks.rankTest
  constructor
  · rintro ⟨x, y, z, h⟩
    omega
  · intro h
    let x := min (d - t.r₁ - 1) (d - t.r - 1 - (t.r₂₁ - t.r))
    let y := min (d - t.r₂ - 1) (d - t.r - 1 - (t.r₂₁ - t.r) - x)
    use x, y, d - t.r - 1 - x - y
    dsimp only [x, y]
    omega

theorem cubic_iff_rank_test {d : ℕ} (A B C : Mat d) :
    (ranks A B C).cubic ↔ (ranks A B C).rankTest := by
  let t := ranks A B C
  have e := triple_nullity_accounting A B C
  change t.m11 + t.m12 + t.m22 + (d - t.r) =
    (d - t.r₁) + (d - t.r₂) + (d - t.r₃) at e
  have hl : t.r₂₁ ≤ t.r₁ := Matrix.rank_mul_le_right _ _
  have hr : t.r₃₂ ≤ t.r₃ := Matrix.rank_mul_le_left _ _
  have hb : t.r₂ ≤ d := Matrix.rank_le_width B
  have hsₗ : t.r₁ + t.r₂ ≤ d + t.r₂₁ := by
    have H := Matrix.rank_mul_ge B A
    simpa [t, ranks, Fintype.card_fin, add_comm] using H
  have hsᵣ : t.r₂ + t.r₃ ≤ d + t.r₃₂ := by
    have H := Matrix.rank_mul_ge C B
    simpa [t, ranks, Fintype.card_fin, add_comm] using H
  have hf : t.r₂₁ + t.r₃₂ ≤ t.r₂ + t.r := frobenius_rank_inequality A B C
  have hd : t.d = d := rfl
  have H₁ : t.m11 + (t.r₁ - t.r₂₁) = d - t.r₂ := by dsimp [TripleRanks.m11]; omega
  have H₂ : t.m22 + (t.r₃ - t.r₃₂) = d - t.r₂ := by dsimp [TripleRanks.m22]; omega
  have H₃ : t.m11 + t.m12 + t.r₁ + t.r₃₂ = d + t.r := by
    dsimp [TripleRanks.m11, TripleRanks.m12]; omega
  have H₄ : t.m22 + t.m12 + t.r₃ + t.r₂₁ = d + t.r := by
    dsimp [TripleRanks.m22, TripleRanks.m12]; omega
  have hd1 : t.r₁ ≤ d := Matrix.rank_le_width A
  have hd3 : t.r₃ ≤ d := Matrix.rank_le_width C
  have hdr : t.r ≤ d := Matrix.rank_le_width (C * B * A)
  change t.cubic ↔ t.rankTest
  unfold TripleRanks.cubic TripleRanks.rankTest
  by_cases hA : t.m11 = 0 <;> by_cases hB : t.m22 = 0 <;> simp only [hA, hB, ↓reduceIte, hd] <;> omega

/-- Exactly one break is charged to the distinguished path even when consecutive intervals
on that path overlap. This yields an actual feasible set in the manuscript rank test. -/
theorem overlap_feasible {n L k d r : ℕ} (birth death : Fin n → ℕ) (path : ℕ → Fin n)
    (hk : 0 < k) (hstart : birth (path 0) = 0)
    (hinner : ∀ i, 0 < i → i < k → 0 < birth (path i))
    (hoverlap : ∀ i, i < k → birth (path (i+1)) ≤ death (path i) + 1)
    (hends : StrictMonoOn (fun i ↦ death (path i)) (Set.Iio k))
    (hL : ∀ i, i < k → death (path i) < L)
    (hcount : (Finset.univ.filter (fun j ↦ birth j = 0 ∧ death j < L)).card = d-r) :
    ∃ J : Finset ℕ, Feasible L d r (intervalNullity birth death) J ∧ J.card = k := by
  classical
  let allInput := Finset.univ.filter fun j ↦ birth j = 0 ∧ death j < L
  let others := Finset.univ.filter fun j ↦ birth j = 0 ∧ death j < L ∧ j ≠ path 0
  have hmem : path 0 ∈ allInput := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstart, hL 0 hk⟩
  change allInput.card = d-r at hcount
  have hs : others = allInput.erase (path 0) := by
    ext j
    simp only [allInput, others, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    tauto
  obtain ⟨hcard, hne, hsub, hbud⟩ :=
    overlap_rank_budget birth death path hk hstart hinner hoverlap hends hL
  refine ⟨_, ⟨hne, hsub, others.toList.map (fun j ↦ death j + 1), ?_, ?_, ?_⟩, hcard⟩
  · simp only [List.length_map, Finset.length_toList, hs, Finset.card_erase_of_mem hmem, hcount]
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    obtain ⟨_, _, hd, _⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
    exact ⟨Nat.succ_pos _, hd⟩
  · intro a b _ _
    have hcnt := others.nodup_toList.card_eq_countP (P := fun j ↦ a ≤ death j ∧ death j < b)
    rw [Finset.toList_toFinset, List.countP_eq_length_filter] at hcnt
    have hp : (fun j : ℕ ↦ decide (a < j ∧ j ≤ b)) ∘ (fun j : Fin n ↦ death j + 1) =
        fun j ↦ decide (a ≤ death j ∧ death j < b) := by
      funext j
      change decide (a < death j + 1 ∧ death j + 1 ≤ b) = _
      by_cases h : a ≤ death j ∧ death j < b
      · have h' : a < death j+1 ∧ death j+1 ≤ b := by omega
        simp only [h, h']
      · have h' : ¬(a < death j+1 ∧ death j+1 ≤ b) := by omega
        simp only [h, h', decide_false]
    rw [List.filter_map, List.length_map, hp, ← hcnt]
    exact hbud a b

private theorem rank_segment_factor {d L : ℕ} (W : Fin L → Mat d) (a b : ℕ) (i : Fin L)
    (ha : a ≤ i.val) (hb : i.val < b) :
    (product (((List.ofFn W).take b).drop a)).rank ≤ (W i).rank := by
  have hlen : i.val-a < (((List.ofFn W).take b).drop a).length := by
    simp only [List.length_drop, List.length_take, List.length_ofFn]; omega
  have hm : W i ∈ ((List.ofFn W).take b).drop a := by
    refine List.mem_iff_getElem.mpr ⟨i.val-a, hlen, ?_⟩
    simp only [List.getElem_drop, List.getElem_take, List.getElem_ofFn]
    congr 1
    exact Fin.ext (by simp only; omega)
  obtain ⟨pre, post, he⟩ := List.append_of_mem hm
  rw [he, product_split]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private theorem segment_singleton {d L : ℕ} (W : Fin L → Mat d) (i : Fin L) :
    segmentNullity W i.val (i.val+1) = d - (W i).rank := by
  have he : ((List.ofFn W).take (i.val+1)).drop i.val = [W i] := by
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_take, List.length_ofFn, List.length_cons, List.length_nil]
      omega
    · intro j hj hj'
      have h : j = 0 := by simpa using hj'
      subst j
      simp [List.getElem_drop, List.getElem_take]
  simp [segmentNullity, he, product]

/-- If some factor has the product rank, all singular layers can break on one coordinate.
This computes the finite test from the ranks of actual matrices in this regime. -/
theorem min_rank_factor_breaks {d L : ℕ} (W : Fin L → Mat d) (i₀ : Fin L)
    (hsing : (W i₀).rank < d) (hr : (W i₀).rank = (product (List.ofFn W)).rank) :
    LargestFeasible L d (product (List.ofFn W)).rank (segmentNullity W) (singularLayers W).card := by
  classical
  let r := (product (List.ofFn W)).rank
  let J := singularLayers W
  have hm {i : Fin L} (hi : (W i).rank < d) : i.val+1 ∈ J :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have h₀ : i₀.val+1 ∈ J := hm hsing
  change (W i₀).rank = r at hr
  have hr' : r < d := hr ▸ hsing
  change LargestFeasible L d r (segmentNullity W) J.card
  constructor
  · refine ⟨J, ⟨⟨_, h₀⟩, ?_, List.replicate (d-r-1) (i₀.val+1), by simp, ?_, ?_⟩, rfl⟩
    · intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩
    · intro j hj
      obtain rfl := (List.mem_replicate.mp hj).2
      exact ⟨Nat.succ_pos _, i₀.isLt⟩
    · intro a b _ _
      by_cases ht : a < i₀.val+1 ∧ i₀.val+1 ≤ b
      · have hit : (J.filter (fun j ↦ a < j ∧ j ≤ b)).Nonempty := ⟨_, Finset.mem_filter.mpr ⟨h₀, ht⟩⟩
        have hrb := rank_segment_factor W a b i₀ (by omega) (by omega)
        simp only [List.filter_replicate, decide_eq_true_eq, ht.1, ht.2, and_self, ↓reduceIte, List.length_replicate,
          cutCount, hit, segmentNullity]
        change _ ≤ (W i₀).rank at hrb
        change (W i₀).rank = r at hr
        omega
      · simp only [List.filter_replicate, decide_eq_true_eq, ht, ↓reduceIte, List.length_nil, Nat.zero_add]
        unfold cutCount
        split_ifs with hit
        · obtain ⟨j, hj⟩ := hit
          obtain ⟨hjJ, hab⟩ := Finset.mem_filter.mp hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hjJ
          have hi' := (Finset.mem_filter.mp hi).2
          have hsub := rank_segment_factor W a b i (by omega) (by omega)
          unfold segmentNullity
          omega
        · exact Nat.zero_le _
  · intro S hS
    apply Finset.card_le_card
    intro j hj
    obtain ⟨_, hs, extra, _, _, hb⟩ := hS
    obtain ⟨hj₁,hjL⟩ := Finset.mem_Icc.mp (hs hj)
    let i : Fin L := ⟨j-1, by omega⟩
    have hi : i.val + 1 = j := Nat.sub_add_cancel hj₁
    have hit : (S.filter (fun t ↦ i.val < t ∧ t ≤ i.val+1)).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨hj, by omega⟩⟩
    have hb' := hb i.val (i.val+1) (by omega) (by omega)
    rw [segment_singleton] at hb'
    simp only [cutCount, hit, ↓reduceIte] at hb'
    rw [← hi]
    exact hm (by omega)

/-- Every nonzero point inside a sphere lies on a positive weighted dilation of the sphere. -/
theorem weighted_sphere_representation {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 1 ≤ w i)
    (x : Fin n → ℝ) (ρ : ℝ) (hx : 0 < vecNorm x) (hρ : vecNorm x ≤ ρ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ v : Fin n → ℝ, vecNorm v = ρ ∧ dilate w t v = x := by
  let B := ρ / vecNorm x
  have hB : 1 ≤ B := (one_le_div hx).mpr hρ
  let f (s : ℝ) := vecNorm (dilate w s x)
  have hcont : Continuous f := by unfold f vecNorm dilate; fun_prop
  have h1 : f 1 = vecNorm x := by simp [f, dilate, vecNorm]
  have hg : vecNorm (B • x) ≤ f B := by
    apply vecNorm_le_abs
    intro i
    simp only [dilate, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (zero_le_one.trans hB), abs_of_nonneg (pow_nonneg (zero_le_one.trans hB) _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa using pow_le_pow_right₀ hB (hw i)
  have htop : ρ ≤ f B := by
    rw [norm_smul_vec, abs_of_nonneg (zero_le_one.trans hB), show B * vecNorm x = ρ from
      div_mul_cancel₀ ρ hx.ne'] at hg
    exact hg
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hB hcont.continuousOn ⟨h1 ▸ hρ, htop⟩
  have hp : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
  refine ⟨s⁻¹, inv_pos.mpr hp, inv_le_one_of_one_le₀ hs.1, dilate w s x, he, ?_⟩
  funext i
  simp [dilate, hp.ne']

/-- A uniform relative-error adjoint bound on a sphere extends, with the same constants,
to every point of its punctured ball. Both the covector and the point are rescaled. -/
theorem weighted_ball_bound {n m D K : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hD : 0 < D) (hDK : D ≤ K) (hw : ∀ i, 1 ≤ w i)
    (hF : ∀ x i j, DifferentiableAt ℝ (fun h : ℝ ↦ F (Function.update x i (x i + h)) j) 0)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (ρ c η : ℝ) (hc : 0 ≤ c)
    (hsphere : ∀ v z, vecNorm v = ρ → vecNorm (z - F v) ≤ η * vecNorm (F v) →
      c * vecNorm (F v) ^ (2 - 1 / (K : ℝ)) ≤ vecNorm (jacAdj F v z))
    (x : Fin n → ℝ) (Z : Fin m → ℝ) (hx : 0 < vecNorm x) (hρ : vecNorm x ≤ ρ)
    (hZ : vecNorm (Z - F x) ≤ η * vecNorm (F x)) :
    c * vecNorm (F x) ^ (2 - 1 / (K : ℝ)) ≤ vecNorm (jacAdj F x Z) := by
  obtain ⟨t, ht, ht1, v, hv, rfl⟩ := weighted_sphere_representation w hw x ρ hx hρ
  let z := (t ^ D)⁻¹ • Z
  have htD := pow_pos ht D
  have hz : t ^ D • z = Z := by simp [z, smul_smul, htD.ne']
  have hd : vecNorm (z - F v) ≤ η * vecNorm (F v) := by
    rw [← hz, hscale t ht, ← smul_sub, norm_smul_vec, norm_smul_vec, abs_of_pos htD,
      mul_left_comm] at hZ
    exact le_of_mul_le_mul_left hZ htD
  simpa only [hz] using weighted_ray_bound w F hD hDK hw hF hscale c hc v z (hsphere v z hv hd) t ht ht1

theorem finiteBudget_iff (L d r : ℕ) (nullity : ℕ → ℕ → ℕ) (J : Finset ℕ) :
    finiteBudget L d r nullity J ↔ Feasible L d r nullity J := by
  constructor
  · rintro ⟨hne, hJ, v, hv⟩
    refine ⟨hne, hJ, List.ofFn (fun i ↦ (v i).val+1), List.length_ofFn, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      exact ⟨Nat.succ_pos _, (v i).isLt⟩
    · intro a b hab hb
      exact hv ⟨a, by omega⟩ ⟨b, by omega⟩ hab
  · rintro ⟨hne, hJ, extra, hlen, hall, hbud⟩
    let atIndex (i : Fin (d-r-1)) := extra[i.val]'(by omega)
    have hi (i : Fin (d-r-1)) : 1 ≤ atIndex i ∧ atIndex i ≤ L :=
      hall _ (List.getElem_mem (by omega))
    let v (i : Fin (d-r-1)) : Fin L := ⟨atIndex i-1, by have := hi i; omega⟩
    have he : List.ofFn (fun i ↦ (v i).val+1) = extra := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h₁ h₂
        rw [List.getElem_ofFn]
        exact Nat.sub_add_cancel (hi _).1
    refine ⟨hne, hJ, v, ?_⟩
    intro a b hab
    rw [he]
    exact hbud a.val b.val hab (by omega)

theorem feasibleMaximum_spec (L d r : ℕ) (nullity : ℕ → ℕ → ℕ)
    (h : ∃ J, Feasible L d r nullity J) :
    LargestFeasible L d r nullity (feasibleMaximum L d r nullity) := by
  classical
  let good := (Finset.Icc 1 L).powerset.filter (finiteBudget L d r nullity)
  let sizes := good.image Finset.card
  have hg (J : Finset ℕ) : J ∈ good ↔ Feasible L d r nullity J := by
    constructor
    · intro hj
      exact (finiteBudget_iff L d r nullity J).mp (Finset.mem_filter.mp hj).2
    · intro hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hj.2.1, (finiteBudget_iff L d r nullity J).mpr hj⟩
  obtain ⟨J₀, hj₀⟩ := h
  have hne : sizes.Nonempty := ⟨J₀.card, Finset.mem_image_of_mem _ ((hg J₀).mpr hj₀)⟩
  have hmax : feasibleMaximum L d r nullity = sizes.max' hne := by
    show sizes.max.getD 0 = _
    rw [← Finset.coe_max' hne]
    rfl
  rw [hmax]
  constructor
  · obtain ⟨J, hj, he⟩ := Finset.mem_image.mp (sizes.max'_mem hne)
    exact ⟨J, (hg J).mp hj, he⟩
  · intro J hj
    exact sizes.le_max' _ (Finset.mem_image_of_mem _ ((hg J).mpr hj))

private theorem prefix_segment_nullity {d L : ℕ} (W : Fin L → Mat d) (a b : ℕ) (hab : a ≤ b) :
    segmentNullity W 0 a ≤ segmentNullity W 0 b ∧
      segmentNullity W 0 b ≤ segmentNullity W 0 a + segmentNullity W a b := by
  let xs := List.ofFn W
  let A := product (xs.take a)
  let B := product ((xs.take b).drop a)
  have hs := List.take_append_drop a (xs.take b)
  rw [List.take_take, Nat.min_eq_left hab] at hs
  have he : product (xs.take b) = B * A := by rw [← hs]; simp [A, B, product]
  have h₁ := Matrix.rank_mul_le_right B A
  have h₂ := Matrix.rank_mul_ge B A
  have hA := Matrix.rank_le_width A
  have hB := Matrix.rank_le_width B
  simp only [Fintype.card_fin] at h₂
  simp only [segmentNullity, List.drop_zero]
  change d - A.rank ≤ d - (product (xs.take b)).rank ∧
    d - (product (xs.take b)).rank ≤ d - A.rank + (d-B.rank)
  rw [he]
  omega

/-- First crossing of each prefix nullity level assigns one death to an actual matrix
layer. Sylvester's rank inequality bounds how many can fall in any one segment. -/
theorem exists_feasible_matrix {d L : ℕ} (W : Fin L → Mat d)
    (hr : (product (List.ofFn W)).rank < d) :
    ∃ J, Feasible L d (product (List.ofFn W)).rank (segmentNullity W) J := by
  classical
  let r := (product (List.ofFn W)).rank
  let N (j : ℕ) := segmentNullity W 0 j
  have hN₀ : N 0 = 0 := by simp [N, segmentNullity, product, Matrix.rank_one]
  have htake : (List.ofFn W).take L = List.ofFn W := List.take_of_length_le (by simp)
  have hNL : N L = d-r := by simp [N, r, segmentNullity, htake]
  have hcross (i : Fin (d-r)) : ∃ j, i.val < N j := ⟨L, by rw [hNL]; exact i.isLt⟩
  let cut (i : Fin (d-r)) := Nat.find (hcross i)
  have hcut (i : Fin (d-r)) : i.val < N (cut i) := Nat.find_spec (hcross i)
  have hlow (i : Fin (d-r)) : 1 ≤ cut i := by
    have h := hcut i
    by_contra! hn
    have he : cut i = 0 := by omega
    rw [he, hN₀] at h
    omega
  have hupp (i : Fin (d-r)) : cut i ≤ L := Nat.find_min' (hcross i) (by rw [hNL]; exact i.isLt)
  let i₀ : Fin (d-r) := ⟨0, by dsimp [r]; omega⟩
  let S := (Finset.univ : Finset (Fin (d-r))).erase i₀
  refine ⟨{cut i₀}, ⟨⟨cut i₀, Finset.mem_singleton_self _⟩, ?_, S.toList.map cut, ?_, ?_, ?_⟩⟩
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hlow _, hupp _⟩)
  · simp [S, r]
  · rintro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact ⟨hlow _, hupp _⟩
  · intro a b hab _
    let hit (i : Fin (d-r)) := a < cut i ∧ cut i ≤ b
    let T := Finset.univ.filter hit
    have hcap : T.image Fin.val ⊆ Finset.Ico (N a) (N b) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hl, hu⟩ := (Finset.mem_filter.mp hi).2
      have h₁ := Nat.find_min (hcross i) hl
      have h₂ : N (cut i) ≤ N b := (prefix_segment_nullity W _ _ hu).1
      exact Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt h₁, lt_of_lt_of_le (hcut i) h₂⟩
    have hbound : T.card ≤ segmentNullity W a b := by
      have hcard := Finset.card_le_card hcap
      rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hcard
      have hNb : N b ≤ N a + segmentNullity W a b := (prefix_segment_nullity W _ _ hab.le).2
      omega
    have hlen : ((S.toList.map cut).filter (fun j ↦ decide (a < j ∧ j ≤ b))).length =
        (S.filter hit).card := by
      have he := S.nodup_toList.card_eq_countP (P := hit)
      rw [Finset.toList_toFinset, List.countP_eq_length_filter] at he
      rw [List.filter_map, List.length_map, he]
      rfl
    rw [hlen, show S.filter hit = T.erase i₀ from Finset.filter_erase _ _ _]
    by_cases h₀ : hit i₀
    · have hm : i₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩
      have hsz := Finset.card_pos.mpr (show T.Nonempty from ⟨i₀, hm⟩)
      have hpos : (({cut i₀} : Finset ℕ).filter (fun j ↦ a < j ∧ j ≤ b)).Nonempty :=
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h₀⟩⟩
      rw [Finset.card_erase_of_mem hm]
      simp only [cutCount, hpos, ↓reduceIte]
      omega
    · have hm : i₀ ∉ T := fun hi ↦ h₀ (Finset.mem_filter.mp hi).2
      have hno : ¬(({cut i₀} : Finset ℕ).filter (fun j ↦ a < j ∧ j ≤ b)).Nonempty := by
        rintro ⟨j, hj⟩
        obtain ⟨hm', hh'⟩ := Finset.mem_filter.mp hj
        obtain rfl := Finset.mem_singleton.mp hm'
        exact h₀ hh'
      simpa only [Finset.erase_eq_of_notMem hm, cutCount, hno, ↓reduceIte, Nat.add_zero] using hbound

/-- End-to-end correctness and positivity of the finite computation on the consecutive
product nullities of every matrix tuple with singular product. -/
theorem matrix_maximum_spec {d L : ℕ} (W : Fin L → Mat d) (hr : (product (List.ofFn W)).rank < d) :
    let K := feasibleMaximum L d (product (List.ofFn W)).rank (segmentNullity W)
    0 < K ∧ LargestFeasible L d (product (List.ofFn W)).rank (segmentNullity W) K := by
  have h := feasibleMaximum_spec _ _ _ _ (exists_feasible_matrix W hr)
  obtain ⟨J, hj, he⟩ := h.1
  exact ⟨he ▸ Finset.card_pos.mpr hj.1, h⟩

/-- The four projections in Section 5 kill coordinates 1, 2, 2 and 3. -/
theorem four_projection_breaks :
    feasibleMaximum 4 4 1 (fun a b ↦ ((([1, 2, 2, 3] : List ℕ).take b).drop a).eraseDups.length) = 2 := by
  decide

private theorem coordinate_line {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ Function.update x i (x i+t)) (Pi.single i 1) 0 := by
  apply hasDerivAt_pi.mpr
  intro l
  by_cases he : l = i
  · subst l
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
  · simpa only [Function.update_of_ne he, Pi.single_apply, he, ↓reduceIte] using
      (hasDerivAt_const (0 : ℝ) (x l))

private theorem coordinate_jacobian {n : ℕ} (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (h : DifferentiableAt ℝ G x) (i : Fin n) :
    deriv (fun t ↦ G (Function.update x i (x i+t))) 0 = fderiv ℝ G x (Pi.single i 1) := by
  have hh := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (coordinate_line x i) (by simp)
  exact hh.deriv

/-- Euler's identity for weighted homogeneity in the same coordinate Jacobian used in
the sphere-to-ball theorem. The covector is arbitrary. -/
theorem weighted_euler {n m D : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (x : Fin n → ℝ) (z : Fin m → ℝ) (hF : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) x) :
    (∑ i, ((w i : ℝ) * x i) * jacAdj F x z i) = (D : ℝ) * ∑ j, F x j * z j := by
  let v := fun i ↦ (w i : ℝ) * x i
  have hd : HasDerivAt (fun t ↦ dilate w t x) v 1 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [v, dilate] using (hasDerivAt_pow (w i) (1 : ℝ)).mul_const (x i)
  have h1 : x = dilate w 1 x := by funext i; simp [dilate]
  have hv : v = ∑ i, (v i) • Pi.single i (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hy j : ∑ i, v i * deriv (fun t ↦ F (Function.update x i (x i+t)) j) 0 = (D : ℝ) * F x j := by
    let G := fun y ↦ F y j
    have he := (hF j).hasFDerivAt.comp_hasDerivAt_of_eq 1 hd h1
    have hpow : HasDerivAt (fun t : ℝ ↦ F (dilate w t x) j) ((D : ℝ) * F x j) 1 := by
      apply HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ ↦ t ^ D * F x j)
      · simpa using (hasDerivAt_pow D (1 : ℝ)).mul_const (F x j)
      · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
        simp [hscale t ht x]
    have heq : fderiv ℝ G x v = (D : ℝ) * F x j := he.unique hpow
    rw [hv, map_sum] at heq
    simp only [map_smul, smul_eq_mul] at heq
    calc
      _ = ∑ i, v i * fderiv ℝ G x (Pi.single i 1) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [coordinate_jacobian G x (hF j) i]
      _ = _ := heq
  change (∑ i, v i * jacAdj F x z i) = _
  simp only [jacAdj, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, hy j]

/-- At any point where the weighted-homogeneous residual is nonzero, Euler's identity
controls the Jacobian adjoint against every half-relative perturbation of the residual. -/
theorem weighted_euler_bound {n m D : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (x : Fin n → ℝ) (z : Fin m → ℝ) (hF : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) x)
    (hz : vecNorm (z - F x) ≤ (1/2) * vecNorm (F x)) :
    ((D : ℝ)/2) * vecNorm (F x)^2 ≤
      vecNorm (fun i ↦ (w i : ℝ) * x i) * vecNorm (jacAdj F x z) := by
  let y := F x
  have he : (∑ j, y j^2) - (∑ j, y j * z j) = ∑ j, -(z j - y j) * y j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc : (∑ j, -(z j-y j) * y j) ≤ vecNorm (z-y) * vecNorm y := by
    simpa only [vecNorm, Pi.sub_apply, even_two.neg_pow] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ -(z j - y j)) y
  have hsq : vecNorm y ^ 2 = ∑ j, y j ^ 2 := Real.sq_sqrt (by positivity)
  have hy : (1/2) * vecNorm y ^ 2 ≤ ∑ j, y j * z j := by
    have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ vecNorm y from Real.sqrt_nonneg _)
    change vecNorm (z-y) * vecNorm y ≤ (1/2) * vecNorm y * vecNorm y at hh
    rw [← he, ← hsq] at hc
    nlinarith
  have h := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ D)
  calc
    _ = (D : ℝ) * ((1/2) * vecNorm y ^ 2) := by dsimp [y]; ring
    _ ≤ _ := h
    _ = _ := (weighted_euler w F hscale x z hF).symm
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ (w i : ℝ) * x i) (jacAdj F x z)

private theorem vecNorm_continuous {n : ℕ} : Continuous (vecNorm (n := n)) := by
  unfold vecNorm
  fun_prop

private theorem compact_vec_sphere {n : ℕ} (ρ : ℝ) : IsCompact {x : Fin n → ℝ | vecNorm x = ρ} := by
  apply (isCompact_univ_pi (s := fun _ : Fin n ↦ Set.Icc (-ρ) ρ) fun _ ↦ isCompact_Icc).of_isClosed_subset
  · exact isClosed_eq vecNorm_continuous continuous_const
  · intro x hx i _
    have h : |x i| ≤ vecNorm x := by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs, Real.sq_sqrt (by positivity)]
      exact Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact abs_le.mp (h.trans_eq hx)

/-- Local adjoint estimates have uniform constants on a compact set. Both the size of
the constant and the tolerance of the relative perturbation may vary pointwise. -/
theorem uniform_adjoint_on_compact {n m : ℕ} (F : (Fin n → ℝ) → Fin m → ℝ) (α : ℝ)
    (S : Set (Fin n → ℝ)) (hs : IsCompact S) (h : ∀ x ∈ S, LocalAdjoint F α x) :
    ∃ c > (0 : ℝ), ∃ η > (0 : ℝ), ∀ x ∈ S, ∀ z, vecNorm (z-F x) ≤ η * vecNorm (F x) →
      c * vecNorm (F x)^α ≤ vecNorm (jacAdj F x z) := by
  classical
  have hh (x : S) := h x x.property
  choose c hc η hη ev using hh
  have hb (x : S) := Metric.eventually_nhds_iff.mp (ev x)
  choose δ hδ hgood using hb
  have hcover : S ⊆ ⋃ x : S, Metric.ball x.val (δ x) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩, Metric.mem_ball_self (hδ _)⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover _ (fun _ ↦ Metric.isOpen_ball) hcover
  have lower (f : S → ℝ) (hf : ∀ x, 0 < f x) : ∃ a > (0:ℝ), ∀ x ∈ t, a ≤ f x := by
    let vals := insert (1 : ℝ) (t.image f)
    have hn : vals.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    refine ⟨vals.min' hn, ?_, fun x hx ↦ vals.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hx))⟩
    have hh' := Finset.mem_insert.mp (vals.min'_mem hn)
    rcases hh' with he | he
    · rw [he]; norm_num
    · obtain ⟨x, _, he⟩ := Finset.mem_image.mp he
      exact he ▸ hf x
  obtain ⟨c', hc', hcT⟩ := lower c hc
  obtain ⟨η', hη', hηT⟩ := lower η hη
  refine ⟨c', hc', η', hη', ?_⟩
  intro x hx z hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hiT, hin⟩ := Set.mem_iUnion.mp hi
  have hηle := mul_le_mul_of_nonneg_right (hηT i hiT) (show 0 ≤ vecNorm (F x) from Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_right (hcT i hiT) (Real.rpow_nonneg (Real.sqrt_nonneg _) α)).trans
    (hgood i (Metric.mem_ball.mp hin) z (hz.trans hηle))

private theorem nonzero_local_adjoint {n m D : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hD : 0 < D) (hF : ∀ x j, DifferentiableAt ℝ (fun y ↦ F y j) x)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (α : ℝ) (x : Fin n → ℝ) (hx : 0 < vecNorm (F x)) : LocalAdjoint F α x := by
  let N (y : Fin n → ℝ) := vecNorm (F y)
  let A (y : Fin n → ℝ) := vecNorm (fun i ↦ (w i : ℝ) * y i)
  let q (y : Fin n → ℝ) := (((D:ℝ)/2) * (N y)^2) / ((1+A y) * (1+(N y)^α))
  have hN (y) : 0 ≤ N y := Real.sqrt_nonneg _
  have hA (y) : 0 ≤ A y := Real.sqrt_nonneg _
  have hF' : Continuous F := continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun y ↦ (hF y j).continuousAt
  have hcN : Continuous N := vecNorm_continuous.comp hF'
  have hcA : Continuous A := by unfold A; apply vecNorm_continuous.comp; fun_prop
  have hq0 : 0 < q x := by dsimp only [q]; have : 0 < N x := hx; positivity [hA x]
  have hqc : ContinuousAt q x := by
    apply ContinuousAt.div
    · exact continuousAt_const.mul (hcN.continuousAt.pow 2)
    · exact (continuousAt_const.add hcA.continuousAt).mul
        (continuousAt_const.add (hcN.continuousAt.rpow_const (Or.inl hx.ne')))
    · have := hA x; have := Real.rpow_nonneg (hN x) α; positivity
  let c := q x / 2
  have hc : 0 < c := half_pos hq0
  refine ⟨c, hc, 1/2, by norm_num, ?_⟩
  filter_upwards [hqc (lt_mem_nhds (show c < q x from half_lt_self hq0))] with y hy
  intro z hz
  have hα := Real.rpow_nonneg (hN y) α
  have hden : 0 < (1+A y) * (1+(N y)^α) := by have := hA y; positivity
  have hh := (le_div_iff₀ hden).mp (show c ≤ q y from le_of_lt hy)
  have he := weighted_euler_bound w F hscale y z (hF y) hz
  have he' : ((D:ℝ)/2) * (N y)^2 ≤ (1+A y) * vecNorm (jacAdj F y z) :=
    he.trans (mul_le_mul_of_nonneg_right (by linarith : A y ≤ 1+A y) (Real.sqrt_nonneg _))
  apply le_of_mul_le_mul_left (a := 1+A y)
  · calc
      (1+A y) * (c * (N y)^α) ≤ c * ((1+A y) * (1+(N y)^α)) := by
        have hh' : 0 ≤ c * (1+A y) := mul_nonneg hc.le (by have := hA y; linarith)
        nlinarith
      _ ≤ _ := hh.trans he'
  · have := hA y; linarith

/-- The analytic induction step on a transverse subspace. Local estimates at its zeros
on a single sphere imply the estimate throughout the enclosed punctured ball. -/
theorem weighted_reduction_to_zeros {n m D K : ℕ} (w : Fin n → ℕ) (F : (Fin n → ℝ) → Fin m → ℝ)
    (hD : 0 < D) (hDK : D ≤ K) (hw : ∀ i, 1 ≤ w i)
    (hF : ∀ x j, DifferentiableAt ℝ (fun y ↦ F y j) x)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x, F (dilate w t x) = t ^ D • F x)
    (ρ : ℝ) (hzero : ∀ x, vecNorm x = ρ → vecNorm (F x) = 0 → LocalAdjoint F (2-1/(K:ℝ)) x) :
    ∃ c > (0:ℝ), ∃ η > (0:ℝ), ∀ x z, 0 < vecNorm x → vecNorm x ≤ ρ →
      vecNorm (z-F x) ≤ η * vecNorm (F x) → c * vecNorm (F x)^(2-1/(K:ℝ)) ≤ vecNorm (jacAdj F x z) := by
  have hloc (x : Fin n → ℝ) (hx : vecNorm x = ρ) : LocalAdjoint F (2-1/(K:ℝ)) x := by
    rcases (Real.sqrt_nonneg (∑ j, F x j ^ 2)).lt_or_eq with hp|he
    · exact nonzero_local_adjoint w F hD hF hscale _ x hp
    · exact hzero x hx he.symm
  obtain ⟨c, hc, η, hη, hs⟩ := uniform_adjoint_on_compact F _ _ (compact_vec_sphere (n := n) ρ) hloc
  have hpartial (x : Fin n → ℝ) (i : Fin n) (j : Fin m) :
      DifferentiableAt ℝ (fun t ↦ F (Function.update x i (x i+t)) j) 0 := by
    have hh := (coordinate_line x i).differentiableAt
    have hG := hF (Function.update x i (x i+(0:ℝ))) j
    exact hG.comp 0 hh
  exact ⟨c, hc, η, hη, fun x z hx hr hz ↦ weighted_ball_bound w F hD hDK hw hpartial hscale ρ c η hc.le
    (fun v z hv ↦ hs v hv z) x z hx hr hz⟩

end FactorizationExponents
