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

end FactorizationExponents
