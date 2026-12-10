import Mathlib

open Matrix
open scoped ComplexOrder

/-- Density matrix: positive semidefinite with unit trace. -/
def IsDensity {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Separable state on `ℂ^dA ⊗ ℂ^dB`: a finite convex combination of product
density matrices `∑ w_j α_j ⊗ β_j` (note.tex, proof of the sharp theorem). -/
def IsSepState (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ) (α : Fin m → Matrix (Fin dA) (Fin dA) ℂ)
    (β : Fin m → Matrix (Fin dB) (Fin dB) ℂ),
    (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, IsDensity (α j)) ∧ (∀ j, IsDensity (β j)) ∧
    ρ = ∑ j, (w j : ℂ) • Matrix.kroneckerMap (· * ·) (α j) (β j)

/-- Hilbert–Schmidt orthonormal Hermitian basis `{A_i}` of `d × d` matrices:
`tr(A_i A_k) = δ_ik` (note.tex, Section 1). `d*d` orthonormal elements form a basis. -/
def IsHSONB (d : ℕ) (A : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i, (A i).IsHermitian) ∧ ∀ i k, (A i * A k).trace = if i = k then 1 else 0

/-- Correlation matrix `C_ij = tr(ρ (A_i ⊗ B_j))` (real since all factors are Hermitian). -/
noncomputable def corrMatrix (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (A : Fin (dA * dA) → Matrix (Fin dA) (Fin dA) ℂ)
    (B : Fin (dB * dB) → Matrix (Fin dB) (Fin dB) ℂ) :
    Matrix (Fin (dA * dA)) (Fin (dB * dB)) ℝ :=
  Matrix.of fun i j => (ρ * Matrix.kroneckerMap (· * ·) (A i) (B j)).trace.re

/-- `h`-th compound matrix `C_h(C)`: increasing-order `h × h` minors. -/
noncomputable def compound {m n : ℕ} (h : ℕ) (C : Matrix (Fin m) (Fin n) ℝ) :
    Matrix {S : Finset (Fin m) // S.card = h} {T : Finset (Fin n) // T.card = h} ℝ :=
  Matrix.of fun S T =>
    Matrix.det (Matrix.of fun i j : Fin h =>
      C (S.1.orderEmbOfFin S.2 i) (T.1.orderEmbOfFin T.2 j))

/-- Schatten `p`-norm, `1 ≤ p ≤ ∞`, via singular values `√(eig(Nᴴ N))`;
`p = ⊤` is the operator norm (largest singular value). -/
noncomputable def schattenNorm {r c : Type} [Fintype r] [Fintype c] [DecidableEq c]
    (N : Matrix r c ℝ) (p : ENNReal) : ℝ :=
  let σ : c → ℝ := fun i => Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self N).eigenvalues i)
  if p = ⊤ then ⨆ i, σ i else (∑ i, σ i ^ p.toReal) ^ (1 / p.toReal)

/-- Correlation minor norm `𝓜_{h,p}(ρ) = ‖C_h(C)‖_p`. -/
noncomputable def CM (dA dB h : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (A : Fin (dA * dA) → Matrix (Fin dA) (Fin dA) ℂ)
    (B : Fin (dB * dB) → Matrix (Fin dB) (Fin dB) ℂ) (p : ENNReal) : ℝ :=
  schattenNorm (compound h (corrMatrix dA dB ρ A B)) p

/-- Partial traces (reduced density matrices). -/
def ptraceA {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun i i' => ∑ b, ρ (i, b) (i', b)

def ptraceB {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin dB) (Fin dB) ℂ :=
  Matrix.of fun b b' => ∑ a, ρ (a, b) (a, b')

/-- Filter normal form: both reduced density matrices are maximally mixed. -/
def IsFNF (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  ptraceA ρ = ((dA : ℂ)⁻¹) • (1 : Matrix (Fin dA) (Fin dA) ℂ) ∧
  ptraceB ρ = ((dB : ℂ)⁻¹) • (1 : Matrix (Fin dB) (Fin dB) ℂ)

/-- Diagonal matrix unit `E_jj` on `ℂ^d` (zero if `j ≥ d`). -/
def Ediag (d j : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => if a = b ∧ (a : ℕ) = j then 1 else 0

/-- Qubit projectors `P_0, P_1, P_2` of Section 2. -/
noncomputable def Pq : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 0], (1 / 5 : ℂ) • !![1, 2; 2, 4], (1 / 5 : ℂ) • !![1, -2; -2, 4]]

/-- `ρ_t = (1-t)/3 ∑_{j=0}^2 P_j ⊗ E_jj + (t/8) I_8`, Eq. (state). -/
noncomputable def rhoT (t : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  ((1 - (t : ℂ)) / 3) • ∑ j : Fin 3, Matrix.kroneckerMap (· * ·) (Pq j) (Ediag 4 j) +
    ((t : ℂ) / 8) • (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)

def wishpool_target_prop : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 200 →
    IsSepState 2 4 (rhoT t) ∧ (0 < t → (rhoT t).PosDef) ∧ ¬ IsFNF 2 4 (rhoT t) ∧
    ∀ A B, IsHSONB 2 A → IsHSONB 4 B →
      CM 2 4 3 (rhoT t) A B ⊤ > 3 / (64 * Real.sqrt 2) ∧
      (∀ p : ENNReal, 1 ≤ p → CM 2 4 3 (rhoT t) A B p = CM 2 4 3 (rhoT t) A B ⊤) ∧
      (∀ p : ENNReal, 1 ≤ p → CM 2 4 4 (rhoT t) A B p = 0)
