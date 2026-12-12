import Target

open Matrix Finset
open scoped ComplexOrder Kronecker

abbrev WpSet (m k : ℕ) := {S : Finset (Fin m) // S.card = k}

def wpRows {m k : ℕ} (S : WpSet m k) : Fin k ↪o Fin m :=
  S.val.orderEmbOfFin S.property

def wpTuple {m k : ℕ} (u : WpSet m k × Equiv.Perm (Fin k)) : Fin k → Fin m :=
  wpRows u.1 ∘ u.2

lemma wpTuple_image {m k : ℕ} (S : WpSet m k) (p : Equiv.Perm (Fin k)) :
    univ.image (wpTuple (S, p)) = S.val := by
  change univ.image (wpRows S ∘ p) = S.val
  rw [← image_image, image_univ_equiv]
  exact S.val.image_orderEmbOfFin_univ S.property

lemma wpTuple_inj {m k : ℕ} : Function.Injective (@wpTuple m k) := by
  rintro ⟨S,p⟩ ⟨T,q⟩ h
  have e : S = T := Subtype.ext (by rw [← wpTuple_image S p, h, wpTuple_image])
  subst T
  have : p = q := Equiv.ext fun i => (wpRows S).injective (congrFun h i)
  exact congrArg (Prod.mk S) this

lemma wpTuple_surj {m k : ℕ} (f : Fin k → Fin m) (hf : Function.Injective f) :
    ∃ u : WpSet m k × Equiv.Perm (Fin k), wpTuple u = f := by
  let S : WpSet m k := ⟨univ.image f, by rw [card_image_of_injective _ hf, card_univ,
    Fintype.card_fin]⟩
  let e := S.val.orderIsoOfFin S.property
  let g : Fin k → S.val := fun i => ⟨f i, mem_image_of_mem f (mem_univ i)⟩
  have hg : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  let p := Equiv.ofBijective (e.symm ∘ g)
    (Finite.injective_iff_bijective.mp (e.symm.injective.comp hg))
  refine ⟨(S,p), funext fun i => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g i))

noncomputable def wpMinor {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ)
    (S : WpSet m k) : ℝ := (U.submatrix (wpRows S) id).det

noncomputable def wpTerm {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ)
    (f : Fin k → Fin m) : ℝ := (U.submatrix f id).det * ∏ i, U (f i) i

lemma wpGram_expand {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ) :
    (Uᵀ * U).det = ∑ f : Fin k → Fin m, wpTerm U f := by
  have h (f : Fin k → Fin m) : (U.submatrix f id).det = (U.submatrix f id)ᵀ.det :=
    (det_transpose _).symm
  simp only [wpTerm, h, det_apply', mul_apply, transpose_apply, prod_univ_sum, mul_sum,
    Fintype.piFinset_univ, submatrix_apply, id_eq, sum_mul, prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

lemma wpGram_group {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ) (S : WpSet m k) :
    ∑ p : Equiv.Perm (Fin k), wpTerm U (wpTuple (S,p)) = (wpMinor U S)^2 := by
  let M := U.submatrix (wpRows S) id
  change ∑ p : Equiv.Perm (Fin k), (M.submatrix p id).det * (∏ i, M (p i) i)
    = M.det ^ 2
  rw [sq]
  simp_rw [det_permute]
  rw [show M.det * M.det =
    M.det * (∑ p : Equiv.Perm (Fin k), (Equiv.Perm.sign p : ℤ) * ∏ i, M (p i) i) from
      congrArg (M.det * ·) (det_apply' M)]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun p _ => by ring

-- Cauchy–Binet in the row order used by compound. Repeated rows contribute zero.
lemma wpGram {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ) :
    (Uᵀ * U).det = ∑ S, (wpMinor U S)^2 := by
  classical
  rw [wpGram_expand]
  calc
    _ = ∑ f : Fin k → Fin m with Function.Injective f, wpTerm U f := by
      refine (sum_subset (filter_subset _ _) fun f _ h => ?_).symm
      have hf : ¬ Function.Injective f := fun hinj => h (mem_filter.mpr ⟨mem_univ _, hinj⟩)
      unfold Function.Injective at hf
      push Not at hf
      obtain ⟨i,j,he,hne⟩ := hf
      have hz : (U.submatrix f id).det = 0 :=
        det_zero_of_row_eq hne (funext fun l => by simp [he])
      simp [wpTerm, hz]
    _ = ∑ u : WpSet m k × Equiv.Perm (Fin k), wpTerm U (wpTuple u) := by
      symm
      refine sum_bij (fun u _ => wpTuple u) (fun u _ => mem_filter.mpr
        ⟨mem_univ _, (wpRows u.1).injective.comp u.2.injective⟩)
        (fun _ _ _ _ h => wpTuple_inj h) ?_ (fun _ _ => rfl)
      intro f hf
      obtain ⟨u,hu⟩ := wpTuple_surj f (mem_filter.mp hf).2
      exact ⟨u,mem_univ _,hu⟩
    _ = _ := by rw [Fintype.sum_prod_type]; exact sum_congr rfl fun S _ => wpGram_group U S

lemma wpSubprod {m n k h : ℕ} (U : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (S : WpSet m h) (T : WpSet n h) :
    compound h (U * Vᵀ) S T =
    (U.submatrix (wpRows S) id * (V.submatrix (wpRows T) id)ᵀ).det := by
  rfl

lemma wpTopCompound {m n k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) :
    compound k (U * Vᵀ) = vecMulVec (wpMinor U) (wpMinor V) := by
  ext S T
  rw [wpSubprod, det_mul, det_transpose]
  rfl

lemma wpFourth {m n : ℕ} (U : Matrix (Fin m) (Fin 3) ℝ)
    (V : Matrix (Fin n) (Fin 3) ℝ) : compound 4 (U * Vᵀ) = 0 := by
  ext S T
  rw [wpSubprod, Matrix.zero_apply]
  by_contra h
  have e := rank_of_det_ne_zero h
  have b := (rank_mul_le_left (U.submatrix (wpRows S) id)
    (V.submatrix (wpRows T) id)ᵀ).trans (rank_le_card_width _)
  rw [e] at b
  norm_num at b

-- At most one eigenvalue can carry the entire trace, including when N is zero.
lemma wpSpectral {r c : Type} [Fintype r] [Fintype c] [DecidableEq c] [Nonempty c]
    (N : Matrix r c ℝ) (hn : N.rank ≤ 1) (p : ENNReal) (hp : 1 ≤ p) :
    schattenNorm N p = Real.sqrt (Nᴴ * N).trace := by
  classical
  let h := isHermitian_conjTranspose_mul_self N
  have hr := (rank_mul_le_right Nᴴ N).trans hn
  rw [h.rank_eq_card_non_zero_eigs] at hr
  have hs := Fintype.card_le_one_iff_subsingleton.mp hr
  obtain ⟨i,hi⟩ : ∃ i, ∀ j, j ≠ i → h.eigenvalues j = 0 := by
    by_cases he : ∃ i, h.eigenvalues i ≠ 0
    · obtain ⟨i,hi⟩ := he
      refine ⟨i, fun j hj => Classical.byContradiction fun h' => hj ?_⟩
      exact congrArg Subtype.val (hs.elim ⟨j,h'⟩ ⟨i,hi⟩)
    · push Not at he
      exact ⟨Classical.arbitrary c, fun j _ => he j⟩
  have ht : (Nᴴ * N).trace = h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues, Finset.sum_eq_single_of_mem i (mem_univ _)]
    · rfl
    · intro j _ hj
      exact hi j hj
  rw [ht]
  change (if p = ⊤ then (⨆ j, Real.sqrt (h.eigenvalues j)) else
    (∑ j, Real.sqrt (h.eigenvalues j) ^ p.toReal) ^ (1 / p.toReal)) = _
  split_ifs with htop
  · apply le_antisymm
    · refine ciSup_le fun j => ?_
      by_cases e : j = i
      · rw [e]
      · rw [hi j e, Real.sqrt_zero]
        exact Real.sqrt_nonneg _
    · exact le_ciSup (Set.finite_range (fun j => Real.sqrt (h.eigenvalues j))).bddAbove i
  · have hpos := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp)) htop
    rw [Finset.sum_eq_single_of_mem i (mem_univ _)]
    · rw [← Real.rpow_mul (Real.sqrt_nonneg _), one_div, mul_inv_cancel₀ hpos.ne', Real.rpow_one]
    · intro j _ hj
      rw [hi j hj, Real.sqrt_zero, Real.zero_rpow hpos.ne']

lemma wpTrace {r c : Type} [Fintype r] [Fintype c] (u : r → ℝ) (v : c → ℝ) :
    ((vecMulVec u v)ᴴ * vecMulVec u v).trace = (∑ i, (u i)^2) * ∑ j, (v j)^2 := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, star_trivial,
    vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

lemma wpRealTrace {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    (((X * Y).trace.re : ℝ) : ℂ) = (X * Y).trace := by
  have h : star (X * Y).trace = (X * Y).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hx.eq, hy.eq, trace_mul_comm]
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith

lemma wpCoeff {d : ℕ} {A : Fin (d*d) → Matrix (Fin d) (Fin d) ℂ} (ha : IsHSONB d A)
    (c : Fin (d*d) → ℂ) (j : Fin (d*d)) :
    ((∑ i, c i • A i) * A j).trace = c j := by
  simp [Matrix.sum_mul, trace_sum, trace_smul, ha.2]

-- Use the trace pairing over the complex numbers to prove completeness.
lemma wpExpansion {d : ℕ} {A : Fin (d*d) → Matrix (Fin d) (Fin d) ℂ} (ha : IsHSONB d A)
    (X : Matrix (Fin d) (Fin d) ℂ) : ∑ i, (X * A i).trace • A i = X := by
  have li : LinearIndependent ℂ A := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    rw [← wpCoeff ha c j, hc, zero_mul, trace_zero]
  have hd : Fintype.card (Fin (d*d)) = Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) := by
    simp [Module.finrank_matrix]
  let b := basisOfLinearIndependentOfCardEqFinrank' A li hd
  have hX : ∑ i, b.repr X i • A i = X := by
    simpa [b] using b.sum_repr X
  have he (j : Fin (d*d)) : (X * A j).trace = b.repr X j := by
    rw [← wpCoeff ha (b.repr X) j, hX]
  simp_rw [he]
  exact hX

noncomputable def wpCoord {d k : ℕ} (A : Fin (d*d) → Matrix (Fin d) (Fin d) ℂ)
    (X : Fin k → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d*d)) (Fin k) ℝ :=
  of fun i j => (X j * A i).trace.re

lemma wpParseval {d k : ℕ} {A : Fin (d*d) → Matrix (Fin d) (Fin d) ℂ} (ha : IsHSONB d A)
    {X : Fin k → Matrix (Fin d) (Fin d) ℂ} (hx : ∀ j, (X j).IsHermitian) (j l : Fin k) :
    (((wpCoord A X)ᵀ * wpCoord A X) j l : ℂ) = (X j * X l).trace := by
  calc
    _ = ∑ i, (X j * A i).trace * (X l * A i).trace := by
      simp only [mul_apply, transpose_apply, wpCoord, of_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, wpRealTrace (hx _) (ha.1 _)]
    _ = ((∑ i, (X j * A i).trace • A i) * X l).trace := by
      simp only [Matrix.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul]
      exact sum_congr rfl fun i _ => congrArg _ (trace_mul_comm _ _)
    _ = _ := by rw [wpExpansion ha]

lemma wpQDensity (j : Fin 3) : IsDensity (Pq j) := by
  constructor
  · have h : (Pq j)ᴴ * Pq j = Pq j := by
      fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        norm_num [Pq, mul_apply, Fin.sum_univ_two, conjTranspose_apply, map_ofNat]
    exact h ▸ (show ((Pq j)ᴴ * Pq j).PosSemidef from posSemidef_conjTranspose_mul_self _)
  · fin_cases j <;> norm_num [Pq, trace, Fin.sum_univ_two]

lemma wpEDensity (j : Fin 4) : IsDensity (Ediag 4 j) := by
  have he : Ediag 4 j = diagonal (fun i : Fin 4 => if i = j then (1 : ℂ) else 0) := by
    ext i l
    by_cases hi : i = l
    · subst l
      simp [Ediag, Fin.ext_iff]
    · simp [Ediag, hi]
  rw [he]
  constructor
  · exact posSemidef_diagonal_iff.mpr (fun i => by split <;> simp)
  · simp [trace]

lemma wpMix (d : ℕ) [NeZero d] :
    IsDensity ((1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  constructor
  · exact PosSemidef.one.smul (by positivity)
  · simp [trace_smul, hd]

lemma wpSep {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 200) : IsSepState 2 4 (rhoT t) := by
  let w : Fin 4 → ℝ := Fin.lastCases t (fun _ => (1-t)/3)
  let x : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := Fin.lastCases ((1/2 : ℂ) • 1) Pq
  let y : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
    Fin.lastCases ((1/4 : ℂ) • 1) (fun j : Fin 3 => Ediag 4 j)
  refine ⟨4, w, x, y, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [w, Fin.lastCases_last] using h0
    · simp only [w, Fin.lastCases_castSucc]
      linarith
  · rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.sum_univ_three]
    ring
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [x, Fin.lastCases_last]
      simpa using wpMix 2
    · simpa [x] using wpQDensity j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [y, Fin.lastCases_last]
      simpa using wpMix 4
    · simpa [y] using wpEDensity j.castSucc
  · change rhoT t = ∑ j, (w j : ℂ) • (x j ⊗ₖ y j)
    rw [Fin.sum_univ_castSucc]
    simp only [w, x, y, Fin.lastCases_castSucc, Fin.lastCases_last, rhoT,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat,
      ← Finset.smul_sum, smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
    congr 2
    ring

lemma wpPositive {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 200) : (rhoT t).PosDef := by
  have ht : 0 ≤ (1 - (t : ℂ)) / 3 := by
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show t ≤ 1 by linarith))) (by norm_num)
  have hp : 0 < (t : ℂ) / 8 := by positivity
  unfold rhoT
  apply PosDef.posSemidef_add _ (PosDef.one.smul hp)
  apply PosSemidef.smul _ ht
  exact posSemidef_sum _ fun j _ => (wpQDensity j).1.kronecker (wpEDensity j.castSucc).1

lemma wpNotFNF {t : ℝ} (h1 : t ≤ 1 / 200) : ¬ IsFNF 2 4 (rhoT t) := by
  intro he
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 3 3) he.2
  norm_num [ptraceB, rhoT, Fin.sum_univ_two, Fin.sum_univ_succ, kroneckerMap_apply, Ediag,
    Matrix.sum_apply] at h
  have hr := congrArg Complex.re h
  norm_num [Complex.div_ofNat_re, Complex.inv_re, Complex.normSq_apply] at hr
  linarith

noncomputable def wpPauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1,0;0,1], !![1,0;0,-1], !![0,1;1,0]]

-- Each column gives Bob's diagonal coefficients for one of I, Z, X.
-- We keep the Pauli matrices unnormalized, so their Gram determinant is eight.
noncomputable def wpTable (t : ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![(4-t)/24, (1-t)/6, 0;
     (4-t)/24, -(1-t)/10, (2*(1-t))/15;
     (4-t)/24, -(1-t)/10, -(2*(1-t))/15;
     t/8, 0, 0]

noncomputable def wpBob (t : ℝ) (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal fun j => (wpTable t j i : ℂ)

lemma wpPauliH (i : Fin 3) : (wpPauli i).IsHermitian := by
  change (wpPauli i)ᴴ = _
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [wpPauli, conjTranspose_apply]

lemma wpBobH (t : ℝ) (i : Fin 3) : (wpBob t i).IsHermitian := by
  change (wpBob t i)ᴴ = _
  simp [wpBob, Pi.star_def]

lemma wpPauliGram {A : Fin (2*2) → Matrix (Fin 2) (Fin 2) ℂ} (ha : IsHSONB 2 A) :
    ((wpCoord A wpPauli)ᵀ * wpCoord A wpPauli).det = 8 := by
  have h : (wpCoord A wpPauli)ᵀ * wpCoord A wpPauli = (2:ℝ) • 1 := by
    ext i j
    apply Complex.ofReal_injective
    rw [wpParseval ha wpPauliH]
    fin_cases i <;> fin_cases j <;>
      norm_num [wpPauli, trace, mul_apply, Fin.sum_univ_two, one_apply]
  rw [h, det_smul, det_one]
  norm_num

lemma wpBobGram {B : Fin (4*4) → Matrix (Fin 4) (Fin 4) ℂ} (hb : IsHSONB 4 B) (t : ℝ) :
    (wpCoord B (wpBob t))ᵀ * wpCoord B (wpBob t) = (wpTable t)ᵀ * wpTable t := by
  ext i j
  apply Complex.ofReal_injective
  rw [wpParseval hb (wpBobH t)]
  simp [wpBob, diagonal_mul_diagonal, trace, mul_apply]

lemma wpBlock (t : ℝ) (a b : Fin 2) (j : Fin 4) :
    (rhoT t) (a,j) (b,j) = (∑ i, wpPauli i ⊗ₖ wpBob t i) (a,j) (b,j) := by
  simp only [rhoT, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply,
    wpBob, diagonal_apply_eq, smul_eq_mul, Fin.sum_univ_three, one_apply,
    Prod.mk.injEq, and_true]
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [Pq, Ediag, wpPauli, wpTable] <;> ring

lemma wpDecomp (t : ℝ) : rhoT t = ∑ i, wpPauli i ⊗ₖ wpBob t i := by
  ext ⟨a,j⟩ ⟨b,k⟩
  by_cases he : j = k
  · subst k
    exact wpBlock t a b j
  · simp [rhoT, Matrix.sum_apply, kroneckerMap_apply, wpBob, Ediag, one_apply, he]

lemma wpCorr {A : Fin (2*2) → Matrix (Fin 2) (Fin 2) ℂ}
    {B : Fin (4*4) → Matrix (Fin 4) (Fin 4) ℂ}
    (ha : IsHSONB 2 A) (hb : IsHSONB 4 B) (t : ℝ) :
    corrMatrix 2 4 (rhoT t) A B = wpCoord A wpPauli * (wpCoord B (wpBob t))ᵀ := by
  rw [wpDecomp]
  ext i j
  change (trace ((∑ l, wpPauli l ⊗ₖ wpBob t l) * (A i ⊗ₖ B j))).re = _
  rw [Matrix.sum_mul, trace_sum, Complex.re_sum, mul_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_kronecker_mul, trace_kronecker]
  change _ = (wpPauli l * A i).trace.re * (wpBob t l * B j).trace.re
  exact (congrArg Complex.re (show
      (((wpPauli l * A i).trace.re * (wpBob t l * B j).trace.re : ℝ) : ℂ) =
      (wpPauli l * A i).trace * (wpBob t l * B j).trace by
    rw [Complex.ofReal_mul, wpRealTrace (wpPauliH l) (ha.1 i),
      wpRealTrace (wpBobH t l) (hb.1 j)])).symm

def wpFirst : WpSet 4 3 := ⟨{0,1,2}, by decide⟩

lemma wpFirstMinor (t : ℝ) :
    wpMinor (wpTable t) wpFirst = 2 * (4-t) * (1-t)^2 / 675 := by
  have he : (wpRows wpFirst : Fin 3 → Fin 4) = Fin.castSucc := by
    symm
    apply Finset.orderEmbOfFin_unique wpFirst.property
    · intro i
      fin_cases i <;> decide
    · exact fun _ _ h => h
  unfold wpMinor
  rw [he, det_fin_three]
  norm_num [wpTable, submatrix_apply]
  ring

lemma wpLower {t : ℝ} (h1 : t ≤ 1 / 200) :
    3 / (64 * Real.sqrt 2) < Real.sqrt (8 * ((wpTable t)ᵀ * wpTable t).det) := by
  have hminor : 3 / 256 < wpMinor (wpTable t) wpFirst := by
    rw [wpFirstMinor]
    calc
      (3:ℝ) / 256 < 2 * (799/200) * (199/200)^2 / 675 := by norm_num
      _ ≤ _ := by
        have h : (199:ℝ)/200 ≤ 1-t := by linarith
        have h' : (799:ℝ)/200 ≤ 4-t := by linarith
        gcongr
  have hsum : (wpMinor (wpTable t) wpFirst)^2 ≤ ((wpTable t)ᵀ * wpTable t).det := by
    rw [wpGram]
    exact single_le_sum (f := fun S => (wpMinor (wpTable t) S)^2)
      (fun _ _ => sq_nonneg _) (mem_univ wpFirst)
  apply Real.lt_sqrt_of_sq_lt
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hs : (3 / 256 : ℝ)^2 < (wpMinor (wpTable t) wpFirst)^2 := by gcongr
  linarith

lemma wpEnough {k : ℕ} (h : k ≤ 4*4) : Nonempty (WpSet (4*4) k) := by
  obtain ⟨S, _, he⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin (4*4)))) (n := k) (by simpa using h)
  exact ⟨⟨S,he⟩⟩

lemma wpThirdNorm {A : Fin (2*2) → Matrix (Fin 2) (Fin 2) ℂ}
    {B : Fin (4*4) → Matrix (Fin 4) (Fin 4) ℂ}
    (ha : IsHSONB 2 A) (hb : IsHSONB 4 B) (t : ℝ) (p : ENNReal) (hp : 1 ≤ p) :
    CM 2 4 3 (rhoT t) A B p = Real.sqrt (8 * ((wpTable t)ᵀ * wpTable t).det) := by
  let _ : Nonempty (WpSet (4*4) 3) := wpEnough (by decide)
  unfold CM
  rw [wpCorr ha hb, wpTopCompound, wpSpectral _ (rank_vecMulVec_le _ _) p hp, wpTrace,
    ← wpGram, ← wpGram, wpPauliGram ha, wpBobGram hb]

lemma wpFourthNorm {A : Fin (2*2) → Matrix (Fin 2) (Fin 2) ℂ}
    {B : Fin (4*4) → Matrix (Fin 4) (Fin 4) ℂ}
    (ha : IsHSONB 2 A) (hb : IsHSONB 4 B) (t : ℝ) (p : ENNReal) (hp : 1 ≤ p) :
    CM 2 4 4 (rhoT t) A B p = 0 := by
  let _ : Nonempty (WpSet (4*4) 4) := wpEnough (by decide)
  unfold CM
  rw [wpCorr ha hb, wpFourth, wpSpectral _ (by simp) p hp]
  simp

theorem wishpool_solution : wishpool_target_prop := by
  intro t h0 h1
  refine ⟨wpSep h0 h1, fun ht => wpPositive ht h1, wpNotFNF h1, ?_⟩
  intro A B ha hb
  rw [wpThirdNorm ha hb t ⊤ le_top]
  exact ⟨wpLower h1, wpThirdNorm ha hb t, wpFourthNorm ha hb t⟩
