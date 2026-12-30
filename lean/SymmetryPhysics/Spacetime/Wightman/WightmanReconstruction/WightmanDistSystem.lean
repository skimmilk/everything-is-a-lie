/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.WightmanDiffDistMaster

/-!
# General-Spinor 4D Wightman Distribution Systems (Streater–Wightman Axioms)

Defines the purely distributional textbook 4D Wightman axiom system `WightmanDistSystem ρ`
(Streater–Wightman §3.3 / Theorem 3-7) for an arbitrary finite-dimensional spinor representation
`ρ : SpinorRep d`, with zero Hilbert-space, operator, spectral-measure, or growth axioms:

1. **Vacuum Normalization (`norm_zero`):** `W Fin.elim0 Fin.elim0 (prodSchwartz Fin.elim0) = 1`.
2. **Poincaré Covariance (`poincare_cov`):** Simultaneous `poincareConfigSchwartz` covariance
   tracking `ρ.toRealRep` on fields (`false`) and `star (ρ.toRealRep)` on adjoints (`true`).
3. **Hermiticity (`hermitian`):** Complex conjugation reverses the word, flips field/adjoint
   flags, and conjugates every test function.
4. **Positive Definiteness (`positivity`):** The Borchers sesquilinear form on finite linear
   combinations of mixed words is real and nonnegative.
5. **Spectral Condition (`spectral_support`):** The translation-factored `m`-variable difference
   distribution `(W b α).comp (diffLiftCLM m unitGauss4D)` satisfies
   `HasForwardConeFourierSupport m`.

Also defines distributional spacelike commutativity (`DistSpacelikeComm`) and anticommutativity
(`DistSpacelikeAnticomm`), proves separate and joint Schwartz continuity of `f ↦ W b α (prodSchwartz f)`,
and extracts a `WightmanDistSystem ρ` from any `StandardWightmanField4D ρ H`.

Note on scope: compared with the full textbook Streater–Wightman Theorem 3-7 statement, the
spacelike cluster property is omitted here, and accordingly the reconstruction theorem constructs
a Poincaré-invariant cyclic vacuum `Ω` without claiming uniqueness of the translation-invariant
vacuum ray (matching `StandardWightmanField4D`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Borchers Words, Word Adjoint, and Multilinear `prodSchwartz` Continuity -/

/-- A mixed field/adjoint Borchers word: each entry `(b, α, f)` represents `φ_α(f)` (`b = false`)
or `φ_α†(f)` (`b = true`). -/
abbrev ReconWord (d : ℕ) := List (Bool × Fin d × TestFn4D)

/-- Formal `*-algebra` involution on Borchers words: reverses order, flips field/adjoint flags,
and complex-conjugates each test function. -/
def wordAdj {d : ℕ} (w : ReconWord d) : ReconWord d :=
  w.reverse.map fun p => (!p.1, p.2.1, conjTestFn p.2.2)

lemma wordAdj_nil {d : ℕ} : wordAdj ([] : ReconWord d) = [] := rfl

lemma wordAdj_cons {d : ℕ} (p : Bool × Fin d × TestFn4D) (w : ReconWord d) :
    wordAdj (p :: w) = wordAdj w ++ [(!p.1, p.2.1, conjTestFn p.2.2)] := by
  simp [wordAdj]

lemma wordAdj_append {d : ℕ} (u v : ReconWord d) :
    wordAdj (u ++ v) = wordAdj v ++ wordAdj u := by
  simp [wordAdj, List.reverse_append]

lemma wordAdj_length {d : ℕ} (w : ReconWord d) : (wordAdj w).length = w.length := by
  simp [wordAdj]

lemma wordAdj_wordAdj {d : ℕ} (w : ReconWord d) : wordAdj (wordAdj w) = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [wordAdj_cons, wordAdj_append, ih]
    simp only [wordAdj, List.reverse_singleton, List.map_singleton, Bool.not_not, List.singleton_append]
    congr 1; rcases p with ⟨b, α, f⟩
    exact Prod.ext rfl (Prod.ext rfl (by ext x; simp [conjTestFn_apply]))

lemma wordAdj_ofFn {d n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D) :
    wordAdj (List.ofFn fun k : Fin n => (b k, α k, f k)) =
      List.ofFn fun k : Fin n => (!(b (Fin.rev k)), α (Fin.rev k), conjTestFn (f (Fin.rev k))) := by
  refine List.ext_getElem (by simp [wordAdj]) fun i h1 h2 => ?_
  have hi : i < n := by simpa [wordAdj] using h1
  simp only [wordAdj, List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
  have hfin : (⟨n - 1 - i, by omega⟩ : Fin n) = Fin.rev ⟨i, hi⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  rw [hfin]

/-- Evaluate a family of `n`-point tempered distributions on a Borchers word via `prodSchwartz`. -/
def evalWordDist {d : ℕ}
    (W : ∀ {n : ℕ}, (Fin n → Bool) → (Fin n → Fin d) → SchwartzConfig n →L[ℂ] ℂ)
    (w : ReconWord d) : ℂ :=
  W (fun k : Fin w.length => w[k.1].1)
    (fun k : Fin w.length => w[k.1].2.1)
    (prodSchwartz fun k : Fin w.length => w[k.1].2.2)

lemma evalWordDist_eq_of_len_eq {d n m : ℕ}
    (W : ∀ {k : ℕ}, (Fin k → Bool) → (Fin k → Fin d) → SchwartzConfig k →L[ℂ] ℂ)
    (h : n = m)
    (b₁ : Fin n → Bool) (α₁ : Fin n → Fin d) (f₁ : Fin n → TestFn4D)
    (b₂ : Fin m → Bool) (α₂ : Fin m → Fin d) (f₂ : Fin m → TestFn4D)
    (hb : ∀ i : Fin n, b₁ i = b₂ (i.cast h))
    (hα : ∀ i : Fin n, α₁ i = α₂ (i.cast h))
    (hf : ∀ i : Fin n, f₁ i = f₂ (i.cast h)) :
    W b₁ α₁ (prodSchwartz f₁) = W b₂ α₂ (prodSchwartz f₂) := by
  subst h
  simp only [Fin.cast_refl, id_eq] at hb hα hf
  rw [funext hb, funext hα, funext hf]

lemma evalWordDist_ofFn {d n : ℕ}
    (W : ∀ {k : ℕ}, (Fin k → Bool) → (Fin k → Fin d) → SchwartzConfig k →L[ℂ] ℂ)
    (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D) :
    evalWordDist W (List.ofFn fun k : Fin n => (b k, α k, f k)) = W b α (prodSchwartz f) := by
  unfold evalWordDist
  refine evalWordDist_eq_of_len_eq W List.length_ofFn _ _ _ b α f
    (fun i => by simp only [List.getElem_ofFn]; exact congrArg b (Fin.ext rfl))
    (fun i => by simp only [List.getElem_ofFn]; exact congrArg α (Fin.ext rfl))
    (fun i => by simp only [List.getElem_ofFn]; exact congrArg f (Fin.ext rfl))

lemma prodSchwartz_update_add {n : ℕ} (f : Fin n → TestFn4D) (k : Fin n) (g₁ g₂ : TestFn4D) :
    prodSchwartz (Function.update f k (g₁ + g₂)) =
      prodSchwartz (Function.update f k g₁) + prodSchwartz (Function.update f k g₂) := by
  ext x
  change ∏ j : Fin n, Function.update f k (g₁ + g₂) j (x j) =
    (∏ j : Fin n, Function.update f k g₁ j (x j)) + (∏ j : Fin n, Function.update f k g₂ j (x j))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, add_apply]
  have hrest (h : TestFn4D) :
      ∏ j ∈ Finset.univ.erase k, Function.update f k h j (x j) =
        ∏ j ∈ Finset.univ.erase k, f j (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest (g₁ + g₂), hrest g₁, hrest g₂, add_mul]

lemma prodSchwartz_update_smul {n : ℕ} (f : Fin n → TestFn4D) (k : Fin n) (c : ℂ) (g : TestFn4D) :
    prodSchwartz (Function.update f k (c • g)) = c • prodSchwartz (Function.update f k g) := by
  ext x
  change ∏ j : Fin n, Function.update f k (c • g) j (x j) =
    c * ∏ j : Fin n, Function.update f k g j (x j)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, smul_apply, smul_eq_mul]
  have hrest (h : TestFn4D) :
      ∏ j ∈ Finset.univ.erase k, Function.update f k h j (x j) =
        ∏ j ∈ Finset.univ.erase k, f j (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest (c • g), hrest g, mul_assoc]

/-- Continuity of inserting a single `TestFn4D` argument into `prodSchwartz`, obtained by pulling
back `diffLiftLeftCLM` through the linear equivalence `(diffCoordEquiv m).symm ∘ e`. -/
lemma continuous_prodSchwartz_update {n : ℕ} (f : Fin n → TestFn4D) (k : Fin n) :
    Continuous fun g : TestFn4D => prodSchwartz (Function.update f k g) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    let e : (Fin (m + 1) → Momentum) ≃L[ℝ] Momentum × (Fin m → Momentum) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun x => (x k, fun j : Fin m => x (k.succAbove j))
          invFun := fun p => k.insertNth p.1 p.2
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun x => by
            funext i; by_cases hi : i = k
            · subst hi; simp
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp
          right_inv := fun ⟨u, v⟩ => Prod.ext (by simp) (funext fun j => by simp) }
    let G : SchwartzConfig m := prodSchwartz (fun j : Fin m => f (k.succAbove j))
    let φ : (Fin (m + 1) → Momentum) ≃L[ℝ] (Fin (m + 1) → Momentum) :=
      e.trans (diffCoordEquiv m).symm
    have hcomp_eq : (fun g : TestFn4D => prodSchwartz (Function.update f k g)) =
        fun g => schwartzCompCLE φ (diffLiftLeftCLM m G g) := by
      funext g; ext x
      have hcoord : diffCoordEquiv m (φ x) = e x := (diffCoordEquiv m).apply_symm_apply (e x)
      have h0 : (φ x) 0 = x k := congrArg Prod.fst hcoord
      have hdiff : (fun j : Fin m => (φ x) j.succ - (φ x) j.castSucc) = fun j => x (k.succAbove j) :=
        congrArg Prod.snd hcoord
      change ∏ i : Fin (m + 1), Function.update f k g i (x i) =
        g ((φ x) 0) * G (fun j : Fin m => (φ x) j.succ - (φ x) j.castSucc)
      rw [h0, hdiff, Fin.prod_univ_succAbove _ k]
      simp only [Function.update_self]
      exact congrArg (g (x k) * ·)
        (Finset.prod_congr rfl fun j _ => by rw [Function.update_of_ne (Fin.succAbove_ne k j)])
    rw [hcomp_eq]
    exact (schwartzCompCLE φ).continuous.comp (diffLiftLeftCLM m G).continuous

/-- For any tempered distribution `T : SchwartzConfig n →L[ℂ] ℂ`, the induced `n`-linear map
`f ↦ T (prodSchwartz f)` is jointly continuous on `Fin n → TestFn4D`. -/
theorem continuous_temperedDist_prodSchwartz {n : ℕ} (T : SchwartzConfig n →L[ℂ] ℂ) :
    Continuous fun f : Fin n → TestFn4D => T (prodSchwartz f) := by
  let M : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) ℂ :=
    { toFun := fun f => T (prodSchwartz f)
      map_update_add' := fun {hdec} f k g₁ g₂ => by
        cases Subsingleton.elim hdec (instDecidableEqFin n)
        rw [prodSchwartz_update_add, map_add]
      map_update_smul' := fun {hdec} f k c g => by
        cases Subsingleton.elim hdec (instDecidableEqFin n)
        rw [prodSchwartz_update_smul, map_smul, smul_eq_mul] }
  exact (joint_seminorm_bound_of_separately_continuous M fun k f =>
    T.continuous.comp (continuous_prodSchwartz_update f k)).2

/-! ### Section 2: Textbook General-Spinor 4D Wightman Distribution System -/

/-- **General-Spinor 4D Wightman Distribution System:**
A family of `n`-point tempered distributions `W b α : SchwartzConfig n →L[ℂ] ℂ` for a spinor
representation `ρ : SpinorRep d`, satisfying five distributional axioms (vacuum normalization,
Poincaré covariance, hermiticity, Borchers positive definiteness, and forward-cone Fourier support
of the translation-factored difference distributions). The cluster property is omitted, matching
`StandardWightmanField4D` (which requires a Poincaré-invariant cyclic vacuum without asserting
uniqueness of the vacuum vector). -/
structure WightmanDistSystem {d : ℕ} (ρ : SpinorRep d) where
  W : ∀ {n : ℕ}, (Fin n → Bool) → (Fin n → Fin d) → SchwartzConfig n →L[ℂ] ℂ
  norm_zero : W Fin.elim0 Fin.elim0 (prodSchwartz Fin.elim0) = 1
  poincare_cov : ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (g : PoincareCover) (Φ : SchwartzConfig n),
    W b α (poincareConfigSchwartz n g Φ) =
      ∑ β : Fin n → Fin d,
        (∏ k : Fin n, spinorOrConjEntry ρ (b k) g.rot (α k) (β k)) * W b β Φ
  hermitian : ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D),
    star (W b α (prodSchwartz f)) =
      W (fun k => !(b (Fin.rev k))) (fun k => α (Fin.rev k))
        (prodSchwartz fun k => conjTestFn (f (Fin.rev k)))
  positivity : ∀ (N : ℕ) (w : Fin N → ReconWord d) (c : Fin N → ℂ),
    let S : ℂ := ∑ i : Fin N, ∑ j : Fin N,
      star (c i) * c j * evalWordDist W (wordAdj (w i) ++ w j)
    S.im = 0 ∧ 0 ≤ S.re
  spectral_support : ∀ {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d),
    HasForwardConeFourierSupport m ((W b α).comp (diffLiftCLM m unitGauss4D))

namespace WightmanDistSystem

variable {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ)

/-- Simultaneous translation invariance derived from `poincare_cov` at `poincareTrans a`. -/
theorem trans_invariant {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (a : Momentum) (Φ : SchwartzConfig n) :
    S.W b α (transConfigSchwartz n a Φ) = S.W b α Φ := by
  rw [← poincareConfigSchwartz_trans, S.poincare_cov]
  have h1 (k : Fin n) (β : Fin d) :
      spinorOrConjEntry ρ (b k) (poincareTrans a).rot (α k) β = if α k = β then 1 else 0 := by
    have hrot : (poincareTrans a).rot = 1 := rfl
    rw [hrot]; cases b k <;> simp [spinorOrConjEntry, Matrix.one_apply]
  simp_rw [h1]
  have hprod (β : Fin n → Fin d) :
      (∏ k : Fin n, (if α k = β k then (1 : ℂ) else 0)) = if β = α then 1 else 0 := by
    by_cases hβα : β = α
    · subst hβα; simp
    · rw [if_neg hβα]
      have hex : ∃ k : Fin n, α k ≠ β k := by
        by_contra hall; push Not at hall; exact hβα (funext fun k => (hall k).symm)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp_rw [hprod]; simp

/-- The translation-factored `m`-variable difference distribution attached to `S`. -/
def diffDist {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d) :
    SchwartzConfig m →L[ℂ] ℂ :=
  (S.W b α).comp (diffLiftCLM m unitGauss4D)

theorem diffDist_prodSchwartz {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d)
    (f : Fin (m + 1) → TestFn4D) :
    S.W b α (prodSchwartz f) = S.diffDist b α (diffConvSchwartz f) :=
  (translation_invariant_factorization (S.W b α) (S.trans_invariant b α)).2.2.1 f

lemma evalWordDist_nil : evalWordDist S.W ([] : ReconWord d) = 1 := by
  have h : evalWordDist S.W ([] : ReconWord d) = S.W Fin.elim0 Fin.elim0 (prodSchwartz Fin.elim0) :=
    evalWordDist_eq_of_len_eq S.W rfl _ _ _ _ _ _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
  rw [h, S.norm_zero]

lemma evalWordDist_wordAdj (w : ReconWord d) :
    star (evalWordDist S.W w) = evalWordDist S.W (wordAdj w) := by
  have hw : w = List.ofFn fun k : Fin w.length => (w[k.1].1, w[k.1].2.1, w[k.1].2.2) :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  conv_lhs => rw [hw, evalWordDist_ofFn]
  rw [S.hermitian]
  conv_rhs => rw [hw, wordAdj_ofFn, evalWordDist_ofFn]

private lemma evalWordDist_append_slot (u v : ReconWord d) (b : Bool) (α : Fin d) :
    ∃ (n : ℕ) (k₀ : Fin n) (b₀ : Fin n → Bool) (α₀ : Fin n → Fin d) (f₀ : Fin n → TestFn4D),
      ∀ g : TestFn4D, evalWordDist S.W (u ++ (b, α, g) :: v) =
        S.W b₀ α₀ (prodSchwartz (Function.update f₀ k₀ g)) := by
  let n : ℕ := u.length + 1 + v.length
  let k₀ : Fin n := ⟨u.length, by omega⟩
  let w (g : TestFn4D) : ReconWord d := u ++ (b, α, g) :: v
  have hlen (g : TestFn4D) : (w g).length = n := by simp [w, n]; omega
  let b₀ : Fin n → Bool := fun i => ((w 0)[i.1]'(by rw [hlen 0]; exact i.2)).1
  let α₀ : Fin n → Fin d := fun i => ((w 0)[i.1]'(by rw [hlen 0]; exact i.2)).2.1
  let f₀ : Fin n → TestFn4D := fun i => ((w 0)[i.1]'(by rw [hlen 0]; exact i.2)).2.2
  have hslot (g : TestFn4D) (i : ℕ) (hi : i < (w g).length) :
      (i ≠ u.length → (w g)[i] = (w 0)[i]'(by rw [hlen 0, ← hlen g]; exact hi)) ∧
      (i = u.length → (w g)[i] = (b, α, g)) := by
    have hi_len : i < u.length + (v.length + 1) := by
      have h1 : (w g).length = u.length + (v.length + 1) := by simp [w]
      omega
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · by_cases hlt : i < u.length
      · simp only [w, List.getElem_append_left hlt]
      · have hge : u.length ≤ i := Nat.le_of_not_lt hlt
        rw [show (w g)[i] = ((b, α, g) :: v)[i - u.length]'(by simp; omega) from
          List.getElem_append_right hge]
        rw [show (w 0)[i]'(by rw [hlen 0, ← hlen g]; exact hi) =
          ((b, α, (0 : TestFn4D)) :: v)[i - u.length]'(by simp; omega) from
          List.getElem_append_right hge]
        obtain ⟨r, hr⟩ : ∃ r, i - u.length = r + 1 := ⟨i - u.length - 1, by omega⟩
        simp only [hr, List.getElem_cons_succ]
    · rw [show (w g)[i] = ((b, α, g) :: v)[i - u.length]'(by simp; omega) from
        List.getElem_append_right (le_of_eq heq.symm)]
      have hsub : i - u.length = 0 := by omega
      simp only [hsub, List.getElem_cons_zero]
  refine ⟨n, k₀, b₀, α₀, f₀, fun g =>
    evalWordDist_eq_of_len_eq S.W (hlen g) _ _ _ b₀ α₀ (Function.update f₀ k₀ g)
      (fun i => ?_) (fun i => ?_) (fun i => ?_)⟩
  · by_cases heq : i.1 = u.length
    · have hi0 : i.1 < (w 0).length := by rw [hlen 0, ← hlen g]; exact i.2
      exact (congrArg Prod.fst ((hslot g i.1 i.2).2 heq)).trans
        (congrArg Prod.fst ((hslot 0 i.1 hi0).2 heq)).symm
    · exact congrArg Prod.fst ((hslot g i.1 i.2).1 heq)
  · by_cases heq : i.1 = u.length
    · have hi0 : i.1 < (w 0).length := by rw [hlen 0, ← hlen g]; exact i.2
      exact (congrArg (fun p => p.2.1) ((hslot g i.1 i.2).2 heq)).trans
        (congrArg (fun p => p.2.1) ((hslot 0 i.1 hi0).2 heq)).symm
    · exact congrArg (fun p => p.2.1) ((hslot g i.1 i.2).1 heq)
  · by_cases heq : i.1 = u.length
    · rw [show i.cast (hlen g) = k₀ from Fin.ext heq, Function.update_self]
      exact congrArg (fun p => p.2.2) ((hslot g i.1 i.2).2 heq)
    · rw [Function.update_of_ne (fun h => heq (congr_arg Fin.val h))]
      exact congrArg (fun p => p.2.2) ((hslot g i.1 i.2).1 heq)

lemma evalWordDist_append_add (u v : ReconWord d) (b : Bool) (α : Fin d) (f₁ f₂ : TestFn4D) :
    evalWordDist S.W (u ++ (b, α, f₁ + f₂) :: v) =
      evalWordDist S.W (u ++ (b, α, f₁) :: v) + evalWordDist S.W (u ++ (b, α, f₂) :: v) := by
  obtain ⟨_, k₀, b₀, α₀, f₀, heval⟩ := S.evalWordDist_append_slot u v b α
  rw [heval, heval, heval, prodSchwartz_update_add, map_add]

lemma evalWordDist_append_smul (u v : ReconWord d) (b : Bool) (α : Fin d) (c : ℂ) (f : TestFn4D) :
    evalWordDist S.W (u ++ (b, α, c • f) :: v) = c * evalWordDist S.W (u ++ (b, α, f) :: v) := by
  obtain ⟨_, k₀, b₀, α₀, f₀, heval⟩ := S.evalWordDist_append_slot u v b α
  rw [heval, heval, prodSchwartz_update_smul, map_smul, smul_eq_mul]

lemma continuous_evalWordDist_append (u v : ReconWord d) (b : Bool) (α : Fin d) :
    Continuous fun g : TestFn4D => evalWordDist S.W (u ++ (b, α, g) :: v) := by
  obtain ⟨_, k₀, b₀, α₀, f₀, heval⟩ := S.evalWordDist_append_slot u v b α
  simp_rw [heval]
  exact (S.W b₀ α₀).continuous.comp (continuous_prodSchwartz_update f₀ k₀)

end WightmanDistSystem

/-! ### Section 3: Distributional Locality Predicates -/

/-- Distributional spacelike commutativity: swapping two adjacent spacelike-separated test
functions leaves every `n`-point Wightman distribution invariant. -/
def DistSpacelikeComm {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ) : Prop :=
  ∀ {n : ℕ} (k : Fin (n + 1)) (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → Fin d)
    (f : Fin (n + 2) → TestFn4D),
    SpacelikeSeparated (f k.castSucc) (f k.succ) →
    S.W (b ∘ Equiv.swap k.castSucc k.succ) (α ∘ Equiv.swap k.castSucc k.succ)
        (prodSchwartz (f ∘ Equiv.swap k.castSucc k.succ)) =
      S.W b α (prodSchwartz f)

/-- Distributional spacelike anticommutativity: swapping two adjacent spacelike-separated test
functions multiplies every `n`-point Wightman distribution by `-1`. -/
def DistSpacelikeAnticomm {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ) : Prop :=
  ∀ {n : ℕ} (k : Fin (n + 1)) (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → Fin d)
    (f : Fin (n + 2) → TestFn4D),
    SpacelikeSeparated (f k.castSucc) (f k.succ) →
    S.W (b ∘ Equiv.swap k.castSucc k.succ) (α ∘ Equiv.swap k.castSucc k.succ)
        (prodSchwartz (f ∘ Equiv.swap k.castSucc k.succ)) =
      -S.W b α (prodSchwartz f)

private lemma evalWordDist_swap_data {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ)
    (u v : ReconWord d) (b₁ b₂ : Bool) (α₁ α₂ : Fin d) (f₁ f₂ : TestFn4D) :
    ∃ (m : ℕ) (k : Fin (m + 1)) (b : Fin (m + 2) → Bool) (α : Fin (m + 2) → Fin d)
      (f : Fin (m + 2) → TestFn4D),
      f k.castSucc = f₁ ∧ f k.succ = f₂ ∧
      evalWordDist S.W (u ++ (b₁, α₁, f₁) :: (b₂, α₂, f₂) :: v) = S.W b α (prodSchwartz f) ∧
      evalWordDist S.W (u ++ (b₂, α₂, f₂) :: (b₁, α₁, f₁) :: v) =
        S.W (b ∘ Equiv.swap k.castSucc k.succ) (α ∘ Equiv.swap k.castSucc k.succ)
          (prodSchwartz (f ∘ Equiv.swap k.castSucc k.succ)) := by
  let w₁ : ReconWord d := u ++ (b₁, α₁, f₁) :: (b₂, α₂, f₂) :: v
  let w₂ : ReconWord d := u ++ (b₂, α₂, f₂) :: (b₁, α₁, f₁) :: v
  let m : ℕ := u.length + v.length
  have hlen₁ : w₁.length = m + 2 := by simp [w₁, m]; omega
  have hlen₂ : w₂.length = m + 2 := by simp [w₂, m]; omega
  let k : Fin (m + 1) := ⟨u.length, by omega⟩
  let b : Fin (m + 2) → Bool := fun i => (w₁[i.1]'(by rw [hlen₁]; exact i.2)).1
  let α : Fin (m + 2) → Fin d := fun i => (w₁[i.1]'(by rw [hlen₁]; exact i.2)).2.1
  let f : Fin (m + 2) → TestFn4D := fun i => (w₁[i.1]'(by rw [hlen₁]; exact i.2)).2.2
  have hget_at (p₁ p₂ : Bool × Fin d × TestFn4D) (i : ℕ) (hi : i < (u ++ p₁ :: p₂ :: v).length) :
      (i = u.length → (u ++ p₁ :: p₂ :: v)[i] = p₁) ∧
      (i = u.length + 1 → (u ++ p₁ :: p₂ :: v)[i] = p₂) := by
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · rw [List.getElem_append_right (le_of_eq h0.symm)]
      have hsub : i - u.length = 0 := by omega
      simp only [hsub, List.getElem_cons_zero]
    · rw [List.getElem_append_right (by omega : u.length ≤ i)]
      have hsub : i - u.length = 1 := by omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
  have hidx (i : Fin w₂.length) :
      w₂[i.1] = w₁[(Equiv.swap k.castSucc k.succ (i.cast hlen₂)).1]'(by rw [hlen₁]; exact (Equiv.swap k.castSucc k.succ (i.cast hlen₂)).2) := by
    by_cases hlt : i.1 < u.length
    · have hne1 : i.cast hlen₂ ≠ k.castSucc := fun h => by have := congr_arg Fin.val h; simp [k] at this; omega
      have hne2 : i.cast hlen₂ ≠ k.succ := fun h => by have := congr_arg Fin.val h; simp [k] at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      simp only [w₁, w₂, Fin.val_cast, List.getElem_append_left hlt]
    · by_cases heq : i.1 = u.length
      · rw [show i.cast hlen₂ = k.castSucc from Fin.ext heq, Equiv.swap_apply_left]
        exact ((hget_at _ _ i.1 i.2).1 heq).trans ((hget_at _ _ k.succ.1 (by rw [hlen₁]; exact k.succ.2)).2 rfl).symm
      · by_cases heq1 : i.1 = u.length + 1
        · rw [show i.cast hlen₂ = k.succ from Fin.ext heq1, Equiv.swap_apply_right]
          exact ((hget_at _ _ i.1 i.2).2 heq1).trans ((hget_at _ _ k.castSucc.1 (by rw [hlen₁]; exact k.castSucc.2)).1 rfl).symm
        · have hne1 : i.cast hlen₂ ≠ k.castSucc := fun h => heq (congr_arg Fin.val h)
          have hne2 : i.cast hlen₂ ≠ k.succ := fun h => heq1 (congr_arg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          have hge : u.length ≤ i.1 := by omega
          obtain ⟨r, hr⟩ : ∃ r, i.1 - u.length = r + 2 := ⟨i.1 - u.length - 2, by omega⟩
          have hL : w₂[i.1] = v[r]'(by have := i.2; simp [w₂] at this; omega) := by
            dsimp only [w₂]; rw [List.getElem_append_right hge]; simp only [hr, List.getElem_cons_succ]
          have hR : w₁[(i.cast hlen₂).1]'(by rw [hlen₁]; exact (i.cast hlen₂).2) = v[r]'(by have := i.2; simp [w₂] at this; omega) := by
            dsimp only [w₁, Fin.val_cast]; rw [List.getElem_append_right hge]; simp only [hr, List.getElem_cons_succ]
          exact hL.trans hR.symm
  refine ⟨m, k, b, α, f,
    congrArg (fun p => p.2.2) ((hget_at _ _ k.castSucc.1 (by rw [hlen₁]; exact k.castSucc.2)).1 rfl),
    congrArg (fun p => p.2.2) ((hget_at _ _ k.succ.1 (by rw [hlen₁]; exact k.succ.2)).2 rfl),
    evalWordDist_eq_of_len_eq S.W hlen₁ _ _ _ b α f (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    evalWordDist_eq_of_len_eq S.W hlen₂ _ _ _ _ _ _
      (fun i => congrArg Prod.fst (hidx i))
      (fun i => congrArg (fun p => p.2.1) (hidx i))
      (fun i => congrArg (fun p => p.2.2) (hidx i))⟩

lemma DistSpacelikeComm.evalWord_swap {d : ℕ} {ρ : SpinorRep d} {S : WightmanDistSystem ρ}
    (hcomm : DistSpacelikeComm S) (u v : ReconWord d)
    {b₁ b₂ : Bool} {α₁ α₂ : Fin d} {f₁ f₂ : TestFn4D} (hsep : SpacelikeSeparated f₁ f₂) :
    evalWordDist S.W (u ++ (b₂, α₂, f₂) :: (b₁, α₁, f₁) :: v) =
      evalWordDist S.W (u ++ (b₁, α₁, f₁) :: (b₂, α₂, f₂) :: v) := by
  obtain ⟨_, k, b, α, f, hf1, hf2, h1, h2⟩ := evalWordDist_swap_data S u v b₁ b₂ α₁ α₂ f₁ f₂
  rw [h2, h1]; exact hcomm k b α f (by rwa [hf1, hf2])

lemma DistSpacelikeAnticomm.evalWord_swap {d : ℕ} {ρ : SpinorRep d} {S : WightmanDistSystem ρ}
    (hanti : DistSpacelikeAnticomm S) (u v : ReconWord d)
    {b₁ b₂ : Bool} {α₁ α₂ : Fin d} {f₁ f₂ : TestFn4D} (hsep : SpacelikeSeparated f₁ f₂) :
    evalWordDist S.W (u ++ (b₂, α₂, f₂) :: (b₁, α₁, f₁) :: v) =
      -evalWordDist S.W (u ++ (b₁, α₁, f₁) :: (b₂, α₂, f₂) :: v) := by
  obtain ⟨_, k, b, α, f, hf1, hf2, h1, h2⟩ := evalWordDist_swap_data S u v b₁ b₂ α₁ α₂ f₁ f₂
  rw [h2, h1]; exact hanti k b α f (by rwa [hf1, hf2])

/-! ### Section 4: Extracting a `WightmanDistSystem` from any `StandardWightmanField4D` -/

lemma inner_evalPureStarWord_wordAdj {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (w₁ w₂ : ReconWord d) :
    ⟪(evalPureStarWord F w₁ : H), (evalPureStarWord F w₂ : H)⟫_ℂ =
      ⟪F.Ω, (evalPureStarWord F (wordAdj w₁ ++ w₂) : H)⟫_ℂ := by
  induction w₁ generalizing w₂ with
  | nil => simp [wordAdj, evalPureStarWord]
  | cons p w₁' ih =>
    rcases p with ⟨b, α, f⟩
    simp only [evalPureStarWord, wordAdj_cons, List.append_assoc, List.singleton_append]
    have hadj (ψ χ : F.domain) :
        ⟪(pureFieldOrAdj F b α f ψ : H), (χ : H)⟫_ℂ =
          ⟪(ψ : H), (pureFieldOrAdj F (!b) α (conjTestFn f) χ : H)⟫_ℂ := by
      cases b
      · exact F.field_adj_inner α f ψ χ
      · rw [← inner_conj_symm, ← inner_conj_symm (x := (ψ : H))]; congr 1
        have h := F.field_adj_inner α (conjTestFn f) χ ψ
        have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
        rw [hcc] at h; exact h.symm
    rw [hadj]; exact ih ((!b, α, conjTestFn f) :: w₂)

lemma evalWordDist_wightmanDist {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (w : ReconWord d) :
    evalWordDist (wightmanDist F) w = ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D w : H)⟫_ℂ := by
  unfold evalWordDist
  rw [wightmanDist_prodSchwartz]
  have hw : (List.ofFn fun k : Fin w.length => (w[k.1].1, w[k.1].2.1, w[k.1].2.2)) = w :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp only [List.getElem_ofFn]
  rw [hw]

/-- Every `StandardWightmanField4D` induces a `WightmanDistSystem` via `wightmanDist F`. -/
def toWightmanDistSystem {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) : WightmanDistSystem ρ where
  W := fun b α => wightmanDist F b α
  norm_zero := by
    rw [wightmanDist_prodSchwartz]
    change ⟪F.Ω, F.Ω⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, F.Ω_norm]; norm_num
  poincare_cov := fun b α g Φ => wightmanDist_poincare_covariant F b α g Φ
  hermitian := fun b α f => by
    rw [wightmanDist_prodSchwartz, wightmanDist_prodSchwartz]
    change starRingEnd ℂ ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)⟫_ℂ = _
    rw [inner_conj_symm]
    change ⟪(evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H),
      (evalPureStarWord F.toPureWightmanField4D [] : H)⟫_ℂ = _
    rw [inner_evalPureStarWord_wordAdj, List.append_nil, wordAdj_ofFn]
  positivity := fun N w c => by
    dsimp only
    have hsum : (∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j * evalWordDist (wightmanDist F) (wordAdj (w i) ++ w j)) =
        ((‖∑ i : Fin N, c i • (evalPureStarWord F.toPureWightmanField4D (w i) : H)‖ ^ 2 : ℝ) : ℂ) := by
      rw [show ((‖∑ i : Fin N, c i • (evalPureStarWord F.toPureWightmanField4D (w i) : H)‖ ^ 2 : ℝ) : ℂ) =
          ⟪∑ i : Fin N, c i • (evalPureStarWord F.toPureWightmanField4D (w i) : H),
            ∑ j : Fin N, c j • (evalPureStarWord F.toPureWightmanField4D (w j) : H)⟫_ℂ by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, inner_evalPureStarWord_wordAdj,
        evalWordDist_wightmanDist, Complex.star_def, mul_assoc]
    rw [hsum, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, sq_nonneg _⟩
  spectral_support := fun b α => wightmanDiffDist_fourierSupport F b α

private lemma evalPureStarWord_swap_sign {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (ε : ℂ)
    (hloc : ∀ (b₁ b₂ : Bool) (α₁ α₂ : Fin d) (f₁ f₂ : TestFn4D), SpacelikeSeparated f₁ f₂ →
      ∀ ψ : F.domain,
        pureFieldOrAdj F b₂ α₂ f₂ (pureFieldOrAdj F b₁ α₁ f₁ ψ) =
          ε • pureFieldOrAdj F b₁ α₁ f₁ (pureFieldOrAdj F b₂ α₂ f₂ ψ)) :
    ∀ {n : ℕ} (k : Fin (n + 1)) (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → Fin d)
      (f : Fin (n + 2) → TestFn4D),
      SpacelikeSeparated (f k.castSucc) (f k.succ) →
      evalPureStarWord F (List.ofFn fun i => (b (Equiv.swap k.castSucc k.succ i),
        α (Equiv.swap k.castSucc k.succ i), f (Equiv.swap k.castSucc k.succ i))) =
      ε • evalPureStarWord F (List.ofFn fun i => (b i, α i, f i))
  | 0, k, b, α, f => fun hsep => by
    have hk : k = 0 := Fin.eq_zero k; subst hk
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [evalPureStarWord, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hloc (b 0) (b 1) (α 0) (α 1) (f 0) (f 1) (by simpa using hsep) ⟨F.Ω, F.Ω_mem_domain⟩
  | n + 1, k, b, α, f => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · intro hsep
      conv_lhs => rw [List.ofFn_succ, List.ofFn_succ]
      conv_rhs => rw [List.ofFn_succ, List.ofFn_succ]
      simp only [evalPureStarWord, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      have htail (i : Fin (n + 1)) : Equiv.swap (0 : Fin (n + 3)) 1 i.succ.succ = i.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by intro h; have := congr_arg Fin.val h; simp at this)
      simp only [htail]
      exact hloc (b 0) (b 1) (α 0) (α 1) (f 0) (f 1) (by simpa using hsep) _
    · intro hsep
      conv_lhs => rw [List.ofFn_succ]
      conv_rhs => rw [List.ofFn_succ]
      simp only [evalPureStarWord]
      have h0 : Equiv.swap k'.succ.castSucc k'.succ.succ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by intro h; have := congr_arg Fin.val h; simp at this)
          (Fin.succ_ne_zero _).symm
      have htail (i : Fin (n + 2)) :
          Equiv.swap k'.succ.castSucc k'.succ.succ i.succ = (Equiv.swap k'.castSucc k'.succ i).succ := by
        by_cases h1 : i = k'.castSucc
        · subst h1; simp [Fin.castSucc_succ]
        · by_cases h2 : i = k'.succ
          · subst h2; simp [Fin.castSucc_succ]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
            · intro h; exact h1 (Fin.succ_injective _ (by simpa [Fin.castSucc_succ] using h))
            · intro h; exact h2 (Fin.succ_injective _ h)
      simp only [h0, htail]
      rw [evalPureStarWord_swap_sign F ε hloc k' (fun i => b i.succ) (fun i => α i.succ)
        (fun i => f i.succ) (by simpa [Fin.castSucc_succ] using hsep), map_smul]

theorem toWightmanDistSystem_comm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : PureStarOpSpacelikeComm F.toPureWightmanField4D) :
    DistSpacelikeComm (toWightmanDistSystem F) := fun k b α f hsep => by
  change wightmanDist F _ _ (prodSchwartz _) = wightmanDist F b α (prodSchwartz f)
  rw [wightmanDist_prodSchwartz, wightmanDist_prodSchwartz]
  have h := evalPureStarWord_swap_sign F.toPureWightmanField4D 1
    (fun b₁ b₂ α₁ α₂ f₁ f₂ hs ψ => by
      rw [one_smul]; exact (sub_eq_zero.mp (hcomm b₁ b₂ α₁ α₂ f₁ f₂ hs ψ)).symm) k b α f hsep
  rw [one_smul] at h
  exact congrArg (fun v : F.domain => ⟪F.Ω, (v : H)⟫_ℂ) h

theorem toWightmanDistSystem_anticomm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hanti : PureStarOpSpacelikeAnticomm F.toPureWightmanField4D) :
    DistSpacelikeAnticomm (toWightmanDistSystem F) := fun k b α f hsep => by
  change wightmanDist F _ _ (prodSchwartz _) = -wightmanDist F b α (prodSchwartz f)
  rw [wightmanDist_prodSchwartz, wightmanDist_prodSchwartz, ← inner_neg_right]
  have h := evalPureStarWord_swap_sign F.toPureWightmanField4D (-1)
    (fun b₁ b₂ α₁ α₂ f₁ f₂ hs ψ => by
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right (hanti b₁ b₂ α₁ α₂ f₁ f₂ hs ψ)) k b α f hsep
  rw [neg_one_smul] at h
  exact congrArg (fun v : F.domain => ⟪F.Ω, (v : H)⟫_ℂ) h

end
end SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
