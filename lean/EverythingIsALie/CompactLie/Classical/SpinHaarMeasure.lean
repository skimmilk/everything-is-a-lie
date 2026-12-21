/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SpinGroupClifford
import EverythingIsALie.CompactLie.Classical.SOOddConjugacy
import Mathlib.MeasureTheory.Group.Integral

/-!
# All-Dimension Compact `Spin(n)` Topology, Normalized Haar Measure, and Double-Cover Pushforward

Equips `CompactSpin n` (`n : ℕ`) with its canonical compact topological-group structure and
Mathlib normalized bi-invariant Haar probability measure, and relates it to `CompactSO n`
across `spinCoverHom n : CompactSpin n →* CompactSO n`:

1. `Module.Finite ℝ (Cl n)`, canonical finite-dimensional topological-ring structure on `Cl n`,
   `IsTopologicalGroup`/`T2Space`/`SecondCountableTopology`/`CompactSpace (CompactSpin n)`
   (via length-bounded Cartan–Dieudonné factorizations), and `Continuous (spinCoverHom n)`.
2. Normalized bi-invariant Haar probability measure `compactSpinHaarMeasure n`, uniqueness,
   exact double-cover pushforward `Measure.map (spinCoverHom n) (compactSpinHaarMeasure n) =
   compactSOHaarMeasure n`, and exact Haar pullback integral identity.
3. Exact `ℤ₂`-center averaging identity for `spinNegOne n hn`, unconditional Haar vanishing and
   spinor-vs-tensor orthogonality for odd functions, and continuous descent `spinEvenDescent` /
   `spinEvenProject` to `CompactSO n`.
-/

namespace EverythingIsALie.CompactLie.SpinHaar

open scoped Matrix BigOperators ENNReal Topology
open MeasureTheory TopologicalSpace CliffordAlgebra
open CompactSpin (E Cl clι CompactSpin spinPair spinCoverHom spinCoverHom_spec spinCoverHom_spinPair
  spinCoverHom_surjective spinCoverHom_spinGivens_basisVec spinGivens spinNegOne spinNegOne_sq
  spinNegOne_center ker_spinCoverHom clι_injective algebraMap_cl_injective ι_mul_ι_unit
  ι_basisVec_anticomm reflectMat reflectMat_mulVec reflectMat_mul_self reflectMat_mem_orthogonal
  reflectMat_det reflectPairSO dot_basisVec_self dot_basisVec_ne)

noncomputable section

/-! ### 1. Finite-Dimensional Topology on `Cl n` and Topological-Group Structure on `CompactSpin n` -/

private def clSubsetProd {n : ℕ} (L : List (Fin n)) (b : Fin n → Bool) : Cl n :=
  (L.map (fun j => if b j then clι n (CompactSpin.basisVec j) else (1 : Cl n))).prod
private def clBasisElem (n : ℕ) (b : Fin n → Bool) : Cl n := clSubsetProd (List.finRange n) b
private lemma clSubsetProd_congr {n : ℕ} (L : List (Fin n)) {b₁ b₂ : Fin n → Bool}
    (h : ∀ j ∈ L, b₁ j = b₂ j) : clSubsetProd L b₁ = clSubsetProd L b₂ := by
  unfold clSubsetProd; congr 1; exact List.map_congr_left fun j hj => by rw [h j hj]
private lemma clSubsetProd_false {n : ℕ} (L : List (Fin n)) : clSubsetProd L (fun _ => false) = 1 := by
  induction L with | nil => simp [clSubsetProd] | cons a t _ => simp [clSubsetProd]
private lemma ι_basisVec_mul_clSubsetProd {n : ℕ} (i : Fin n) :
    ∀ (L : List (Fin n)), L.Nodup → i ∈ L → ∀ (b : Fin n → Bool),
      ∃ s : ℝ, clι n (CompactSpin.basisVec i) * clSubsetProd L b =
        s • clSubsetProd L (Function.update b i (!b i))
  | [], _, hi, _ => absurd hi List.not_mem_nil
  | a :: t, hnd, hi, b => by
    obtain ⟨hat, htn⟩ := List.nodup_cons.mp hnd
    by_cases hai : a = i
    · subst hai
      have ht_eq : clSubsetProd t (Function.update b a (!b a)) = clSubsetProd t b :=
        clSubsetProd_congr t fun j hj => Function.update_of_ne (fun (h : j = a) => hat (h ▸ hj)) _ _
      cases hba : b a
      · rw [hba, Bool.not_false] at ht_eq; refine ⟨1, ?_⟩
        simp only [clSubsetProd, List.map_cons, List.prod_cons, hba, Bool.false_eq_true, ↓reduceIte,
          one_mul, Function.update_self, Bool.not_false, one_smul]
        change clι n (CompactSpin.basisVec a) * clSubsetProd t b =
          clι n (CompactSpin.basisVec a) * clSubsetProd t (Function.update b a true)
        rw [ht_eq]
      · rw [hba, Bool.not_true] at ht_eq; refine ⟨-1, ?_⟩
        simp only [clSubsetProd, List.map_cons, List.prod_cons, hba, ↓reduceIte,
          Function.update_self, Bool.not_true, Bool.false_eq_true, one_mul, neg_one_smul]
        change clι n (CompactSpin.basisVec a) * (clι n (CompactSpin.basisVec a) * clSubsetProd t b) =
          -clSubsetProd t (Function.update b a false)
        rw [← mul_assoc, ι_mul_ι_unit (dot_basisVec_self a), neg_one_mul, ht_eq]
    · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      obtain ⟨s, hs⟩ := ι_basisVec_mul_clSubsetProd i t htn hit b
      have hba_upd : Function.update b i (!b i) a = b a := Function.update_of_ne hai _ _
      cases hba : b a
      · exact ⟨s, by simp only [clSubsetProd, List.map_cons, List.prod_cons, hba_upd, hba,
          Bool.false_eq_true, ↓reduceIte, one_mul]; exact hs⟩
      · refine ⟨-s, ?_⟩
        simp only [clSubsetProd, List.map_cons, List.prod_cons, hba_upd, hba, ↓reduceIte]
        change clι n (CompactSpin.basisVec i) * (clι n (CompactSpin.basisVec a) * clSubsetProd t b) =
          (-s) • (clι n (CompactSpin.basisVec a) * clSubsetProd t (Function.update b i (!b i)))
        rw [← mul_assoc, ι_basisVec_anticomm (Ne.symm hai), neg_mul, mul_assoc, hs, mul_smul_comm, neg_smul]

/-- Every finite-dimensional Euclidean Clifford algebra `Cl n` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteCl (n : ℕ) : Module.Finite ℝ (Cl n) := by
  let S : Submodule ℝ (Cl n) := Submodule.span ℝ (Set.range (clBasisElem n))
  have h1 : (1 : Cl n) ∈ S := by
    rw [← clSubsetProd_false (List.finRange n)]; exact Submodule.subset_span ⟨fun _ => false, rfl⟩
  have hbasis_mul : ∀ (i : Fin n) {x : Cl n}, x ∈ S → clι n (CompactSpin.basisVec i) * x ∈ S := fun i x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      obtain ⟨s, hs⟩ := ι_basisVec_mul_clSubsetProd i (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i) b
      rw [clBasisElem, hs]; exact S.smul_mem s (Submodule.subset_span ⟨Function.update b i (!b i), rfl⟩)
    | zero => simp
    | add _ _ _ _ ihy ihz => rw [mul_add]; exact S.add_mem ihy ihz
    | smul r _ _ ihy => rw [mul_smul_comm]; exact S.smul_mem r ihy
  have hvec_mul : ∀ (v : E n) {x : Cl n}, x ∈ S → clι n v * x ∈ S := fun v x hx => by
    have hv : v = ∑ i : Fin n, v i • CompactSpin.basisVec i := by
      ext j; simp [CompactSpin.basisVec, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, Finset.sum_mul]
    exact Submodule.sum_mem S fun i _ => by rw [map_smul, smul_mul_assoc]; exact S.smul_mem (v i) (hbasis_mul i hx)
  have hall : ∀ x : Cl n, x ∈ S := fun x => by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r h1
    | add _ _ ihy ihz => exact S.add_mem ihy ihz
    | ι_mul _ v ihy => exact hvec_mul v ihy
  have htop : (⊤ : Submodule ℝ (Cl n)) = S := eq_top_iff.mpr (fun x _ => hall x) |>.symm
  exact ⟨by rw [htop]; exact Submodule.fg_span (Set.finite_range (clBasisElem n))⟩

/-- Canonical coordinate equivalence `Cl n ≃ₗ[ℝ] (Fin d → ℝ)` and finite-dimensional topology on `Cl n`. -/
def clCoordEquiv (n : ℕ) : Cl n ≃ₗ[ℝ] (Fin (Module.finrank ℝ (Cl n)) → ℝ) := (Module.finBasis ℝ (Cl n)).equivFun
instance instTopologicalSpaceCl (n : ℕ) : TopologicalSpace (Cl n) := TopologicalSpace.induced (clCoordEquiv n) inferInstance
def clCoordHomeo (n : ℕ) : Cl n ≃ₜ (Fin (Module.finrank ℝ (Cl n)) → ℝ) where
  toEquiv := (clCoordEquiv n).toEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    rw [show (clCoordEquiv n : Cl n → _) ∘ (clCoordEquiv n).toEquiv.invFun = id from funext (clCoordEquiv n).apply_symm_apply]
    exact continuous_id
instance instT2SpaceCl (n : ℕ) : T2Space (Cl n) := (clCoordHomeo n).symm.t2Space
instance instSecondCountableTopologyCl (n : ℕ) : SecondCountableTopology (Cl n) := (clCoordHomeo n).isInducing.secondCountableTopology
instance instContinuousAddCl (n : ℕ) : ContinuousAdd (Cl n) :=
  ⟨continuous_induced_rng.mpr <| by
    change Continuous (fun p : Cl n × Cl n => clCoordEquiv n (p.1 + p.2))
    simp_rw [map_add]; exact ((clCoordHomeo n).continuous.comp continuous_fst).add ((clCoordHomeo n).continuous.comp continuous_snd)⟩
instance instContinuousNegCl (n : ℕ) : ContinuousNeg (Cl n) :=
  ⟨continuous_induced_rng.mpr <| by
    change Continuous (fun x : Cl n => clCoordEquiv n (-x)); simp_rw [map_neg]; exact (clCoordHomeo n).continuous.neg⟩
instance instContinuousSMulCl (n : ℕ) : ContinuousSMul ℝ (Cl n) :=
  ⟨continuous_induced_rng.mpr <| by
    change Continuous (fun p : ℝ × Cl n => clCoordEquiv n (p.1 • p.2))
    simp_rw [map_smul]; exact continuous_fst.smul ((clCoordHomeo n).continuous.comp continuous_snd)⟩

/-- Every `ℝ`-linear map out of `Cl n` into a real topological vector space is continuous. -/
theorem continuous_linearMap_of_cl {n : ℕ} {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y] (L : Cl n →ₗ[ℝ] Y) : Continuous L := by
  let b := Module.finBasis ℝ (Cl n)
  have hfun : (L : Cl n → Y) = fun x => ∑ a, clCoordEquiv n x a • L (b a) := funext fun x => by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
  rw [hfun]; exact continuous_finsetSum _ fun a _ => ((continuous_apply a).comp (clCoordHomeo n).continuous).smul continuous_const

instance instContinuousMulCl (n : ℕ) : ContinuousMul (Cl n) := by
  refine ⟨continuous_induced_rng.mpr <| continuous_pi fun i => ?_⟩
  let b := Module.finBasis ℝ (Cl n)
  have hfun : (fun p : Cl n × Cl n => clCoordEquiv n (p.1 * p.2) i) =
      fun p => ∑ a, ∑ c, clCoordEquiv n p.1 a * clCoordEquiv n p.2 c * clCoordEquiv n (b a * b c) i := by
    funext ⟨x, y⟩
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, clCoordEquiv, Module.Basis.equivFun_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  change Continuous (fun p : Cl n × Cl n => clCoordEquiv n (p.1 * p.2) i); rw [hfun]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
    ((((continuous_apply a).comp ((clCoordHomeo n).continuous.comp continuous_fst)).mul
      ((continuous_apply c).comp ((clCoordHomeo n).continuous.comp continuous_snd))).mul continuous_const)

instance instIsTopologicalRingCl (n : ℕ) : IsTopologicalRing (Cl n) where

/-- Continuity of the canonical Clifford vector inclusion `clι n : E n →ₗ[ℝ] Cl n`. -/
theorem continuous_clι (n : ℕ) : Continuous (clι n) := by
  have hfun : (clι n : E n → Cl n) = fun v => ∑ i : Fin n, v i • clι n (CompactSpin.basisVec i) := funext fun v => by
    have hv : v = ∑ i : Fin n, v i • CompactSpin.basisVec i := by ext j; simp [CompactSpin.basisVec, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [hfun]; exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul (continuous_const : Continuous fun _ : E n => clι n (CompactSpin.basisVec i))

instance instT2SpaceClUnits (n : ℕ) : T2Space (Cl n)ˣ := Units.isEmbedding_embedProduct.t2Space
instance instSecondCountableTopologyClUnits (n : ℕ) : SecondCountableTopology (Cl n)ˣ := by
  have : SecondCountableTopology (Cl n)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
instance instIsTopologicalGroupCompactSpin (n : ℕ) : IsTopologicalGroup (CompactSpin n) := inferInstance
instance instT2SpaceCompactSpin (n : ℕ) : T2Space (CompactSpin n) := inferInstance
instance instSecondCountableTopologyCompactSpin (n : ℕ) : SecondCountableTopology (CompactSpin n) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
lemma continuous_compactSpin_val (n : ℕ) : Continuous (fun g : CompactSpin n => g.1.val) := Units.continuous_val.comp continuous_subtype_val
lemma continuous_compactSpin_inv (n : ℕ) : Continuous (fun g : CompactSpin n => g.1.inv) := (Units.continuous_val.comp continuous_inv).comp continuous_subtype_val

/-- Continuity of `spinCoverHom n : CompactSpin n →* CompactSO n` in every dimension `n`. -/
theorem continuous_spinCoverHom (n : ℕ) : Continuous (spinCoverHom n) := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (clι n) (LinearMap.ker_eq_bot.mpr (clι_injective n))
  have hπ_apply : ∀ w : E n, π (clι n w) = w := fun w => LinearMap.congr_fun hπ w
  refine continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun g : CompactSpin n => (spinCoverHom n g).1.1 i j)
  have hentry : (fun g : CompactSpin n => (spinCoverHom n g).1.1 i j) =
      fun g => π (g.1.val * clι n (CompactSpin.basisVec j) * g.1.inv) i := funext fun g => by
    rw [spinCoverHom_spec g (CompactSpin.basisVec j), hπ_apply]; simp [CompactSpin.basisVec, Matrix.mulVec_single]
  rw [hentry]
  exact (continuous_apply i).comp <| (continuous_linearMap_of_cl π).comp <|
    (((continuous_compactSpin_val n).mul continuous_const).mul (continuous_compactSpin_inv n))

/-! ### 2. Compactness of `CompactSpin n` via Length-Bounded Cartan–Dieudonné Factorizations -/

/-- The unit sphere `S^{n-1} = {u : E n // u ⬝ᵥ u = 1}`. -/
abbrev UnitSphere (n : ℕ) := {u : E n // CompactSpin.dot u u = 1}

instance instCompactSpaceUnitSphere (n : ℕ) : CompactSpace (UnitSphere n) := by
  have hcl : IsClosed {u : E n | CompactSpin.dot u u = 1} :=
    isClosed_singleton.preimage (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
  refine isCompact_iff_compactSpace.mp <|
    ((isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hcl) fun u hu i _ => ?_
  have hle : (u i) ^ 2 ≤ 1 := (show ∑ j : Fin n, (u j) ^ 2 = 1 by simpa [CompactSpin.dot, dotProduct, sq] using hu) ▸
    Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma continuous_spinPair (n : ℕ) : Continuous (fun p : UnitSphere n × UnitSphere n => spinPair p.1.2 p.2.2) :=
  continuous_induced_rng.mpr <| Units.isInducing_embedProduct.continuous_iff.mpr <| Continuous.prodMk
    (((continuous_clι n).comp (continuous_subtype_val.comp continuous_fst)).mul ((continuous_clι n).comp (continuous_subtype_val.comp continuous_snd)))
    (MulOpposite.continuous_op.comp (((continuous_clι n).comp (continuous_subtype_val.comp continuous_snd)).mul ((continuous_clι n).comp (continuous_subtype_val.comp continuous_fst))))

private lemma orthogonal_prod_reflections_le {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ L : List (UnitSphere n), L.length ≤ n ∧ (L.map (fun u => reflectMat u.1)).prod * O = 1 := by
  have hpres : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      ∀ x y : E n, CompactSpin.dot (M *ᵥ x) (M *ᵥ y) = CompactSpin.dot x y := fun hM x y => by
    rw [Matrix.mem_orthogonalGroup_iff'] at hM
    rw [CompactSpin.dot, CompactSpin.dot, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hM, Matrix.vecMul_one]
  let S : Matrix (Fin n) (Fin n) ℝ → Finset (Fin n) := fun M => Finset.univ.filter (fun i => M *ᵥ CompactSpin.basisVec i ≠ CompactSpin.basisVec i)
  suffices ∀ m (M : Matrix (Fin n) (Fin n) ℝ), M ∈ Matrix.orthogonalGroup (Fin n) ℝ → (S M).card ≤ m →
      ∃ L : List (UnitSphere n), L.length ≤ m ∧ (L.map (fun u => reflectMat u.1)).prod * M = 1 from
    this n O hO ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  intro m; induction m with
  | zero =>
    intro M _ hcard; refine ⟨[], le_rfl, ?_⟩; rw [List.map_nil, List.prod_nil, one_mul]; ext i j
    have hMj : M *ᵥ CompactSpin.basisVec j = CompactSpin.basisVec j := by
      have hj : j ∉ S M := by rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]; simp
      simpa [S, Finset.mem_filter] using hj
    simpa [CompactSpin.basisVec, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun hMj i
  | succ m ih =>
    intro M hM hcard
    by_cases hempty : S M = ∅
    · obtain ⟨L, hlen, hL⟩ := ih M hM (by simp [hempty]); exact ⟨L, hlen.trans (Nat.le_succ m), hL⟩
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      set v := M *ᵥ CompactSpin.basisVec i; set w := v - CompactSpin.basisVec i
      have hww : 0 < CompactSpin.dot w w := by
        obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by by_contra h; push Not at h; exact sub_ne_zero.mpr (Finset.mem_filter.mp hi).2 (funext h)
        exact Finset.sum_pos' (fun j _ => mul_self_nonneg (w j)) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
      set r := Real.sqrt (CompactSpin.dot w w); have hr : 0 < r := Real.sqrt_pos.mpr hww; have hr2 : r * r = CompactSpin.dot w w := Real.mul_self_sqrt (le_of_lt hww)
      set u := r⁻¹ • w
      have hu : CompactSpin.dot u u = 1 := by
        simp only [u, CompactSpin.dot, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        change r⁻¹ * (r⁻¹ * CompactSpin.dot w w) = 1; rw [← hr2]; field_simp [ne_of_gt hr]
      have hvv : CompactSpin.dot v v = 1 := by simpa [v, dot_basisVec_self] using hpres hM (CompactSpin.basisVec i) (CompactSpin.basisVec i)
      have h2wv : 2 * CompactSpin.dot w v = CompactSpin.dot w w := by
        simp only [w, CompactSpin.dot, sub_dotProduct, dotProduct_sub, dotProduct_comm (CompactSpin.basisVec i) v]; change 2 * (CompactSpin.dot v v - CompactSpin.dot v (CompactSpin.basisVec i)) = CompactSpin.dot v v - CompactSpin.dot v (CompactSpin.basisVec i) - (CompactSpin.dot v (CompactSpin.basisVec i) - CompactSpin.dot (CompactSpin.basisVec i) (CompactSpin.basisVec i)); rw [hvv, dot_basisVec_self]; ring
      have hrefl_v : CompactSpin.reflect u v = CompactSpin.basisVec i := by
        simp only [CompactSpin.reflect, u, CompactSpin.dot, smul_dotProduct, smul_eq_mul]
        change v - (2 * (r⁻¹ * CompactSpin.dot w v)) • (r⁻¹ • w) = CompactSpin.basisVec i
        rw [show 2 * (r⁻¹ * CompactSpin.dot w v) = r⁻¹ * (2 * CompactSpin.dot w v) by ring, h2wv, ← hr2, smul_smul, show r⁻¹ * (r * r) * r⁻¹ = 1 by field_simp [ne_of_gt hr], one_smul]; simp [w]
      have hsub : S (reflectMat u * M) ⊂ S M := Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => by
        by_contra hjM; have hMj : M *ᵥ CompactSpin.basisVec j = CompactSpin.basisVec j := by simpa [S, Finset.mem_filter] using hjM
        have hji : j ≠ i := fun h => hjM (h ▸ hi)
        have hdot_wj : CompactSpin.dot w (CompactSpin.basisVec j) = 0 := by
          simp only [w, CompactSpin.dot, sub_dotProduct]; change CompactSpin.dot v (CompactSpin.basisVec j) - CompactSpin.dot (CompactSpin.basisVec i) (CompactSpin.basisVec j) = 0
          rw [show CompactSpin.dot v (CompactSpin.basisVec j) = CompactSpin.dot (M *ᵥ CompactSpin.basisVec i) (M *ᵥ CompactSpin.basisVec j) by rw [hMj], hpres hM, dot_basisVec_ne hji.symm, sub_self]
        exact (Finset.mem_filter.mp hj).2 (by
          rw [← Matrix.mulVec_mulVec, hMj, reflectMat_mulVec, CompactSpin.reflect]; simp only [u, CompactSpin.dot, smul_dotProduct, smul_eq_mul]
          change CompactSpin.basisVec j - (2 * (r⁻¹ * CompactSpin.dot w (CompactSpin.basisVec j))) • u = CompactSpin.basisVec j; rw [hdot_wj]; simp),
        fun heq => (Finset.mem_filter.mp (heq ▸ hi : i ∈ S (reflectMat u * M))).2 (by rw [← Matrix.mulVec_mulVec, reflectMat_mulVec]; exact hrefl_v)⟩
      obtain ⟨L, hlen, hL⟩ := ih (reflectMat u * M) (Submonoid.mul_mem _ (reflectMat_mem_orthogonal hu) hM) (Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub) hcard))
      exact ⟨L ++ [⟨u, hu⟩], by simp; omega, by simpa [List.map_append, List.prod_append, mul_assoc] using hL⟩

private def pairListOfEven {n : ℕ} : List (UnitSphere n) → List (UnitSphere n × UnitSphere n)
  | [] => [] | [_] => [] | a :: b :: t => (a, b) :: pairListOfEven t
private lemma pairListOfEven_length {n : ℕ} : ∀ L : List (UnitSphere n), (pairListOfEven L).length ≤ L.length
  | [] => le_rfl | [_] => Nat.zero_le 1 | _ :: _ :: t => by simp only [pairListOfEven, List.length_cons]; have := pairListOfEven_length t; omega
private lemma pairListOfEven_cover {n : ℕ} : ∀ L : List (UnitSphere n), Even L.length →
    (spinCoverHom n ((pairListOfEven L).map fun p => spinPair p.1.2 p.2.2).prod).1.1 = (L.map fun u => reflectMat u.1).prod
  | [], _ => by rw [pairListOfEven, List.map_nil, List.prod_nil, map_one]; rfl
  | [_], h => absurd h (by simp [Nat.not_even_one])
  | a :: b :: t, h => by
    have ht : Even t.length := by rcases h with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk; omega⟩
    simp only [pairListOfEven, List.map_cons, List.prod_cons, map_mul, spinCoverHom_spinPair]
    change (reflectPairSO a.2 b.2).1.1 * _ = _; rw [pairListOfEven_cover t ht]; simp [reflectPairSO, mul_assoc]

private lemma spin_compact_of_ge_two {n : ℕ} (hn : 2 ≤ n) : CompactSpace (CompactSpin n) := by
  let F : Bool × (Fin n → UnitSphere n × UnitSphere n) → CompactSpin n := fun x =>
    (if x.1 then spinNegOne n hn else 1) * ((List.finRange n).map (fun i => spinPair (x.2 i).1.2 (x.2 i).2.2)).prod
  have hF_cont : Continuous F := by
    have hprod : ∀ L : List (Fin n), Continuous (fun f : Fin n → UnitSphere n × UnitSphere n => (L.map (fun i => spinPair (f i).1.2 (f i).2.2)).prod) := fun L => by
      induction L with
      | nil => simpa using continuous_const
      | cons i t ih =>
        simp only [List.map_cons, List.prod_cons]
        exact ((continuous_spinPair n).comp (continuous_apply i)).mul ih
    exact ((continuous_of_discreteTopology (f := fun b : Bool => if b then spinNegOne n hn else (1 : CompactSpin n))).comp continuous_fst).mul
      ((hprod (List.finRange n)).comp continuous_snd)
  have hF_surj : Function.Surjective F := by
    have hrev : ∀ L : List (UnitSphere n), (L.map (fun u => reflectMat u.1)).prod * (L.reverse.map (fun u => reflectMat u.1)).prod = 1 := fun L => by
      induction L with | nil => simp | cons a t ih =>
        simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one]
        rw [mul_assoc (reflectMat a.1), ← mul_assoc (t.map _).prod, ih, one_mul, reflectMat_mul_self a.2]
    have hdetL : ∀ L : List (UnitSphere n), ((L.map (fun u => reflectMat u.1)).prod).det = (-1 : ℝ) ^ L.length := fun L => by
      induction L with | nil => simp | cons a t ih => rw [List.map_cons, List.prod_cons, List.length_cons, Matrix.det_mul, reflectMat_det a.2, ih, pow_succ']
    let e0 : UnitSphere n := ⟨CompactSpin.basisVec ⟨0, by omega⟩, dot_basisVec_self _⟩
    let ne0 : UnitSphere n := ⟨-CompactSpin.basisVec ⟨0, by omega⟩, by simp [CompactSpin.dot, dot_basisVec_self]⟩
    have hpad1 : spinPair e0.2 ne0.2 = 1 := Subtype.ext <| Units.ext <| by
      change clι n (CompactSpin.basisVec ⟨0, by omega⟩) * clι n (-CompactSpin.basisVec ⟨0, by omega⟩) = 1
      rw [map_neg, mul_neg, ι_mul_ι_unit (dot_basisVec_self _), neg_neg]
    intro g; set O : CompactSO n := spinCoverHom n g
    obtain ⟨L, hlen, hL⟩ := orthogonal_prod_reflections_le O.1.1 O.1.2
    have hOeq : O.1.1 = (L.reverse.map (fun u => reflectMat u.1)).prod := by
      have h1 := congrArg ((L.reverse.map (fun u => reflectMat u.1)).prod * ·) hL
      rwa [← mul_assoc, show (L.reverse.map (fun u => reflectMat u.1)).prod * (L.map (fun u => reflectMat u.1)).prod = 1 by simpa using hrev L.reverse, one_mul, mul_one] at h1
    have hdet : (-1 : ℝ) ^ L.reverse.length = 1 := by rw [← hdetL, ← hOeq]; exact O.2
    have heven : Even L.reverse.length := (Nat.even_or_odd _).resolve_right fun ho => by rw [Odd.neg_one_pow ho] at hdet; norm_num at hdet
    let P := pairListOfEven L.reverse
    have hPlen : P.length ≤ n := (pairListOfEven_length L.reverse).trans (by simpa using hlen)
    let Q := P ++ List.replicate (n - P.length) (e0, ne0)
    have hQlen : Q.length = n := by simp [Q]; omega
    let f : Fin n → UnitSphere n × UnitSphere n := fun i => Q[i.1]'(by omega)
    have hmap_eq : (List.finRange n).map f = Q := List.ext_getElem (by simp [hQlen]) fun i _ _ => by simp [f]
    have hprod_eq : ((List.finRange n).map (fun i => spinPair (f i).1.2 (f i).2.2)).prod = (P.map (fun p => spinPair p.1.2 p.2.2)).prod := by
      rw [show (List.finRange n).map (fun i => spinPair (f i).1.2 (f i).2.2) = ((List.finRange n).map f).map (fun p => spinPair p.1.2 p.2.2) by rw [List.map_map]; rfl,
        hmap_eq, show Q = P ++ List.replicate (n - P.length) (e0, ne0) from rfl, List.map_append, List.prod_append, List.map_replicate, hpad1, List.prod_replicate, one_pow, mul_one]
    set h : CompactSpin n := ((List.finRange n).map (fun i => spinPair (f i).1.2 (f i).2.2)).prod
    have hcov : spinCoverHom n (g * h⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one]; apply Subtype.ext; apply Subtype.ext
      change O.1.1 = (spinCoverHom n h).1.1
      rw [show h = (P.map (fun p => spinPair p.1.2 p.2.2)).prod from hprod_eq, pairListOfEven_cover L.reverse heven, hOeq]
    rcases (ker_spinCoverHom hn (g * h⁻¹)).mp hcov with h1 | hm1
    · exact ⟨(false, f), by simp [F, h, eq_of_mul_inv_eq_one h1]⟩
    · exact ⟨(true, f), by simp only [F, ↓reduceIte]; simpa [mul_assoc, h] using (congrArg (· * h) hm1).symm⟩
  exact ⟨by rw [← hF_surj.range_eq]; exact isCompact_range hF_cont⟩

/-- `CompactSpin n` is compact in every dimension `n : ℕ`. -/
instance instCompactSpaceCompactSpin (n : ℕ) : CompactSpace (CompactSpin n) := by
  by_cases hn2 : 2 ≤ n
  · exact spin_compact_of_ge_two hn2
  · interval_cases n
    · have : Subsingleton (CompactSpin 0) := ⟨fun a b => by
        have hbot : CompactSpin 0 = ⊥ := by rw [CompactSpin, Subgroup.closure_eq_bot_iff]; intro g ⟨u₁, _, h₁, _, _⟩; simp [CompactSpin.dot] at h₁
        exact Subtype.ext ((Subgroup.mem_bot.mp (hbot ▸ a.2)).trans (Subgroup.mem_bot.mp (hbot ▸ b.2)).symm)⟩
      exact Finite.compactSpace
    · classical
      have hne : (-1 : Cl 1) ≠ 1 := fun h => by
        have := algebraMap_cl_injective 1 (show algebraMap ℝ (Cl 1) (-1) = algebraMap ℝ (Cl 1) 1 by simpa using h); norm_num at this
      have hsub : ∀ g : CompactSpin 1, g.1.val = 1 ∨ g.1.val = -1 := fun g => by
        suffices ∀ x : (Cl 1)ˣ, x ∈ CompactSpin 1 → x.val = 1 ∨ x.val = -1 from this g.1 g.2
        intro x hx; induction hx using Subgroup.closure_induction with
        | mem _ hx =>
          rcases hx with ⟨u₁, u₂, h₁, h₂, hx⟩
          have hu (u : E 1) (hu : CompactSpin.dot u u = 1) : u = CompactSpin.basisVec 0 ∨ u = -CompactSpin.basisVec 0 := by
            rcases mul_self_eq_one_iff.mp (by simpa [CompactSpin.dot, dotProduct, Fin.sum_univ_one] using hu) with h | h
            · left; ext i; fin_cases i; simp [CompactSpin.basisVec, h]
            · right; ext i; fin_cases i; simp [CompactSpin.basisVec, h]
          rcases hu u₁ h₁ with rfl | rfl <;> rcases hu u₂ h₂ with rfl | rfl <;> simp [hx, ι_mul_ι_unit (dot_basisVec_self (0 : Fin 1))]
        | one => left; rfl
        | mul x y _ _ hx hy => change x.val * y.val = 1 ∨ x.val * y.val = -1; rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]
        | inv x _ hx =>
          change x.inv = 1 ∨ x.inv = -1; rcases hx with hx | hx
          · left; have := x.val_inv; rwa [hx, one_mul] at this
          · right; have := x.val_inv; rw [hx, neg_one_mul] at this; exact neg_eq_iff_eq_neg.mp this
      have : Finite (CompactSpin 1) := Finite.of_injective (f := fun g : CompactSpin 1 => if g.1.val = 1 then true else false) fun a b hab => by
        dsimp only at hab; apply Subtype.ext; apply Units.ext
        rcases hsub a with ha | ha <;> rcases hsub b with hb | hb
        · rw [ha, hb]
        · rw [if_pos ha, if_neg (hb.symm ▸ hne)] at hab; exact absurd hab (by decide)
        · rw [if_neg (ha.symm ▸ hne), if_pos hb] at hab; exact absurd hab (by decide)
        · rw [ha, hb]
      exact Finite.compactSpace

/-! ### 3. Normalized Bi-Invariant Haar Measure on `CompactSpin n` and Exact Double-Cover Pushforward -/

instance instMeasurableSpaceCompactSpin (n : ℕ) : MeasurableSpace (CompactSpin n) := borel (CompactSpin n)
instance instBorelSpaceCompactSpin (n : ℕ) : BorelSpace (CompactSpin n) := ⟨rfl⟩
private def compactSpinUnivPositiveCompact (n : ℕ) : PositiveCompacts (CompactSpin n) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
/-- The unique normalized bi-invariant Haar probability measure on `CompactSpin n`. -/
def compactSpinHaarMeasure (n : ℕ) : Measure (CompactSpin n) := Measure.haarMeasure (compactSpinUnivPositiveCompact n)
instance compactSpinHaarMeasure_isHaarMeasure (n : ℕ) : Measure.IsHaarMeasure (compactSpinHaarMeasure n) := Measure.isHaarMeasure_haarMeasure _
instance compactSpinHaarMeasure_isProbability (n : ℕ) : IsProbabilityMeasure (compactSpinHaarMeasure n) := ⟨Measure.haarMeasure_self⟩

/-- Uniqueness of the normalized Haar probability measure on `CompactSpin n`. -/
theorem compactSpinHaarMeasure_unique (n : ℕ) (μ : Measure (CompactSpin n)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = compactSpinHaarMeasure n := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (compactSpinHaarMeasure n)

instance compactSpinHaarMeasure_isMulRightInvariant (n : ℕ) : Measure.IsMulRightInvariant (compactSpinHaarMeasure n) := ⟨fun g => by
  let μ' : Measure (CompactSpin n) := Measure.map (· * g) (compactSpinHaarMeasure n)
  have : IsProbabilityMeasure μ' := ⟨by simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) (compactSpinHaarMeasure n)) = Measure.map (· * g) (compactSpinHaarMeasure n)
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable]
    change Measure.map (fun x : CompactSpin n => h * (x * g)) (compactSpinHaarMeasure n) = _
    rw [show (fun x : CompactSpin n => h * (x * g)) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact compactSpinHaarMeasure_unique n μ'⟩

/-- **Exact Double-Cover Haar Pushforward (`n : ℕ`):** `Measure.map (spinCoverHom n) μSpin = μSO`. -/
theorem map_spinCoverHom_haarMeasure (n : ℕ) :
    Measure.map (spinCoverHom n) (compactSpinHaarMeasure n) = compactSOHaarMeasure n := by
  let μ' : Measure (CompactSO n) := Measure.map (spinCoverHom n) (compactSpinHaarMeasure n)
  have hφ : Continuous (spinCoverHom n) := continuous_spinCoverHom n
  have hprob : IsProbabilityMeasure μ' := ⟨by rw [show μ' = Measure.map (spinCoverHom n) (compactSpinHaarMeasure n) from rfl, Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hL : Measure.IsMulLeftInvariant μ' := ⟨fun O => by
    obtain ⟨g, rfl⟩ := spinCoverHom_surjective n O
    change Measure.map (spinCoverHom n g * ·) (Measure.map (spinCoverHom n) (compactSpinHaarMeasure n)) = Measure.map (spinCoverHom n) (compactSpinHaarMeasure n)
    rw [Measure.map_map (continuous_const_mul (spinCoverHom n g)).measurable hφ.measurable,
      show (fun x => spinCoverHom n g * x) ∘ (spinCoverHom n : CompactSpin n → CompactSO n) = (spinCoverHom n : CompactSpin n → CompactSO n) ∘ (fun x => g * x) from funext fun x => (map_mul (spinCoverHom n) g x).symm,
      ← Measure.map_map hφ.measurable (continuous_const_mul g).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self g]⟩
  have hHaar : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact compactSOHaarMeasure_unique n μ'

/-- **Exact Haar Pullback Identity (`n : ℕ`):** `∫ g, F (spinCoverHom n g) dμ_Spin = ∫ O, F O dμ_SO`. -/
theorem integral_comp_spinCoverHom {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : CompactSO n → V) (hF : AEStronglyMeasurable F (compactSOHaarMeasure n)) :
    ∫ g : CompactSpin n, F (spinCoverHom n g) ∂(compactSpinHaarMeasure n) =
      ∫ O : CompactSO n, F O ∂(compactSOHaarMeasure n) := by
  rw [← map_spinCoverHom_haarMeasure n, integral_map (continuous_spinCoverHom n).measurable.aemeasurable (by rwa [map_spinCoverHom_haarMeasure n])]

/-! ### 4. `ℤ₂`-Center Averaging, Spinor-vs-Tensor Orthogonality, and Even Descent -/

/-- **Exact `ℤ₂`-Center Averaging Identity (`n ≥ 2`):** for every integrable `f : CompactSpin n → ℂ`,
`∫ g, f g dμ = (1/2) ∫ g, (f g + f (-1 * g)) dμ`. -/
theorem spin_haar_integral_z2_average {n : ℕ} (hn : 2 ≤ n) (f : CompactSpin n → ℂ)
    (hf : Integrable f (compactSpinHaarMeasure n)) :
    ∫ g : CompactSpin n, f g ∂(compactSpinHaarMeasure n) =
      (1 / 2 : ℂ) * ∫ g : CompactSpin n, (f g + f (spinNegOne n hn * g)) ∂(compactSpinHaarMeasure n) := by
  have hshift : ∫ g : CompactSpin n, f (spinNegOne n hn * g) ∂(compactSpinHaarMeasure n) =
      ∫ g : CompactSpin n, f g ∂(compactSpinHaarMeasure n) := integral_mul_left_eq_self f (spinNegOne n hn)
  have hmp : MeasurePreserving (spinNegOne n hn * ·) (compactSpinHaarMeasure n) (compactSpinHaarMeasure n) :=
    ⟨(continuous_const_mul (spinNegOne n hn)).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self (spinNegOne n hn)⟩
  have hf_shift : Integrable (fun g => f (spinNegOne n hn * g)) (compactSpinHaarMeasure n) :=
    hmp.integrable_comp_of_integrable hf
  rw [integral_add hf hf_shift, hshift]; ring

/-- **Spinor Haar Vanishing (`n ≥ 2`):** every function odd under `spinNegOne n hn` has zero Haar integral. -/
theorem spin_haar_integral_eq_zero_of_odd {n : ℕ} (hn : 2 ≤ n) (f : CompactSpin n → ℂ)
    (hodd : ∀ g : CompactSpin n, f (spinNegOne n hn * g) = -f g) :
    ∫ g : CompactSpin n, f g ∂(compactSpinHaarMeasure n) = 0 := by
  have h1 : ∫ g : CompactSpin n, f g ∂(compactSpinHaarMeasure n) = -(∫ g : CompactSpin n, f g ∂(compactSpinHaarMeasure n)) := by
    calc ∫ g, f g ∂(compactSpinHaarMeasure n)
        = ∫ g, f (spinNegOne n hn * g) ∂(compactSpinHaarMeasure n) := (integral_mul_left_eq_self f (spinNegOne n hn)).symm
      _ = ∫ g, (-f g) ∂(compactSpinHaarMeasure n) := by simp_rw [hodd]
      _ = -(∫ g, f g ∂(compactSpinHaarMeasure n)) := integral_neg f
  have h2 : (2 : ℂ) * ∫ g : CompactSpin n, f g ∂(compactSpinHaarMeasure n) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Spinor-vs-Tensor Haar Orthogonality (`n ≥ 2`):** every odd spinor function is strictly
Haar-orthogonal to every even `SO(n)` tensor function. -/
theorem spin_haar_orth_odd_even {n : ℕ} (hn : 2 ≤ n) (χ ψ : CompactSpin n → ℂ)
    (hχ : ∀ g : CompactSpin n, χ (spinNegOne n hn * g) = -χ g)
    (hψ : ∀ g : CompactSpin n, ψ (spinNegOne n hn * g) = ψ g) :
    ∫ g : CompactSpin n, χ g * star (ψ g) ∂(compactSpinHaarMeasure n) = 0 :=
  spin_haar_integral_eq_zero_of_odd hn (fun g => χ g * star (ψ g)) fun g => by rw [hχ g, hψ g, neg_mul]

/-- Descent of a `ℤ₂`-even function `f : CompactSpin n → ℂ` across `spinCoverHom n` to `CompactSO n`. -/
def spinEvenDescent {n : ℕ} (_hn : 2 ≤ n) (f : CompactSpin n → ℂ) (O : CompactSO n) : ℂ :=
  f (Classical.choose (spinCoverHom_surjective n O))

lemma spinEvenDescent_comp {n : ℕ} (hn : 2 ≤ n) {f : CompactSpin n → ℂ}
    (heven : ∀ g : CompactSpin n, f (spinNegOne n hn * g) = f g) (g : CompactSpin n) :
    spinEvenDescent hn f (spinCoverHom n g) = f g := by
  let g' : CompactSpin n := Classical.choose (spinCoverHom_surjective n (spinCoverHom n g))
  have hg' : spinCoverHom n g' = spinCoverHom n g := Classical.choose_spec (spinCoverHom_surjective n (spinCoverHom n g))
  have hker : spinCoverHom n (g' * g⁻¹) = 1 := by rw [map_mul, map_inv, hg', mul_inv_cancel]
  change f g' = f g
  rcases (ker_spinCoverHom hn (g' * g⁻¹)).mp hker with h1 | hm1
  · rw [eq_of_mul_inv_eq_one h1]
  · have heq : g' = spinNegOne n hn * g := by simpa [mul_assoc] using congrArg (· * g) hm1
    rw [heq, heven g]

lemma continuous_spinEvenDescent {n : ℕ} (hn : 2 ≤ n) {f : CompactSpin n → ℂ}
    (hcont : Continuous f) (heven : ∀ g : CompactSpin n, f (spinNegOne n hn * g) = f g) :
    Continuous (spinEvenDescent hn f) := by
  have hq := (continuous_spinCoverHom n).isClosedMap.isQuotientMap (continuous_spinCoverHom n) (spinCoverHom_surjective n)
  rw [hq.continuous_iff]; simpa [Function.comp_def, spinEvenDescent_comp hn heven] using hcont

lemma spinEvenDescent_conj {n : ℕ} (hn : 2 ≤ n) {f : CompactSpin n → ℂ}
    (heven : ∀ g : CompactSpin n, f (spinNegOne n hn * g) = f g)
    (hclass : ∀ g h : CompactSpin n, f (h * g * h⁻¹) = f g) (O H : CompactSO n) :
    spinEvenDescent hn f (H * O * H⁻¹) = spinEvenDescent hn f O := by
  obtain ⟨g, rfl⟩ := spinCoverHom_surjective n O; obtain ⟨h, rfl⟩ := spinCoverHom_surjective n H
  rw [← map_inv, ← map_mul, ← map_mul, spinEvenDescent_comp hn heven, spinEvenDescent_comp hn heven, hclass g h]

/-- Even `ℤ₂`-average and its well-defined projection onto `CompactSO n`. -/
def spinEvenAvg {n : ℕ} (hn : 2 ≤ n) (f : CompactSpin n → ℂ) (g : CompactSpin n) : ℂ := (1 / 2 : ℂ) * (f g + f (spinNegOne n hn * g))
def spinEvenProject {n : ℕ} (hn : 2 ≤ n) (f : CompactSpin n → ℂ) : CompactSO n → ℂ := spinEvenDescent hn (spinEvenAvg hn f)
lemma spinEvenAvg_even {n : ℕ} (hn : 2 ≤ n) (f : CompactSpin n → ℂ) (g : CompactSpin n) :
    spinEvenAvg hn f (spinNegOne n hn * g) = spinEvenAvg hn f g := by simp only [spinEvenAvg, ← mul_assoc, spinNegOne_sq hn, one_mul, add_comm]
lemma spinEvenProject_comp {n : ℕ} (hn : 2 ≤ n) (f : CompactSpin n → ℂ) (g : CompactSpin n) :
    spinEvenProject hn f (spinCoverHom n g) = (1 / 2 : ℂ) * (f g + f (spinNegOne n hn * g)) := spinEvenDescent_comp hn (spinEvenAvg_even hn f) g
lemma continuous_spinEvenProject {n : ℕ} (hn : 2 ≤ n) {f : CompactSpin n → ℂ} (hcont : Continuous f) :
    Continuous (spinEvenProject hn f) :=
  continuous_spinEvenDescent hn (continuous_const.mul (hcont.add (hcont.comp (continuous_const_mul (spinNegOne n hn))))) (spinEvenAvg_even hn f)
lemma spinEvenProject_conj {n : ℕ} (hn : 2 ≤ n) {f : CompactSpin n → ℂ}
    (hclass : ∀ g h : CompactSpin n, f (h * g * h⁻¹) = f g) (O H : CompactSO n) :
    spinEvenProject hn f (H * O * H⁻¹) = spinEvenProject hn f O :=
  spinEvenDescent_conj hn (spinEvenAvg_even hn f) (fun g h => by
    simp only [spinEvenAvg]
    have hmul : spinNegOne n hn * (h * g * h⁻¹) = h * (spinNegOne n hn * g) * h⁻¹ := by
      calc spinNegOne n hn * (h * g * h⁻¹) = (spinNegOne n hn * h) * g * h⁻¹ := by simp only [mul_assoc]
        _ = (h * spinNegOne n hn) * g * h⁻¹ := by rw [spinNegOne_center hn h]
        _ = h * (spinNegOne n hn * g) * h⁻¹ := by simp only [mul_assoc]
    rw [hclass g h, hmul, hclass (spinNegOne n hn * g) h]) O H

/-- Every continuous `f : CompactSpin n → ℂ` has the same Haar integral as `spinEvenProject hn f`. -/
theorem spin_haar_integral_eq_so_evenProject {n : ℕ} (hn : 2 ≤ n) (f : CompactSpin n → ℂ) (hcont : Continuous f) :
    ∫ g : CompactSpin n, f g ∂(compactSpinHaarMeasure n) =
      ∫ O : CompactSO n, spinEvenProject hn f O ∂(compactSOHaarMeasure n) := by
  rw [spin_haar_integral_z2_average hn f (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), ← integral_const_mul]
  simpa only [spinEvenProject_comp hn f] using integral_comp_spinCoverHom (spinEvenProject hn f) (continuous_spinEvenProject hn hcont).aestronglyMeasurable

end
end EverythingIsALie.CompactLie.SpinHaar
