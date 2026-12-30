/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterBounds

/-!
# Cycle Segment Decomposition & Multi-Factor Grassmann/Haar Helpers

Provides the structural tools used by `BareWilsonPerimeterSuperBound` to prove `abs_zSuper_le`:

1. **Matrix Cycle Trace (`trace_listProd_eq_sum_cycle`):**
   Expands `Matrix.trace (∏_{j=0}^{m-1} M j)` as a sum over cyclic color assignments `c : Fin m → Fin N`.
2. **Multi-Factor Haar & Partial-Berezin Factorization (`gIntCfgE_prod_of_disjoint_linkDeps`,
   `berezinOn_biUnion_prod_even`):**
   Factorizes `μConfig4D` integrals over pairwise-disjoint link subsets and Berezin contractions
   over pairwise-disjoint internal vertex subsets for `EvenGrassmann` products.
3. **Uniform `ℓ¹` Product & Exponent Accounting (`grassmannL1Norm_prod_even_le`,
   `grassmannL1Norm_gExp_linkHopping_le`, `superEps_exponent_combine`):**
   Combines bare-arc, `O(κ²)` remainder, and `G_refl`-orbit plaquette/link bounds into
   `(superEps N Nf β κ) ^ S.card`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

section SegHelpers
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

private lemma prod_list_entry_eq_sum {N : ℕ} :
    ∀ (k : ℕ) (M : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (a b : Fin N),
      ((List.finRange (k + 1)).map M).prod a b =
        ∑ c : Fin k → Fin N,
          ∏ j : Fin (k + 1), M j
            (if h0 : j.1 = 0 then a else c ⟨j.1 - 1, by omega⟩)
            (if hk : j.1 = k then b else c ⟨j.1, by omega⟩)
  | 0, M, a, b => by
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Matrix.mul_one]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin N)) = {Fin.elim0} := by
      ext f; simp [eq_iff_true_of_subsingleton]
    rw [huniq, Finset.sum_singleton]; simp
  | k + 1, M, a, b => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Matrix.mul_apply]
    have hcomp : M ∘ Fin.succ = fun j : Fin (k + 1) => M j.succ := rfl
    rw [hcomp]
    simp_rw [prod_list_entry_eq_sum k (fun j => M j.succ) _ b, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin N)) _ _ fun p => ?_
    rcases p with ⟨x, c⟩
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.consEquiv_apply]
    refine congrArg₂ (· * ·) (congrArg (M 0 a) ?_) (Finset.prod_congr rfl fun j _ => ?_)
    · change x = Fin.cons (α := fun _ : Fin (k + 1) => Fin N) x c 0; simp
    · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, Nat.add_right_cancel_iff]
      refine congrArg₂ (M j.succ) ?_ ?_
      · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjp
        · rw [dif_pos hj0]
          have hjz : (⟨j.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hj0
          rw [hjz, Fin.cons_zero]
        · rw [dif_neg (by omega)]
          have hjs : (⟨j.1, by omega⟩ : Fin (k + 1)) = (⟨j.1 - 1, by omega⟩ : Fin k).succ :=
            Fin.ext (by simp; omega)
          rw [hjs, Fin.cons_succ]
      · by_cases hjk : j.1 = k
        · rw [dif_pos hjk, dif_pos hjk]
        · rw [dif_neg hjk, dif_neg hjk]
          have hjs : (⟨j.1 + 1, by omega⟩ : Fin (k + 1)) = (⟨j.1, by omega⟩ : Fin k).succ :=
            Fin.ext rfl
          rw [hjs, Fin.cons_succ]

lemma trace_listProd_eq_sum_cycle {N : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (M : Fin m → Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace ((List.finRange m).map M).prod =
      ∑ c : Fin m → Fin N, ∏ j : Fin m, M j (c j) (c ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [prod_list_entry_eq_sum k M]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin N)) _ _ fun p => ?_
  rcases p with ⟨a, c⟩
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  · by_cases h0 : j.1 = 0
    · rw [dif_pos h0]; have hj0 : j = 0 := Fin.ext h0; rw [hj0]; simp
    · rw [dif_neg h0]
      have hj : j = (⟨j.1 - 1, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
      conv_rhs => rw [hj]
      rw [Fin.consEquiv_apply, Fin.cons_succ]
  · by_cases hk : j.1 = k
    · rw [dif_pos hk]
      have hmod : (⟨(j.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = 0 :=
        Fin.ext (by simp [hk])
      rw [hmod]; simp
    · rw [dif_neg hk]
      have hmod : (⟨(j.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
          (⟨j.1, by omega⟩ : Fin k).succ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (show j.1 + 1 < k + 1 by omega)])
      rw [hmod, Fin.consEquiv_apply, Fin.cons_succ]

lemma isEven_gIntCfg {m : ℕ} {F : Config4D N L → Grassmann m} (h : ∀ U, IsEven (F U)) :
    IsEven (gIntCfg N F) := fun S hodd => by
  simp [gIntCfg, h _ S hodd]

def gIntCfgE (N : ℕ) (F : Config4D N L → EvenGrassmann (2 * nQ L Nf N)) :
    EvenGrassmann (2 * nQ L Nf N) :=
  ⟨gIntCfg N fun U => (F U).1, isEven_gIntCfg fun U => (F U).2⟩

lemma continuous_prod_even_cfg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → Config4D N L → EvenGrassmann (2 * nQ L Nf N))
    (hcont : ∀ i ∈ s, ∀ T, Continuous fun U => (F i U).1 T)
    (T : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U => (∏ i ∈ s, F i U).1 T := by
  induction s using Finset.induction_on generalizing T with
  | empty => exact continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi, EvenGrassmann.val_mul]
    exact continuous_mul_cfg (hcont i (Finset.mem_insert_self _ _))
      (fun T' => ih (fun j hj => hcont j (Finset.mem_insert_of_mem hj)) T') T

lemma supportedOn_prod_even {ι : Type*} [DecidableEq ι]
    (V : Finset (Site4D L)) (s : Finset ι) (F : ι → EvenGrassmann (2 * nQ L Nf N))
    (h : ∀ i ∈ s, SupportedOn V (F i).1) :
    SupportedOn V (∏ i ∈ s, F i).1 := by
  induction s using Finset.induction_on with
  | empty => simp; exact supportedOn_one V
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, EvenGrassmann.val_mul]
    exact supportedOn_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def smulE {m : ℕ} (c : ℂ) (x : EvenGrassmann m) : EvenGrassmann m := ⟨c • x.1, x.2.smul c⟩

lemma smulE_val {m : ℕ} (c : ℂ) (x : EvenGrassmann m) : (smulE c x).1 = c • x.1 := rfl

lemma smul_prod_even_val {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → ℂ) (X : ι → EvenGrassmann (2 * nQ L Nf N)) :
    (∏ i ∈ s, smulE (α i) (X i)).1 =
      (∏ i ∈ s, α i) • (∏ i ∈ s, X i).1 := by
  induction s using Finset.induction_on with
  | empty => simp [EvenGrassmann.val_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      EvenGrassmann.val_mul, EvenGrassmann.val_mul, smulE_val, ih,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

lemma gIntCfgE_prod_of_disjoint_linkDeps {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (E : ι → Finset (Link4D L))
    (F : ι → Config4D N L → EvenGrassmann (2 * nQ L Nf N))
    (hdep : ∀ i ∈ s, ∀ U V, (∀ e ∈ E i, U e = V e) → F i U = F i V)
    (hcont : ∀ i ∈ s, ∀ T, Continuous fun U => (F i U).1 T)
    (hdisj : Set.PairwiseDisjoint (s : Set ι) E) :
    gIntCfgE N (fun U => ∏ i ∈ s, F i U) = ∏ i ∈ s, gIntCfgE N (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty (M := EvenGrassmann (2 * nQ L Nf N))]
    apply EvenGrassmann.ext; exact grassmann_ext fun T => by
      simp [gIntCfgE, gIntCfg, EvenGrassmann.val_one]
  | insert i s hi ih =>
    apply EvenGrassmann.ext
    have hcont_s := continuous_prod_even_cfg s F fun j hj => hcont j (Finset.mem_insert_of_mem hj)
    have hdep_i : ∀ U V, (∀ e ∈ E i, U e = V e) → (F i U).1 = (F i V).1 := fun U V h =>
      congrArg (fun x : EvenGrassmann (2 * nQ L Nf N) => x.1) (hdep i (Finset.mem_insert_self _ _) U V h)
    have hdep_s : ∀ U V, (∀ e ∉ E i, U e = V e) → (∏ j ∈ s, F j U).1 = (∏ j ∈ s, F j V).1 := fun U V h =>
      congrArg (fun x : EvenGrassmann (2 * nQ L Nf N) => x.1) (Finset.prod_congr rfl fun j hj =>
        hdep j (Finset.mem_insert_of_mem hj) U V fun e he =>
          h e (Finset.disjoint_right.mp (hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (fun heq => hi (heq ▸ hj))) he))
    have hpiL : (fun U => ∏ j ∈ insert i s, F j U) = fun U => F i U * ∏ j ∈ s, F j U :=
      funext fun U => Finset.prod_insert hi
    have hpiR : (∏ j ∈ insert i s, gIntCfgE N (F j)) = gIntCfgE N (F i) * ∏ j ∈ s, gIntCfgE N (F j) :=
      Finset.prod_insert hi
    rw [hpiL, hpiR]
    change gIntCfg N (fun U => (F i U * ∏ j ∈ s, F j U).1) = (gIntCfgE N (F i)).1 * (∏ j ∈ s, gIntCfgE N (F j)).1
    simp_rw [EvenGrassmann.val_mul]
    rw [gIntCfg_mul_of_disjoint_linkDeps (N := N) (E i) hdep_i hdep_s
      (hcont i (Finset.mem_insert_self _ _)) hcont_s]
    have hih := congrArg (fun x : EvenGrassmann (2 * nQ L Nf N) => x.1) (ih
      (fun j hj => hdep j (Finset.mem_insert_of_mem hj))
      (fun j hj => hcont j (Finset.mem_insert_of_mem hj))
      (hdisj.subset (Finset.subset_insert i s)))
    rw [← hih]; rfl

private lemma supportedOff_one_aux (W : Finset (Site4D L)) :
    SupportedOff (Nf := Nf) (N := N) W (1 : Grassmann (2 * nQ L Nf N)) := fun S hS => by
  have hS0 : S = ∅ := by by_contra hne; exact hS (by simp [one_apply, hne])
  subst hS0; simp

private lemma supportedOff_mul_aux {W : Finset (Site4D L)} {a b : Grassmann (2 * nQ L Nf N)}
    (ha : SupportedOff W a) (hb : SupportedOff W b) : SupportedOff W (a * b) := fun T hT => by
  rw [mul_apply] at hT
  have hex : ∃ S ∈ T.powerset, wedgeSign S (T \ S) * a S * b (T \ S) ≠ 0 := by
    by_contra h; push Not at h; exact hT (Finset.sum_eq_zero h)
  rcases hex with ⟨S, hST, hne⟩
  have ha0 : a S ≠ 0 := fun h => hne (by simp [h])
  have hb0 : b (T \ S) ≠ 0 := fun h => hne (by simp [h])
  have hU : T = S ∪ (T \ S) := (Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hST)).symm
  rw [hU]; exact Finset.disjoint_union_left.mpr ⟨ha S ha0, hb (T \ S) hb0⟩

private lemma siteVars_mono_aux {V₁ V₂ : Finset (Site4D L)} (h : V₁ ⊆ V₂) :
    siteVars (Nf := Nf) (N := N) V₁ ⊆ siteVars (Nf := Nf) (N := N) V₂ := fun q hq => by
  simp only [siteVars, mem_pairVars_iff, sitePairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact h hq

lemma berezinOn_biUnion_prod_even {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (V : ι → Finset (Site4D L))
    (F G : ι → EvenGrassmann (2 * nQ L Nf N)) (H : Grassmann (2 * nQ L Nf N))
    (hdisjV : Set.PairwiseDisjoint (s : Set ι) V)
    (hH_off : SupportedOff (s.biUnion V) H)
    (hF_off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → SupportedOff (V j) (F i).1)
    (hG_off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → SupportedOff (V j) (G i).1)
    (hstep : ∀ i ∈ s, berezinOn (V i) (gExp (massOn (Nf := Nf) (N := N) (V i)) * (F i).1) = (G i).1) :
    berezinOn (s.biUnion V) (gExp (massOn (Nf := Nf) (N := N) (s.biUnion V)) * ((∏ i ∈ s, F i).1 * H)) =
      (∏ i ∈ s, G i).1 * H := by
  have hme0 : ∀ W : Finset (Site4D L), massOn (Nf := Nf) (N := N) W ∅ = 0 := fun W => by
    unfold massOn massAt; simp [qBar, qPsi, psiBar_mul_psi_empty]
  have hoff_prod : ∀ (t : Finset ι) (W : Finset (Site4D L)) (X : ι → EvenGrassmann (2 * nQ L Nf N)),
      (∀ j ∈ t, SupportedOff W (X j).1) → SupportedOff W (∏ j ∈ t, X j).1 := fun t W X => by
    induction t using Finset.induction_on with
    | empty => intro _; simp [EvenGrassmann.val_one]; exact supportedOff_one_aux W
    | insert a t ha iht =>
      intro h; rw [Finset.prod_insert ha, EvenGrassmann.val_mul]
      exact supportedOff_mul_aux (h a (Finset.mem_insert_self _ _)) (iht fun j hj => h j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.prod_empty, EvenGrassmann.val_one, one_mul, massOn, Finset.sum_empty]
    rw [gExp_zero, one_mul, berezinOn_empty]
  | insert i s hi ih =>
    have hdj : Disjoint (V i) (s.biUnion V) :=
      Finset.disjoint_right.mpr fun v hv hvi => by
        rcases Finset.mem_biUnion.mp hv with ⟨j, hj, hvj⟩
        exact Finset.disjoint_left.mp
          (hdisjV (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))) hvi hvj
    have hbiU : (insert i s).biUnion V = V i ∪ s.biUnion V := Finset.biUnion_insert ..
    have hFi_off : SupportedOff (s.biUnion V) (F i).1 := fun S hS =>
      Finset.disjoint_right.mpr fun q hq hqS => by
        simp only [siteVars, mem_pairVars_iff, sitePairSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion] at hq
        rcases hq with ⟨j, hj, hvj⟩
        refine Finset.disjoint_left.mp
          (hF_off i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj)) S hS)
          hqS ?_
        simp only [siteVars, mem_pairVars_iff, sitePairSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hvj
    have hH_s : SupportedOff (s.biUnion V) H := fun S hS =>
      Finset.disjoint_of_subset_right (siteVars_mono_aux (by rw [hbiU]; exact Finset.subset_union_right)) (hH_off S hS)
    have hH_i : SupportedOff (V i) H := fun S hS =>
      Finset.disjoint_of_subset_right (siteVars_mono_aux (by rw [hbiU]; exact Finset.subset_union_left)) (hH_off S hS)
    have hGs_off : SupportedOff (V i) (∏ j ∈ s, G j).1 :=
      hoff_prod s (V i) G fun j hj => hG_off j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _) (fun h => hi (h ▸ hj))
    rw [hbiU, Finset.prod_insert (M := EvenGrassmann (2 * nQ L Nf N)) hi,
      Finset.prod_insert (M := EvenGrassmann (2 * nQ L Nf N)) hi,
      EvenGrassmann.val_mul, EvenGrassmann.val_mul,
      berezinOn_union hdj, massOn, Finset.sum_union hdj, ← massOn, ← massOn,
      gExp_add (hme0 _) (hme0 _) ((isEven_massOn _).mul_comm _)]
    have hcm := (isEven_gExp (isEven_massOn (Nf := Nf) (N := N) (s.biUnion V))).mul_comm (F i).1
    rw [mul_assoc, ← mul_assoc (gExp (massOn (s.biUnion V))), ← mul_assoc (gExp (massOn (s.biUnion V))), hcm,
      mul_assoc (F i).1, mul_assoc (F i).1, ← mul_assoc (gExp (massOn (V i))),
      berezinOn_supportedOff_mul_left (supportedOff_mul_aux (supportedOff_of_supportedOn_disjoint (supportedOn_gExp (supportedOn_massOn _)) hdj) hFi_off),
      mul_assoc (gExp (massOn (s.biUnion V))),
      ih (hdisjV.subset (Finset.subset_insert i s)) hH_s
        (fun a ha b hb hne => hF_off a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hne)
        (fun a ha b hb hne => hG_off a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hne)
        (fun a ha => hstep a (Finset.mem_insert_of_mem ha)),
      berezinOn_supportedOff_mul_right (supportedOff_mul_aux hGs_off hH_i),
      hstep i (Finset.mem_insert_self _ _), mul_assoc]

lemma grassmannL1Norm_prod_even_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → EvenGrassmann (2 * nQ L Nf N)) (B : ι → ℝ)
    (hB : ∀ i ∈ s, 0 ≤ B i) (hF : ∀ i ∈ s, grassmannL1Norm (F i).1 ≤ B i) :
    grassmannL1Norm (∏ i ∈ s, F i).1 ≤ ∏ i ∈ s, B i := by
  induction s using Finset.induction_on with
  | empty => simp [grassmannL1Norm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, EvenGrassmann.val_mul]
    exact (grassmannL1Norm_mul_le _ _).trans (mul_le_mul (hF i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hB j (Finset.mem_insert_of_mem hj)) (fun j hj => hF j (Finset.mem_insert_of_mem hj)))
      (grassmannL1Norm_nonneg _) (hB i (Finset.mem_insert_self _ _)))

lemma grassmannL1Norm_gExp_linkHopping_le {κ : ℝ} (hH : 4 * hopL1Bound N Nf κ ≤ 1 / 2)
    (e : Link4D L) (u : CompactSU N) :
    grassmannL1Norm (EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) e u κ)).1 ≤ 2 := by
  rw [EvenGrassmann.val_gExpE]
  have h1 : grassmannL1Norm (linkHoppingG (Nf := Nf) e u κ) ≤ 1 / 2 :=
    (grassmannL1Norm_linkHoppingG_le e u κ).trans (by linarith [hopL1Bound_nonneg N Nf κ])
  have h2 := grassmannL1Norm_gExp_sub_one_le h1
  have htri := grassmannL1Norm_add_le (gExp (linkHoppingG (Nf := Nf) e u κ) - 1) 1
  rw [sub_add_cancel, grassmannL1Norm_one] at htri
  change grassmannL1Norm (gExp (linkHoppingG (Nf := Nf) e u κ)) ≤ 2
  linarith

lemma supportedOn_bareArcE_ends (rp : RectParams L) (a : ℕ) :
    ∀ (len : ℕ) (U : Config4D N L) (κ : ℝ),
      SupportedOn (bareArcMidSites rp a len ∪ {rectVertAt rp (rectIdx rp a), rectVertAt rp (rectIdx rp (a + len))})
        (bareArcE (Nf := Nf) rp a len U κ).1 := fun len U κ => by
  unfold bareArcE
  have haux : ∀ l, l ≤ len →
      SupportedOn (bareArcMidSites rp a len ∪ {rectVertAt rp (rectIdx rp a), rectVertAt rp (rectIdx rp (a + len))})
        (∏ r ∈ Finset.range l, bareOppE (Nf := Nf) rp (rectIdx rp (a + r)) (U (rectLinkAt rp (rectIdx rp (a + r)))) κ).1 := fun l => by
    induction l with
    | zero => intro _; simp; exact supportedOn_one _
    | succ l ih =>
      intro hl; rw [Finset.prod_range_succ, EvenGrassmann.val_mul]
      refine supportedOn_mul (ih (by omega)) (supportedOn_mono (fun v hv => ?_) (supportedOn_bareOppG rp _ _ κ))
      have hmemV : ∀ t, t ≤ len → rectVertAt rp (rectIdx rp (a + t)) ∈
          bareArcMidSites rp a len ∪ {rectVertAt rp (rectIdx rp a), rectVertAt rp (rectIdx rp (a + len))} := fun t ht => by
        by_cases h0 : t = 0; (subst h0; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        by_cases hL : t = len; (subst hL; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, rfl⟩)
      rcases rectLinkAt_geom rp (rectIdx rp (a + l)) with ⟨ht', hf'⟩
      cases hb' : (rectOrientedLinkAt rp (rectIdx rp (a + l))).2
      · simp only [linkSites4D, (hf' hb').2.1, (hf' hb').2.2.1, rectNextIdx_rectIdx, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · simpa [add_assoc] using hmemV (l + 1) hl
        · exact hmemV l (by omega)
      · simp only [linkSites4D, (ht' hb').2.1, (ht' hb').2.2.1, rectNextIdx_rectIdx, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hmemV l (by omega)
        · simpa [add_assoc] using hmemV (l + 1) hl
  exact haux len le_rfl

lemma superEps_exponent_combine (hN : 3 ≤ N) (hNf : 1 ≤ Nf) {β κ : ℝ}
    (hβ : 0 ≤ β) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    {n_p n_l_off n_l_on m m_bare m_plaq m_rem : ℕ}
    (hcard_pos : 1 ≤ n_p + n_l_off + n_l_on)
    (hm_sum : m = m_bare + m_plaq + m_rem)
    (hm_le : m ≤ 4 * n_p + 2 * n_l_off + 2 * n_l_on)
    (hm_plaq : m_plaq ≤ 4 * n_p) (hm_rem : m_rem = n_l_on) :
    (2 / (Nf : ℝ)) * (N : ℝ) ^ (m_plaq + m_rem) *
      (16 * (Nf : ℝ)) ^ m_bare *
      (2 * (hopL1Bound N Nf κ) ^ 2) ^ m_rem *
      (2 : ℝ) ^ m_plaq *
      (8 * (Real.exp (2 * β) - 1)) ^ n_p *
      (8 * hopL1Bound N Nf κ) ^ n_l_off /
      (2 * κ) ^ (m_plaq + m_rem) ≤
    (superEps N Nf β κ) ^ (n_p + n_l_off + n_l_on) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNf1 : (1 : ℝ) ≤ (Nf : ℝ) := by exact_mod_cast hNf
  have hhop0 : 0 ≤ hopL1Bound N Nf κ := hopL1Bound_nonneg N Nf κ
  have he : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (show 0 ≤ 2 * β by linarith)]
  set A : ℝ := 8 * (Real.exp (2 * β) - 1) * (16 * (Nf : ℝ) * (N : ℝ) / κ) ^ 4
  set B : ℝ := 8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ
  set M : ℝ := max A B
  have hA_le : A ≤ M := le_max_left A B; have hB_le : B ≤ M := le_max_right A B
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hsuper : superEps N Nf β κ = 2 * M := rfl
  have hmb_le : m_bare ≤ (4 * n_p - m_plaq) + 2 * n_l_off + n_l_on := by omega
  have h16_ge1 : (1 : ℝ) ≤ 16 * (Nf : ℝ) := by linarith
  have hmb_pow : (16 * (Nf : ℝ)) ^ m_bare ≤
      (16 * (Nf : ℝ)) ^ (4 * n_p - m_plaq) * (16 * (Nf : ℝ)) ^ (2 * n_l_off) * (16 * (Nf : ℝ)) ^ n_l_on := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ h16_ge1 hmb_le
  have hplaq_part : (N : ℝ) ^ m_plaq * (2 : ℝ) ^ m_plaq / (2 * κ) ^ m_plaq *
      (16 * (Nf : ℝ)) ^ (4 * n_p - m_plaq) * (8 * (Real.exp (2 * β) - 1)) ^ n_p ≤ A ^ n_p := by
    have h1 : (N : ℝ) ^ m_plaq * (2 : ℝ) ^ m_plaq / (2 * κ) ^ m_plaq = ((N : ℝ) / κ) ^ m_plaq := by
      rw [mul_pow, div_pow]; field_simp [hκ0.ne']
    have h2 : (N : ℝ) / κ ≤ 16 * (Nf : ℝ) * (N : ℝ) / κ :=
      div_le_div_of_nonneg_right (by nlinarith) hκ0.le
    have h3 : 16 * (Nf : ℝ) ≤ 16 * (Nf : ℝ) * (N : ℝ) / κ := by
      rw [le_div_iff₀ hκ0]; nlinarith
    rw [h1]
    calc ((N : ℝ) / κ) ^ m_plaq * (16 * (Nf : ℝ)) ^ (4 * n_p - m_plaq) * (8 * (Real.exp (2 * β) - 1)) ^ n_p
        ≤ (16 * (Nf : ℝ) * (N : ℝ) / κ) ^ m_plaq * (16 * (Nf : ℝ) * (N : ℝ) / κ) ^ (4 * n_p - m_plaq) *
            (8 * (Real.exp (2 * β) - 1)) ^ n_p :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) h2 _)
            (pow_le_pow_left₀ (by positivity) h3 _) (by positivity) (by positivity)) (by positivity)
      _ = (8 * (Real.exp (2 * β) - 1)) ^ n_p * ((16 * (Nf : ℝ) * (N : ℝ) / κ) ^ 4) ^ n_p := by
          rw [← pow_add, Nat.add_sub_of_le hm_plaq, pow_mul, mul_comm]
      _ = A ^ n_p := by rw [← mul_pow]
  have hoff_part : (16 * (Nf : ℝ)) ^ (2 * n_l_off) * (8 * hopL1Bound N Nf κ) ^ n_l_off ≤ B ^ n_l_off := by
    have h1 : (16 * (Nf : ℝ)) ^ 2 * (8 * hopL1Bound N Nf κ) ≤ B := by
      unfold hopL1Bound; rw [abs_of_pos hκ0]
      have hN3 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
      dsimp only [B]
      calc (16 * (Nf : ℝ)) ^ 2 * (8 * (16 * (Nf : ℝ) * (N : ℝ) ^ 2 * κ))
          = 8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 2 * κ := by ring
        _ ≤ 8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN3 (by positivity)) hκ0.le
    calc (16 * (Nf : ℝ)) ^ (2 * n_l_off) * (8 * hopL1Bound N Nf κ) ^ n_l_off
        = ((16 * (Nf : ℝ)) ^ 2 * (8 * hopL1Bound N Nf κ)) ^ n_l_off := by rw [pow_mul, ← mul_pow]
      _ ≤ B ^ n_l_off := pow_le_pow_left₀ (by positivity) h1 _
  have hon_part : (N : ℝ) ^ n_l_on * (2 * (hopL1Bound N Nf κ) ^ 2) ^ n_l_on / (2 * κ) ^ n_l_on *
      (16 * (Nf : ℝ)) ^ n_l_on ≤ B ^ n_l_on := by
    have hbase : (N : ℝ) * (2 * (hopL1Bound N Nf κ) ^ 2) / (2 * κ) * (16 * (Nf : ℝ)) ≤ B := by
      unfold hopL1Bound; rw [abs_of_pos hκ0]; dsimp only [B]
      have heq : (N : ℝ) * (2 * (16 * (Nf : ℝ) * (N : ℝ) ^ 2 * κ) ^ 2) / (2 * κ) * (16 * (Nf : ℝ)) =
          (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ := by field_simp [hκ0.ne']
      rw [heq]; linarith [show (0 : ℝ) ≤ (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ by positivity]
    have hpow_eq : (N : ℝ) ^ n_l_on * (2 * (hopL1Bound N Nf κ) ^ 2) ^ n_l_on / (2 * κ) ^ n_l_on *
        (16 * (Nf : ℝ)) ^ n_l_on =
        ((N : ℝ) * (2 * (hopL1Bound N Nf κ) ^ 2) / (2 * κ) * (16 * (Nf : ℝ))) ^ n_l_on := by
      rw [← mul_pow, ← div_pow, ← mul_pow]
    rw [hpow_eq]; exact pow_le_pow_left₀ (by positivity) hbase _
  have h2_le : 2 / (Nf : ℝ) ≤ (2 : ℝ) ^ (n_p + n_l_off + n_l_on) := by
    calc 2 / (Nf : ℝ) ≤ 2 := div_le_self (by norm_num) hNf1
      _ = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (n_p + n_l_off + n_l_on) := pow_le_pow_right₀ (by norm_num) hcard_pos
  have hrew : (2 / (Nf : ℝ)) * (N : ℝ) ^ (m_plaq + m_rem) * (16 * (Nf : ℝ)) ^ m_bare *
      (2 * (hopL1Bound N Nf κ) ^ 2) ^ m_rem * (2 : ℝ) ^ m_plaq *
      (8 * (Real.exp (2 * β) - 1)) ^ n_p * (8 * hopL1Bound N Nf κ) ^ n_l_off / (2 * κ) ^ (m_plaq + m_rem) ≤
      (2 / (Nf : ℝ)) *
        ((N : ℝ) ^ m_plaq * (2 : ℝ) ^ m_plaq / (2 * κ) ^ m_plaq * (16 * (Nf : ℝ)) ^ (4 * n_p - m_plaq) * (8 * (Real.exp (2 * β) - 1)) ^ n_p) *
        ((16 * (Nf : ℝ)) ^ (2 * n_l_off) * (8 * hopL1Bound N Nf κ) ^ n_l_off) *
        ((N : ℝ) ^ n_l_on * (2 * (hopL1Bound N Nf κ) ^ 2) ^ n_l_on / (2 * κ) ^ n_l_on * (16 * (Nf : ℝ)) ^ n_l_on) := by
    rw [hm_rem]
    have hsplit : (2 / (Nf : ℝ)) * (N : ℝ) ^ (m_plaq + n_l_on) * (16 * (Nf : ℝ)) ^ m_bare *
        (2 * (hopL1Bound N Nf κ) ^ 2) ^ n_l_on * (2 : ℝ) ^ m_plaq *
        (8 * (Real.exp (2 * β) - 1)) ^ n_p * (8 * hopL1Bound N Nf κ) ^ n_l_off / (2 * κ) ^ (m_plaq + n_l_on) =
        (16 * (Nf : ℝ)) ^ m_bare *
          ((2 / (Nf : ℝ)) * ((N : ℝ) ^ m_plaq * (2 : ℝ) ^ m_plaq / (2 * κ) ^ m_plaq * (8 * (Real.exp (2 * β) - 1)) ^ n_p) *
            (8 * hopL1Bound N Nf κ) ^ n_l_off * ((N : ℝ) ^ n_l_on * (2 * (hopL1Bound N Nf κ) ^ 2) ^ n_l_on / (2 * κ) ^ n_l_on)) := by
      rw [pow_add (N : ℝ), pow_add (2 * κ)]; field_simp [hκ0.ne']
    rw [hsplit]
    calc _ ≤ ((16 * (Nf : ℝ)) ^ (4 * n_p - m_plaq) * (16 * (Nf : ℝ)) ^ (2 * n_l_off) * (16 * (Nf : ℝ)) ^ n_l_on) * _ :=
          mul_le_mul_of_nonneg_right hmb_pow (by positivity)
      _ = _ := by ring
  rw [hsuper]
  calc (2 / (Nf : ℝ)) * (N : ℝ) ^ (m_plaq + m_rem) * (16 * (Nf : ℝ)) ^ m_bare *
        (2 * (hopL1Bound N Nf κ) ^ 2) ^ m_rem * (2 : ℝ) ^ m_plaq *
        (8 * (Real.exp (2 * β) - 1)) ^ n_p * (8 * hopL1Bound N Nf κ) ^ n_l_off / (2 * κ) ^ (m_plaq + m_rem)
      ≤ (2 / (Nf : ℝ)) * A ^ n_p * B ^ n_l_off * B ^ n_l_on := hrew.trans (by
          have h1 := mul_le_mul_of_nonneg_left hplaq_part (by positivity : 0 ≤ 2 / (Nf : ℝ))
          have h2 := mul_le_mul h1 hoff_part (by positivity) (by positivity)
          exact mul_le_mul h2 hon_part (by positivity) (by positivity))
    _ ≤ (2 : ℝ) ^ (n_p + n_l_off + n_l_on) * M ^ n_p * M ^ n_l_off * M ^ n_l_on :=
        mul_le_mul (mul_le_mul (mul_le_mul h2_le (pow_le_pow_left₀ hA0 hA_le _) (by positivity) (by positivity))
          (pow_le_pow_left₀ hB0 hB_le _) (by positivity) (by positivity))
          (pow_le_pow_left₀ hB0 hB_le _) (by positivity) (by positivity)
    _ = (2 * M) ^ (n_p + n_l_off + n_l_on) := by
        rw [mul_pow, pow_add, pow_add]; ring

end SegHelpers

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
