/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.BundleStiefelWhitney
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralThomIsomorphism

/-!
# Oriented Vector Bundle Stiefel–Whitney Vanishing and Mod-2 Gysin Exactness

This module establishes two general facts for mod-2 characteristic classes of vector bundles:

1. **Bockstein vanishing on integral classes (`relSq_one_reduceMod2Rel_eq_zero`):**
   For any simplicial pair `(S, A)` and `n ≥ 1`, `Sq^1` vanishes on every relative mod-2 class
   lifted from an integral relative cohomology class: `relSq S A n 1 (reduceMod2Rel S A n u) = 0`.
   As an immediate corollary, every oriented rank-`r` real vector bundle (`r ≥ 1`) over a compact
   base has vanishing first Stiefel–Whitney class (`bundleSWClass_one_eq_zero_of_oriented`).
2. **Mod-2 Gysin kernel and injectivity (`gysin_proj_ker_eq_range_euler`,
   `gysin_proj_injective_of_topSW_eq_zero`):**
   For any rank-`r` real vector bundle `E → B` over a compact base `B`, the kernel of the
   pullback `π₀^* : H^r(B; 𝔽₂) → H^r(E \ 0; 𝔽₂)` equals the multiples of the top Stiefel–Whitney
   class `w_r(E)` by `H^0(B; 𝔽₂)`. In particular, if `w_r(E) = 0`, then `π₀^*` is injective.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

/-! ### 1. Combinatorics of `Sq^1` and Bockstein Vanishing on Integral Classes -/

private lemma evalFace_erase {S : SSet.{0}} {n : ℕ} (a : Mod2Cochain S n)
    (k : Fin (n + 2)) (σ : S _⦋n + 1⦌) :
    evalFace (ssetToFaceComplex S) a (Finset.univ.erase k) σ = a (S.δ k σ) := by
  unfold evalFace
  have hcard : (Finset.univ.erase k : Finset (Fin (n + 2))).card = n + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k)]; simp
  rw [dif_pos hcard]
  have hemb : (Finset.univ.erase k).orderEmbOfFin hcard = k.succAboveOrderEmb :=
    DFunLike.coe_injective (Finset.orderEmbOfFin_unique hcard (fun x =>
      Finset.mem_erase.mpr ⟨Fin.succAbove_ne k x, Finset.mem_univ _⟩) (Fin.strictMono_succAbove k)).symm
  rw [hemb, ssetToFaceComplex_restrictFace]
  rfl

private lemma blockIdx_erase_pair_fst {m : ℕ} {x y : Fin (m + 1)} (hxy : x < y) :
    blockIdx ((Finset.univ.erase x).erase y) x = x.val := by
  unfold blockIdx
  have h : ((Finset.univ.erase x).erase y).filter (· < x) = Finset.univ.filter (· < x) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun hz => hz.2, fun hlt => ⟨⟨ne_of_lt (hlt.trans hxy), ne_of_lt hlt⟩, hlt⟩⟩
  rw [h]
  let g : Fin x.val → Fin (m + 1) := fun j => ⟨j.val, lt_trans j.isLt x.isLt⟩
  have hginj : Function.Injective g := fun a b hab => Fin.ext (show a.val = b.val from congrArg (fun z : Fin (m + 1) => z.val) hab)
  have hbij : Finset.univ.filter (· < x) = Finset.univ.image g := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hlt => ⟨⟨z.val, hlt⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
  rw [hbij, Finset.card_image_of_injective _ hginj]; simp

private lemma blockIdx_erase_pair_snd {m : ℕ} {x y : Fin (m + 1)} (hxy : x < y) :
    blockIdx ((Finset.univ.erase x).erase y) y = y.val - 1 := by
  unfold blockIdx
  have h : ((Finset.univ.erase x).erase y).filter (· < y) = (Finset.univ.filter (· < y)).erase x := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun ⟨⟨hzy, hzx⟩, hlt⟩ => ⟨hzx, hlt⟩, fun ⟨hzx, hlt⟩ => ⟨⟨ne_of_lt hlt, hzx⟩, hlt⟩⟩
  rw [h, Finset.card_erase_of_mem (by simp [hxy])]
  let g : Fin y.val → Fin (m + 1) := fun j => ⟨j.val, lt_trans j.isLt y.isLt⟩
  have hginj : Function.Injective g := fun a b hab => Fin.ext (show a.val = b.val from congrArg (fun z : Fin (m + 1) => z.val) hab)
  have hbij : Finset.univ.filter (· < y) = Finset.univ.image g := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hlt => ⟨⟨z.val, hlt⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
  rw [hbij, Finset.card_image_of_injective _ hginj]; simp

private lemma cupIAt_one_eval {S : SSet.{0}} {n : ℕ} (hn : 1 ≤ n)
    (a : Mod2Cochain S n) (σ : S _⦋n + 1⦌) :
    cupIAt (ssetToFaceComplex S) n n (n - 1) (n + 1) a a σ =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter
          (fun p => p.1 < p.2 ∧ p.1.val % 2 = p.2.val % 2),
        a (S.δ p.1 σ) * a (S.δ p.2 σ) := by
  unfold cupIAt
  let P := (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter (fun p => p.1 < p.2)
  let Uf : Fin (n + 2) × Fin (n + 2) → Finset (Fin (n + 2)) :=
    fun p => (Finset.univ.erase p.1).erase p.2
  have hbij :
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin (n + 2)))).filter (fun U => U.card = n - 1 + 1),
          evalFace (ssetToFaceComplex S) a (cupASet U) σ * evalFace (ssetToFaceComplex S) a (cupBSet U) σ =
      ∑ p ∈ P,
          evalFace (ssetToFaceComplex S) a (cupASet (Uf p)) σ * evalFace (ssetToFaceComplex S) a (cupBSet (Uf p)) σ := by
    symm
    refine Finset.sum_nbij Uf ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hne : p.2 ≠ p.1 := ne_of_gt hp
      dsimp only [Uf]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp; omega
    · intro p hp q hq heq
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hc : ({p.1, p.2} : Finset (Fin (n + 2))) = {q.1, q.2} := by
        ext z
        have hz := Finset.ext_iff.mp heq z
        simp only [Uf, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢
        tauto
      have hp1 : p.1 ∈ ({q.1, q.2} : Finset _) := hc ▸ Finset.mem_insert_self p.1 {p.2}
      have hp2 : p.2 ∈ ({q.1, q.2} : Finset _) := hc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exfalso; exact ne_of_lt hp (h1.trans h2.symm)
      · exact Prod.ext h1 h2
      · exfalso; exact not_lt_of_gt (h1 ▸ h2 ▸ hp) hq
      · exfalso; exact ne_of_lt hp (h1.trans h2.symm)
    · intro U hU
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU
      have hcomp : (Finset.univ \ U).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]; omega
      rcases Finset.card_eq_two.mp hcomp with ⟨x, y, hxy, hset⟩
      have hUeq : ∀ u v : Fin (n + 2), ({u, v} : Finset _) = Finset.univ \ U → Uf (u, v) = U := fun u v huv => by
        ext z; have hz := Finset.ext_iff.mp huv z
        simp only [Uf, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_sdiff, true_and] at hz ⊢
        tauto
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨(x, y), by simp [P, hlt], hUeq x y hset.symm⟩
      · exact ⟨(y, x), by simp [P, hgt], hUeq y x (by rw [Finset.pair_comm]; exact hset.symm)⟩
  rw [hbij, ← Finset.sum_filter_add_sum_filter_not P (fun p => p.1.val % 2 = p.2.val % 2)]
  have hzero : ∑ p ∈ P.filter (fun p => ¬ p.1.val % 2 = p.2.val % 2),
      evalFace (ssetToFaceComplex S) a (cupASet (Uf p)) σ * evalFace (ssetToFaceComplex S) a (cupBSet (Uf p)) σ = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hbx := blockIdx_erase_pair_fst hp.1
    have hby := blockIdx_erase_pair_snd hp.1
    have hypos : 1 ≤ p.2.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hp.1
    have hnot : (cupASet (Uf p)).card ≠ n + 1 := by
      by_cases hx0 : p.1.val % 2 = 0
      · have hy1 : p.2.val % 2 = 1 := by omega
        have hA : cupASet (Uf p) = Finset.univ := by
          ext z; simp only [cupASet, Uf, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, and_true, iff_true]
          by_cases hzx : z = p.1
          · subst hzx; exact Or.inr (by rw [hbx]; exact hx0)
          · by_cases hzy : z = p.2
            · subst hzy; exact Or.inr (by rw [hby]; omega)
            · exact Or.inl ⟨hzy, hzx⟩
        rw [hA]; simp
      · have hx1 : p.1.val % 2 = 1 := by omega
        have hy0 : p.2.val % 2 = 0 := by omega
        have hA : cupASet (Uf p) = Uf p := by
          ext z; simp only [cupASet, Uf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          refine ⟨fun h => h.elim id fun hmod => ?_, Or.inl⟩
          refine ⟨fun hzy => ?_, fun hzx => ?_⟩
          · subst hzy; rw [hby] at hmod; omega
          · subst hzx; rw [hbx] at hmod; omega
        rw [hA]; dsimp only [Uf]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt hp.1, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
    unfold evalFace; rw [dif_neg hnot, zero_mul]
  rw [hzero, add_zero]
  have hfilt : P.filter (fun p => p.1.val % 2 = p.2.val % 2) =
      (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter
        (fun p => p.1 < p.2 ∧ p.1.val % 2 = p.2.val % 2) := by
    ext p; simp [P]
  rw [hfilt]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hbx := blockIdx_erase_pair_fst hp.1
  have hby := blockIdx_erase_pair_snd hp.1
  have hypos : 1 ≤ p.2.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hp.1
  by_cases hx0 : p.1.val % 2 = 0
  · have hy0 : p.2.val % 2 = 0 := hp.2.symm.trans hx0
    have hA : cupASet (Uf p) = Finset.univ.erase p.2 := by
      ext z; simp only [cupASet, Uf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (⟨hzy, _⟩ | hmod)
        · exact hzy
        · intro hzy; subst hzy; rw [hby] at hmod; omega
      · intro hzy; by_cases hzx : z = p.1
        · subst hzx; exact Or.inr (by rw [hbx]; exact hx0)
        · exact Or.inl ⟨hzy, hzx⟩
    have hB : cupBSet (Uf p) = Finset.univ.erase p.1 := by
      ext z; simp only [cupBSet, Uf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (⟨_, hzx⟩ | hmod)
        · exact hzx
        · intro hzx; subst hzx; rw [hbx] at hmod; omega
      · intro hzx; by_cases hzy : z = p.2
        · subst hzy; exact Or.inr (by rw [hby]; omega)
        · exact Or.inl ⟨hzy, hzx⟩
    rw [hA, hB, evalFace_erase, evalFace_erase, mul_comm]
  · have hx1 : p.1.val % 2 = 1 := by omega
    have hy1 : p.2.val % 2 = 1 := hp.2.symm.trans hx1
    have hA : cupASet (Uf p) = Finset.univ.erase p.1 := by
      ext z; simp only [cupASet, Uf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (⟨_, hzx⟩ | hmod)
        · exact hzx
        · intro hzx; subst hzx; rw [hbx] at hmod; omega
      · intro hzx; by_cases hzy : z = p.2
        · subst hzy; exact Or.inr (by rw [hby]; omega)
        · exact Or.inl ⟨hzy, hzx⟩
    have hB : cupBSet (Uf p) = Finset.univ.erase p.2 := by
      ext z; simp only [cupBSet, Uf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (⟨hzy, _⟩ | hmod)
        · exact hzy
        · intro hzy; subst hzy; rw [hby] at hmod; omega
      · intro hzy; by_cases hzx : z = p.1
        · subst hzx; exact Or.inr (by rw [hbx]; exact hx1)
        · exact Or.inl ⟨hzy, hzx⟩
    rw [hA, hB, evalFace_erase, evalFace_erase]

private lemma two_mul_strict_pairs_add_sq {α : Type*} [LinearOrder α] (T : Finset α) (v : α → ℤ) :
    2 * (∑ p ∈ (T ×ˢ T).filter (fun p => p.1 < p.2), v p.1 * v p.2) + ∑ i ∈ T, v i ^ 2 =
      (∑ i ∈ T, v i) ^ 2 := by
  have hsq : (∑ i ∈ T, v i) ^ 2 = ∑ p ∈ T ×ˢ T, v p.1 * v p.2 := by
    rw [_root_.sq, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hsq, ← Finset.sum_filter_add_sum_filter_not (T ×ˢ T) (fun p => p.1 = p.2)]
  have hdiag : ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 = p.2), v p.1 * v p.2 = ∑ i ∈ T, v i ^ 2 := by
    symm
    refine Finset.sum_nbij (fun i => (i, i)) ?_ ?_ ?_ (fun i _ => by rw [_root_.sq])
    · intro i hi; simp [hi]
    · intro i _ j _ h; exact (Prod.mk.inj h).1
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
  have hne_split :
      ∑ p ∈ (T ×ˢ T).filter (fun p => ¬ p.1 = p.2), v p.1 * v p.2 =
        2 * ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 < p.2), v p.1 * v p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not ((T ×ˢ T).filter (fun p => ¬ p.1 = p.2)) (fun p => p.1 < p.2)]
    have h1 : ((T ×ˢ T).filter (fun p => ¬ p.1 = p.2)).filter (fun p => p.1 < p.2) =
        (T ×ˢ T).filter (fun p => p.1 < p.2) := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ne_of_lt h.2⟩, h.2⟩⟩
    have h2 : ∑ p ∈ ((T ×ˢ T).filter (fun p => ¬ p.1 = p.2)).filter (fun p => ¬ p.1 < p.2), v p.1 * v p.2 =
        ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 < p.2), v p.1 * v p.2 := by
      refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ (fun p _ => mul_comm (v p.1) (v p.2))
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, lt_of_le_of_ne (le_of_not_gt hp.2) (Ne.symm hp.1.2)⟩
      · intro p _ q _ h; exact Prod.swap_injective h
      · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨q.swap, by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap]
          exact ⟨⟨⟨hq.1.2, hq.1.1⟩, ne_of_gt hq.2⟩, not_lt_of_gt hq.2⟩, Prod.swap_swap q⟩
    rw [h1, h2, two_mul]
  rw [hdiag, hne_split, add_comm]

private lemma int_two_mul_tri (m : ℤ) : 2 * (m * (m - 1) / 2) = m ^ 2 - m := by
  have hdvd : (2 : ℤ) ∣ m * (m - 1) := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have h1 := Int.mul_ediv_cancel' hdvd
  linarith

/-- **Bockstein vanishing on integral classes:** `Sq^1` vanishes on the mod-2 reduction of every
integral relative cohomology class in degree `n ≥ 1`. -/
theorem relSq_one_reduceMod2Rel_eq_zero (S : SSet.{0}) (A : S.Subcomplex) {n : ℕ} (hn : 1 ≤ n)
    (u : IntRelCohomology S A n) :
    relSq S A n 1 (reduceMod2Rel S A n u) = 0 := by
  refine Quotient.inductionOn' u fun c => ?_
  change relSq S A n 1 (relCohomologyMk S A n _) = 0
  rw [relSq_mk_of_le S A hn]
  let b : Mod2Cochain S n := fun τ => (((c.1 τ * (c.1 τ - 1)) / 2 : ℤ) : ZMod 2)
  have hb_rel : b ∈ relCochains S A n := funext fun ⟨τ, hτ⟩ => by
    change (((c.1 τ * (c.1 τ - 1)) / 2 : ℤ) : ZMod 2) = 0
    rw [(intRelCochains_mem_iff S A c.1).mp c.2.1 τ hτ]; norm_num
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨b, hb_rel⟩, Subtype.ext (funext fun σ => ?_)⟩
  change Mod2CapProduct.coboundary S n b σ =
    cupIAt (ssetToFaceComplex S) n n (n - 1) (n + 1) (reduceMod2Cochain S n c.1) (reduceMod2Cochain S n c.1) σ
  rw [cupIAt_one_eval hn]
  let v : Fin (n + 2) → ℤ := fun i => c.1 (S.δ i σ)
  let Ev : Finset (Fin (n + 2)) := Finset.univ.filter (fun i => i.val % 2 = 0)
  let Od : Finset (Fin (n + 2)) := Finset.univ.filter (fun i => i.val % 2 = 1)
  let E : ℤ := ∑ i ∈ Ev, v i
  let O : ℤ := ∑ i ∈ Od, v i
  have hcoc : ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * v i = 0 := congrFun c.2.2 σ
  have hEO : E = O := by
    have hsplit : ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * v i =
        (∑ i ∈ Ev, (-1 : ℤ) ^ i.val * v i) + (∑ i ∈ Od, (-1 : ℤ) ^ i.val * v i) := by
      have hOd : Finset.univ.filter (fun i : Fin (n + 2) => ¬ i.val % 2 = 0) = Od := by
        ext i; simp only [Od, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [← hOd, Finset.sum_filter_add_sum_filter_not]
    have hEv : ∑ i ∈ Ev, (-1 : ℤ) ^ i.val * v i = E :=
      Finset.sum_congr rfl fun i hi => by
        simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Nat.even_iff.mpr hi |>.neg_one_pow, one_mul]
    have hOd' : ∑ i ∈ Od, (-1 : ℤ) ^ i.val * v i = -O := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [Od, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Nat.odd_iff.mpr hi |>.neg_one_pow, neg_one_mul]
    rw [hsplit, hEv, hOd'] at hcoc; linarith
  have hsumV : ∑ i : Fin (n + 2), v i = 2 * E := by
    have hOd : Finset.univ.filter (fun i : Fin (n + 2) => ¬ i.val % 2 = 0) = Od := by
      ext i; simp only [Od, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 2) => i.val % 2 = 0), hOd]
    change E + O = 2 * E; linarith
  have hsumSq : ∑ i : Fin (n + 2), v i ^ 2 = (∑ i ∈ Ev, v i ^ 2) + (∑ i ∈ Od, v i ^ 2) := by
    have hOd : Finset.univ.filter (fun i : Fin (n + 2) => ¬ i.val % 2 = 0) = Od := by
      ext i; simp only [Od, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← hOd, Finset.sum_filter_add_sum_filter_not]
  let P_Ev : ℤ := ∑ p ∈ (Ev ×ˢ Ev).filter (fun p => p.1 < p.2), v p.1 * v p.2
  let P_Od : ℤ := ∑ p ∈ (Od ×ˢ Od).filter (fun p => p.1 < p.2), v p.1 * v p.2
  have hPsplit :
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter
          (fun p => p.1 < p.2 ∧ p.1.val % 2 = p.2.val % 2), v p.1 * v p.2 = P_Ev + P_Od := by
    have hdisj : Disjoint ((Ev ×ˢ Ev).filter (fun p => p.1 < p.2)) ((Od ×ˢ Od).filter (fun p => p.1 < p.2)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Ev, Od, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp1 hp2; omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr (by
      ext p; simp only [Ev, Od, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]; omega) (fun _ _ => rfl)
  have h2Ev := two_mul_strict_pairs_add_sq Ev v
  have h2Od := two_mul_strict_pairs_add_sq Od v
  have htri : 2 * ∑ i : Fin (n + 2), (v i * (v i - 1)) / 2 = (∑ i : Fin (n + 2), v i ^ 2) - ∑ i : Fin (n + 2), v i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => int_two_mul_tri (v i)
  have hint : (P_Ev + P_Od) + ∑ i : Fin (n + 2), (v i * (v i - 1)) / 2 = E * (E - 1) := by
    have h2 : 2 * ((P_Ev + P_Od) + ∑ i : Fin (n + 2), (v i * (v i - 1)) / 2) = 2 * (E * (E - 1)) := by
      have hA : 2 * P_Ev + ∑ i ∈ Ev, v i ^ 2 = E ^ 2 := h2Ev
      have hB : 2 * P_Od + ∑ i ∈ Od, v i ^ 2 = O ^ 2 := h2Od
      have hE2 : 2 * (E * (E - 1)) = E ^ 2 + O ^ 2 - 2 * E := by rw [← hEO]; ring
      linarith [hA, hB, hsumSq, hsumV, htri, hE2]
    linarith
  have hmod2 : (((P_Ev + P_Od : ℤ) + ∑ i : Fin (n + 2), (v i * (v i - 1)) / 2 : ℤ) : ZMod 2) = 0 := by
    rw [hint]
    rcases Int.even_or_odd E with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) by ring, Int.cast_mul]
      change (2 : ZMod 2) * _ = 0; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
    · rw [hk, show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by ring, Int.cast_mul]
      change (2 : ZMod 2) * _ = 0; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  rw [Int.cast_add, ← hPsplit, Int.cast_sum, Int.cast_sum] at hmod2
  have h1 : (∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter
        (fun p => p.1 < p.2 ∧ p.1.val % 2 = p.2.val % 2), ((v p.1 * v p.2 : ℤ) : ZMod 2)) =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter
        (fun p => p.1 < p.2 ∧ p.1.val % 2 = p.2.val % 2),
        reduceMod2Cochain S n c.1 (S.δ p.1 σ) * reduceMod2Cochain S n c.1 (S.δ p.2 σ) :=
    Finset.sum_congr rfl fun p _ => Int.cast_mul _ _
  rw [h1] at hmod2
  have h2 := congrArg (· + (∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter
      (fun p => p.1 < p.2 ∧ p.1.val % 2 = p.2.val % 2),
      reduceMod2Cochain S n c.1 (S.δ p.1 σ) * reduceMod2Cochain S n c.1 (S.δ p.2 σ))) hmod2
  rw [add_comm _ (∑ i : Fin (n + 2), _), add_assoc, Mod2CapProduct.zmod2_add_self, add_zero, zero_add] at h2
  exact h2

/-- Every oriented rank-`r` real vector bundle (`r ≥ 1`) over a compact base has `w_1(E) = 0`. -/
theorem bundleSWClass_one_eq_zero_of_oriented {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r : ℕ} (hr : 1 ≤ r) {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (O : OrientedVectorBundle r E) :
    bundleSWClass r E 1 = 0 := by
  apply (thomCupEquiv r E 1).injective
  rw [map_zero]
  change thomCupMap (EuclideanSpace ℝ (Fin r)) E 1 (thomClass r E) (bundleSWClass r E 1) = 0
  rw [bundleSWClass_spec]; unfold thomClass; rw [← reduceMod2Rel_intThomClassGen O]
  change relCohomologyCast _ _ (Nat.add_comm r 1) (relSq _ _ r 1 (reduceMod2Rel _ _ r (intThomClass O))) = 0
  rw [relSq_one_reduceMod2Rel_eq_zero _ _ hr (intThomClass O), map_zero]

/-! ### 2. Mod-2 Gysin Exactness and Injectivity When `w_r(E) = 0` -/

private lemma pair_exact_abs (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (Mod2CapProduct.cohomologyMap A.ι n) = LinearMap.range (relToAbs S A n) := by
  ext x; refine Quotient.inductionOn' x fun α => ?_; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hα; change Mod2CapProduct.cohomologyMk (A : SSet.{0}) n _ = 0 at hα
    rw [Mod2CapProduct.cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hα
    cases n with
    | zero =>
      have h0 : (⟨Mod2CapProduct.cochainMap A.ι 0 α.1, _⟩ : Mod2CapProduct.cocycles (A : SSet.{0}) 0) = 0 := hα
      exact ⟨Mod2CapProduct.relCohomologyMk S A 0 ⟨α.1, congrArg Subtype.val h0, α.2⟩, rfl⟩
    | succ k =>
      rcases hα with ⟨γ, hγ⟩
      have hγ' : Mod2CapProduct.coboundary (A : SSet.{0}) k γ = Mod2CapProduct.cochainMap A.ι (k + 1) α.1 :=
        congrArg Subtype.val hγ
      let β := α.1 + Mod2CapProduct.coboundary S k (Mod2CapProduct.extendZero S A k γ)
      have hβr : β ∈ Mod2CapProduct.relCochains S A (k + 1) := by
        change Mod2CapProduct.cochainMap A.ι (k + 1) β = 0
        rw [map_add, Mod2CapProduct.cochainMap_coboundary, Mod2CapProduct.cochainMap_extendZero, hγ']
        funext σ; exact Mod2CapProduct.zmod2_add_self _
      have hβc : β ∈ Mod2CapProduct.cocycles S (k + 1) := by
        change Mod2CapProduct.coboundary S (k + 1) β = 0
        rw [map_add, show Mod2CapProduct.coboundary S (k + 1) α.1 = 0 from α.2,
          Mod2CapProduct.coboundary_coboundary, add_zero]
      refine ⟨Mod2CapProduct.relCohomologyMk S A (k + 1) ⟨β, hβr, hβc⟩, ?_⟩
      change Mod2CapProduct.cohomologyMk S (k + 1) ⟨β, hβc⟩ = Mod2CapProduct.cohomologyMk S (k + 1) α
      rw [← sub_eq_zero, ← map_sub, Mod2CapProduct.cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨Mod2CapProduct.extendZero S A k γ, Subtype.ext (funext fun σ => ?_)⟩
      change Mod2CapProduct.coboundary S k (Mod2CapProduct.extendZero S A k γ) σ =
        (α.1 σ + Mod2CapProduct.coboundary S k (Mod2CapProduct.extendZero S A k γ) σ) - α.1 σ
      rw [Mod2CapProduct.zmod2_sub_eq_add, add_comm (α.1 σ), add_assoc, Mod2CapProduct.zmod2_add_self, add_zero]
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun β hβ => ?_) hy; rw [← hβ]
    change Mod2CapProduct.cohomologyMk (A : SSet.{0}) n _ = 0
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    convert Submodule.zero_mem (Mod2CapProduct.coboundaries (A : SSet.{0}) n)
    exact Subtype.ext β.2.1

/-- Continuous projection from the nonzero-vector complement `E \ 0` to the base `B`. -/
def nonzeroProj {B : Type} [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] :
    C(↥(nonzeroSet (EuclideanSpace ℝ (Fin r)) E), B) :=
  ⟨fun p => p.1.1, (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin r)) E).comp continuous_subtype_val⟩

/-- **Mod-2 Gysin exactness at degree `r`:** an element `x ∈ H^r(B; 𝔽₂)` pulls back to `0` on
`E \ 0` if and only if it is a `H^0(B; 𝔽₂)`-multiple of the top Stiefel–Whitney class `w_r(E)`. -/
theorem gysin_proj_ker_eq_range_euler {B : Type} [TopologicalSpace B] [CompactSpace B]
    (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (x : topCohomology B r) :
    Mod2CapProduct.cohomologyMap (topSSetMap (nonzeroProj r E)) r x = 0 ↔
      ∃ c : topCohomology B 0,
        x = Mod2CapProduct.cohomologyCast (topSSet B) (Nat.zero_add r)
          (Mod2CapProduct.cup (topSSet B) c (bundleSWClass r E r)) := by
  let F := EuclideanSpace ℝ (Fin r)
  let E_tot := Bundle.TotalSpace F E
  let A : (topSSet E_tot).Subcomplex := subspaceSubcomplex E_tot (nonzeroSet F E)
  let π : C(E_tot, B) := ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩
  let z : C(B, E_tot) := zeroSection F E
  let ι : C(↥(nonzeroSet F E), E_tot) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : ∀ y : topCohomology B r,
      Mod2CapProduct.cohomologyMap (topSSetMap (nonzeroProj r E)) r y =
        Mod2CapProduct.cohomologyMap (topSSetMap ι) r (Mod2CapProduct.cohomologyMap (topSSetMap π) r y) := fun y =>
    Quotient.inductionOn' y fun α => congrArg (cohomologyMk _ r) (Subtype.ext (funext fun σ =>
      congrArg α.1 (((TopCat.of B).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
  let eSub : (A : SSet.{0}) ≅ topSSet ↥(nonzeroSet F E) :=
    { hom := { app := fun m => TypeCat.ofHom fun σ => ((TopCat.of _).toSSetObjEquiv m).symm
                  ⟨fun t => ⟨((TopCat.of E_tot).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩,
                    ((TopCat.of E_tot).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
               naturality := fun _ _ _ => by
                 ext σ; apply ((TopCat.of _).toSSetObjEquiv _).injective; exact ContinuousMap.ext fun _ => rfl }
      inv := { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ι).app m τ,
                  by rintro _ ⟨t, rfl⟩; exact (((TopCat.of _).toSSetObjEquiv m τ) t).2⟩
               naturality := fun _ _ _ => by
                 ext τ; apply Subtype.ext; apply ((TopCat.of E_tot).toSSetObjEquiv _).injective; exact ContinuousMap.ext fun _ => rfl }
      hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of E_tot).toSSetObjEquiv m).injective; exact ContinuousMap.ext fun _ => rfl
      inv_hom_id := by ext m τ; apply ((TopCat.of _).toSSetObjEquiv m).injective; exact ContinuousMap.ext fun _ => rfl }
  have hι_iff : ∀ y : topCohomology E_tot r,
      Mod2CapProduct.cohomologyMap (topSSetMap ι) r y = 0 ↔ Mod2CapProduct.cohomologyMap A.ι r y = 0 := fun y => by
    have hfac : Mod2CapProduct.cohomologyMap A.ι r y =
        Mod2CapProduct.cohomologyMap eSub.hom r (Mod2CapProduct.cohomologyMap (topSSetMap ι) r y) :=
      Quotient.inductionOn' y fun _ => congrArg (cohomologyMk _ r) (Subtype.ext rfl)
    rw [hfac]
    exact ⟨fun h => by rw [h, map_zero],
      fun h => (cohomologyMap_bijective_of_iso eSub r).1 (h.trans (map_zero _).symm)⟩
  have hzπ : ∀ {k : ℕ} (y : topCohomology B k),
      Mod2CapProduct.cohomologyMap (topSSetMap z) k (Mod2CapProduct.cohomologyMap (topSSetMap π) k y) = y := fun y =>
    Quotient.inductionOn' y fun α => congrArg (cohomologyMk _ _) (Subtype.ext (funext fun σ =>
      congrArg α.1 (((TopCat.of B).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
  have hrelToAbs_cup : ∀ (a : topCohomology E_tot 0) (u : topRelCohomology E_tot (nonzeroSet F E) r),
      relToAbs (topSSet E_tot) A (0 + r) (cupRelRight (topSSet E_tot) A a u) =
        Mod2CapProduct.cup (topSSet E_tot) a (relToAbs (topSSet E_tot) A r u) := fun a u =>
    Quotient.inductionOn' a fun _ => Quotient.inductionOn' u fun _ => rfl
  have hrelToAbs_cast : ∀ {m k : ℕ} (h : m = k) (u : topRelCohomology E_tot (nonzeroSet F E) m),
      relToAbs (topSSet E_tot) A k (relCohomologyCast (topSSet E_tot) A h u) =
        Mod2CapProduct.cohomologyCast (topSSet E_tot) h (relToAbs (topSSet E_tot) A m u) := by
    rintro m _ rfl u; rfl
  have hz_cast : ∀ {m k : ℕ} (h : m = k) (y : topCohomology E_tot m),
      Mod2CapProduct.cohomologyMap (topSSetMap z) k (Mod2CapProduct.cohomologyCast (topSSet E_tot) h y) =
        Mod2CapProduct.cohomologyCast (topSSet B) h (Mod2CapProduct.cohomologyMap (topSSetMap z) m y) := by
    rintro m _ rfl y; rfl
  have hz_cup : ∀ (a : topCohomology E_tot 0) (b : topCohomology E_tot r),
      Mod2CapProduct.cohomologyMap (topSSetMap z) (0 + r) (Mod2CapProduct.cup (topSSet E_tot) a b) =
        Mod2CapProduct.cup (topSSet B) (Mod2CapProduct.cohomologyMap (topSSetMap z) 0 a)
          (Mod2CapProduct.cohomologyMap (topSSetMap z) r b) := fun a b =>
    Quotient.inductionOn' a fun _ => Quotient.inductionOn' b fun _ => rfl
  rw [hcomp, hι_iff]
  change Mod2CapProduct.cohomologyMap (topSSetMap π) r x ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap A.ι r) ↔ _
  rw [pair_exact_abs]
  constructor
  · rintro ⟨u, hu⟩
    let c := (thomCupEquiv r E 0).symm (relCohomologyCast (topSSet E_tot) A (Nat.zero_add r).symm u)
    have huc : u = relCohomologyCast (topSSet E_tot) A (Nat.zero_add r) (thomCupMap F E 0 (thomClass r E) c) := by
      have h1 : thomCupMap F E 0 (thomClass r E) c = relCohomologyCast (topSSet E_tot) A (Nat.zero_add r).symm u :=
        (thomCupEquiv r E 0).apply_symm_apply _
      rw [h1]
      have hcast : ∀ {a b : ℕ} (h : a = b) (v : topRelCohomology E_tot (nonzeroSet F E) b),
          relCohomologyCast (topSSet E_tot) A h (relCohomologyCast (topSSet E_tot) A h.symm v) = v := by
        rintro a _ rfl v; rfl
      exact (hcast (Nat.zero_add r) u).symm
    refine ⟨c, ?_⟩
    have h1 := congrArg (Mod2CapProduct.cohomologyMap (topSSetMap z) r) hu
    rw [hzπ, huc, hrelToAbs_cast] at h1
    dsimp only [thomCupMap, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [hrelToAbs_cup, hz_cast, hz_cup, hzπ, ← bundleSWClass_top_eq_euler r E] at h1
    exact h1.symm
  · rintro ⟨c, rfl⟩
    let H : ContinuousMap.Homotopy (ContinuousMap.id E_tot) (z.comp π) :=
      { toFun := fun q => Bundle.TotalSpace.mk' F q.2.1 ((1 - (q.1 : ℝ)) • q.2.2)
        continuous_toFun := by
          rw [continuous_iff_continuousAt]; intro ⟨s₀, p₀⟩
          rw [FiberBundle.continuousAt_totalSpace]
          refine ⟨((FiberBundle.continuous_proj F E).comp continuous_snd).continuousAt, ?_⟩
          set t := trivializationAt F E p₀.1
          have hmem : ∀ᶠ q : unitInterval × E_tot in 𝓝 (s₀, p₀), q.2.1 ∈ t.baseSet :=
            (((FiberBundle.continuous_proj F E).isOpen_preimage _ t.open_baseSet).preimage continuous_snd).mem_nhds
              (mem_baseSet_trivializationAt F E p₀.1)
          have ht_snd : ContinuousAt (fun q : unitInterval × E_tot => (t q.2).2) (s₀, p₀) :=
            (((FiberBundle.continuousAt_totalSpace (F := F) (E := E) id).mp continuousAt_id).2).comp continuousAt_snd
          have hcont : ContinuousAt (fun q : unitInterval × E_tot => (1 - (q.1 : ℝ)) • (t q.2).2) (s₀, p₀) :=
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt.smul ht_snd
          refine hcont.congr ?_
          filter_upwards [hmem] with ⟨s, p⟩ hp
          have h1 : (t.linearMapAt ℝ p.1) ((1 - (s : ℝ)) • p.2) = (t (Bundle.TotalSpace.mk' F p.1 ((1 - (s : ℝ)) • p.2))).2 := by
            rw [Bundle.Trivialization.linearMapAt_apply, if_pos hp]
          have h2 : (t.linearMapAt ℝ p.1) p.2 = (t p).2 := by
            rw [Bundle.Trivialization.linearMapAt_apply, if_pos hp]
          rw [← h1, map_smul, h2]
        map_zero_left := fun ⟨b, v⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))
        map_one_left := fun ⟨b, v⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [z, zeroSection])) }
    have hπz : ∀ y : topCohomology E_tot r,
        Mod2CapProduct.cohomologyMap (topSSetMap π) r (Mod2CapProduct.cohomologyMap (topSSetMap z) r y) = y := fun y => by
      have hcomp' : Mod2CapProduct.cohomologyMap (topSSetMap π) r (Mod2CapProduct.cohomologyMap (topSSetMap z) r y) =
          Mod2CapProduct.cohomologyMap (topSSetMap (z.comp π)) r y :=
        Quotient.inductionOn' y fun α => congrArg (cohomologyMk _ r) (Subtype.ext (funext fun σ =>
          congrArg α.1 (((TopCat.of E_tot).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
      rw [hcomp', ← LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy H r) y]
      exact Quotient.inductionOn' y fun α => congrArg (cohomologyMk _ r) (Subtype.ext (funext fun σ =>
        congrArg α.1 (((TopCat.of E_tot).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
    refine ⟨relCohomologyCast (topSSet E_tot) A (Nat.zero_add r) (thomCupMap F E 0 (thomClass r E) c), ?_⟩
    rw [hrelToAbs_cast]
    dsimp only [thomCupMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hrelToAbs_cup, bundleSWClass_top_eq_euler r E]
    have hπ_cast : ∀ {m k : ℕ} (h : m = k) (y : topCohomology B m),
        Mod2CapProduct.cohomologyMap (topSSetMap π) k (Mod2CapProduct.cohomologyCast (topSSet B) h y) =
          Mod2CapProduct.cohomologyCast (topSSet E_tot) h (Mod2CapProduct.cohomologyMap (topSSetMap π) m y) := by
      rintro m _ rfl y; rfl
    have hπ_cup : ∀ (a : topCohomology B 0) (b : topCohomology B r),
        Mod2CapProduct.cohomologyMap (topSSetMap π) (0 + r) (Mod2CapProduct.cup (topSSet B) a b) =
          Mod2CapProduct.cup (topSSet E_tot) (Mod2CapProduct.cohomologyMap (topSSetMap π) 0 a)
            (Mod2CapProduct.cohomologyMap (topSSetMap π) r b) := fun a b =>
      Quotient.inductionOn' a fun _ => Quotient.inductionOn' b fun _ => rfl
    rw [hπ_cast, hπ_cup, hπz]

/-- If `w_r(E) = 0`, then `π₀^* : H^r(B; 𝔽₂) → H^r(E \ 0; 𝔽₂)` is injective. -/
theorem gysin_proj_injective_of_topSW_eq_zero {B : Type} [TopologicalSpace B] [CompactSpace B]
    (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hw : bundleSWClass r E r = 0) :
    Function.Injective (Mod2CapProduct.cohomologyMap (topSSetMap (nonzeroProj r E)) r) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rcases (gysin_proj_ker_eq_range_euler r E x).mp hx with ⟨c, rfl⟩
  rw [hw, map_zero, map_zero]

/-! ### 3. Non-Vacuous Sanity Check on Trivial Oriented Rank-2 Bundle -/

/-- Non-vacuous witness: the trivial oriented rank-2 bundle over `PUnit` has `w_1 = 0`, `w_2 = 0`,
and injective projection pullback `H^2(PUnit; 𝔽₂) → H^2(E \ 0; 𝔽₂)`. -/
theorem oriented_triv_rank2_sanity :
    let E := Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))
    bundleSWClass 2 E 1 = 0 ∧ bundleSWClass 2 E 2 = 0 ∧
      Function.Injective (Mod2CapProduct.cohomologyMap (topSSetMap (nonzeroProj 2 E)) 2) := by
  intro E
  have hw1 : bundleSWClass 2 E 1 = 0 :=
    bundleSWClass_one_eq_zero_of_oriented (by omega) (trivialBundleOrientation 2)
  have hw2 : bundleSWClass 2 E 2 = 0 := by
    rw [bundleSWClass_top_eq_euler 2 E]
    have hred := reduceMod2_eulerClassGen (trivialBundleOrientation 2)
    have he0 : eulerClass (trivialBundleOrientation 2) = 0 := (intThomIsomorphism_triv_sanity 2).2.2 (by omega)
    have h0 : reduceMod2 (topSSet PUnit.{1}) 2 (eulerClassGen (trivialBundleOrientation 2)) = 0 := by
      change reduceMod2 (topSSet PUnit.{1}) 2 (eulerClass (trivialBundleOrientation 2)) = 0
      rw [he0, map_zero]
    rw [h0] at hred
    exact hred.symm
  exact ⟨hw1, hw2, gysin_proj_injective_of_topSW_eq_zero 2 E hw2⟩

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
