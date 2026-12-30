/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterWeights

/-!
# Sign-Free Partial-Site Berezin Integration & Uniform `ℓ¹` Contraction

Exploits the paired-variable structure `{psiBarIdx i, psiIdx i} = {2i, 2i+1}` of Grassmann
site variables: for any set of pairs `P` and any `T` disjoint from `pairVars P`, every element
of `T` has an even number of inversions with `pairVars P`, so `wedgeSign (pairVars P) T = 1`.

Main results:
1. `siteVars`, `SupportedOn`, `SupportedOff`, `berezinOn` with exact disjoint Fubini
   (`berezinOn_union`) and left/right extraction of factors supported off `V`
   (`berezinOn_supportedOff_mul_right`, `berezinOn_supportedOff_mul_left`).
2. Exact mass-term contractions: `berezinOn_gExp_massOn`, `berezinOn_massAt_qBar_qPsi`,
   `berezinOn_massAt_qPsi_qBar`.
3. Uniform `ℓ¹` contraction: `grassmannL1Norm_berezinOn_mul_gExp_massOn_le`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

section PartialBerezin
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

/-- All paired Grassmann indices belonging to a subset of pairs `P : Finset (Fin n)`. -/
def pairVars {n : ℕ} (P : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  P.biUnion fun i => {psiBarIdx i, psiIdx i}

lemma mem_pairVars_iff {n : ℕ} {P : Finset (Fin n)} {r : Fin (2 * n)} :
    r ∈ pairVars P ↔ (⟨r.1 / 2, by omega⟩ : Fin n) ∈ P := by
  simp only [pairVars, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩
    · have : (⟨(psiBarIdx i).1 / 2, by omega⟩ : Fin n) = i := Fin.ext (by simp [psiBarIdx])
      rwa [this]
    · have : (⟨(psiIdx i).1 / 2, by omega⟩ : Fin n) = i := Fin.ext (by simp [psiIdx]; omega)
      rwa [this]
  · intro hr; refine ⟨⟨r.1 / 2, by omega⟩, hr, ?_⟩
    rcases Nat.even_or_odd r.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; apply Fin.ext; simp only [psiBarIdx]; omega
    · right; apply Fin.ext; simp only [psiIdx]; omega

lemma psiBarIdx_ne_psiIdx {n : ℕ} (i : Fin n) : psiBarIdx i ≠ psiIdx i := fun h => by
  have := congrArg Fin.val h; simp [psiBarIdx, psiIdx] at this

lemma pairVars_pairwiseDisjoint {n : ℕ} (P : Finset (Fin n)) :
    (P : Set (Fin n)).PairwiseDisjoint (fun i => ({psiBarIdx i, psiIdx i} : Finset (Fin (2 * n)))) := by
  intro i _ j _ hij; show Disjoint _ _; rw [Finset.disjoint_left]; intro r h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have e1 : (⟨r.1 / 2, by omega⟩ : Fin n) = i := by
    rcases h1 with rfl | rfl <;> (apply Fin.ext; simp [psiBarIdx, psiIdx]; try omega)
  have e2 : (⟨r.1 / 2, by omega⟩ : Fin n) = j := by
    rcases h2 with rfl | rfl <;> (apply Fin.ext; simp [psiBarIdx, psiIdx]; try omega)
  exact hij (e1.symm.trans e2)

lemma card_pairVars {n : ℕ} (P : Finset (Fin n)) : (pairVars P).card = 2 * P.card := by
  unfold pairVars; rw [Finset.card_biUnion (pairVars_pairwiseDisjoint P)]
  simp [Finset.card_pair (psiBarIdx_ne_psiIdx _), mul_comm]

lemma invCount_pairVars_even {n : ℕ} (P : Finset (Fin n)) {T : Finset (Fin (2 * n))}
    (hdisj : Disjoint (pairVars P) T) : Even (invCount (pairVars P) T) := by
  unfold invCount pairVars
  rw [Finset.sum_biUnion (pairVars_pairwiseDisjoint P)]
  have hterm : ∀ i ∈ P, (∑ r ∈ ({psiBarIdx i, psiIdx i} : Finset (Fin (2 * n))), (T.filter fun x => x < r).card) =
      2 * (T.filter fun x => x < psiBarIdx i).card := fun i hi => by
    rw [Finset.sum_pair (psiBarIdx_ne_psiIdx i)]
    have heq : T.filter (fun x => x < psiIdx i) = T.filter (fun x => x < psiBarIdx i) := by
      ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hxT, hlt⟩
        have hne : x ≠ psiBarIdx i := fun h =>
          Finset.disjoint_left.mp hdisj (mem_pairVars_iff.mpr (by
            have : (⟨(psiBarIdx i).1 / 2, by omega⟩ : Fin n) = i := Fin.ext (by simp [psiBarIdx])
            rw [h, this]; exact hi)) hxT
        have hne' : x.1 ≠ 2 * i.1 := fun h => hne (Fin.ext h)
        have hlt' : x.1 < 2 * i.1 + 1 := hlt
        exact ⟨hxT, by change x.1 < 2 * i.1; omega⟩
      · rintro ⟨hxT, hlt⟩; exact ⟨hxT, lt_trans hlt (by simp [psiBarIdx, psiIdx])⟩
    rw [heq]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; exact ⟨_, by ring⟩

lemma wedgeSign_pairVars_left {n : ℕ} (P : Finset (Fin n)) {T : Finset (Fin (2 * n))}
    (hdisj : Disjoint (pairVars P) T) : wedgeSign (pairVars P) T = 1 := by
  unfold wedgeSign; exact (invCount_pairVars_even P hdisj).neg_one_pow

lemma wedgeSign_union_pairVars_left {n : ℕ} (P : Finset (Fin n)) {A B : Finset (Fin (2 * n))}
    (hPA : Disjoint (pairVars P) A) (hPB : Disjoint (pairVars P) B) :
    wedgeSign (pairVars P ∪ A) B = wedgeSign A B := by
  unfold wedgeSign
  have hinv : invCount (pairVars P ∪ A) B = invCount (pairVars P) B + invCount A B :=
    Finset.sum_union hPA
  rw [hinv, pow_add, (invCount_pairVars_even P hPB).neg_one_pow, one_mul]

lemma invCount_pairVars_right_even {n : ℕ} (P : Finset (Fin n)) {S : Finset (Fin (2 * n))}
    (hdisj : Disjoint S (pairVars P)) : Even (invCount S (pairVars P)) := by
  unfold invCount
  have hterm : ∀ s ∈ S, Even (((pairVars P).filter fun x => x < s).card) := fun s hs => by
    have hnot : (⟨s.1 / 2, by omega⟩ : Fin n) ∉ P := fun h =>
      Finset.disjoint_right.mp hdisj (mem_pairVars_iff.mpr h) hs
    have heq : (pairVars P).filter (fun x => x < s) = pairVars (P.filter fun i => i.1 < s.1 / 2) := by
      ext r; simp only [Finset.mem_filter, mem_pairVars_iff]; constructor
      · rintro ⟨hrP, hrs⟩
        have hne : (⟨r.1 / 2, by omega⟩ : Fin n) ≠ ⟨s.1 / 2, by omega⟩ := fun h => hnot (h ▸ hrP)
        have hne' : r.1 / 2 ≠ s.1 / 2 := fun h => hne (Fin.ext h)
        have hlt : r.1 < s.1 := hrs
        exact ⟨hrP, by omega⟩
      · rintro ⟨hrP, hlt⟩; exact ⟨hrP, by change r.1 < s.1; omega⟩
    rw [heq, card_pairVars]; exact ⟨_, by ring⟩
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S' hs ih =>
    rw [Finset.sum_insert hs]
    exact (hterm s (Finset.mem_insert_self _ _)).add
      (ih (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hdisj)
        (fun x hx => hterm x (Finset.mem_insert_of_mem hx)))

lemma wedgeSign_union_pairVars_right {n : ℕ} (P : Finset (Fin n)) {A B : Finset (Fin (2 * n))}
    (hPA : Disjoint A (pairVars P)) (hPB : Disjoint B (pairVars P)) :
    wedgeSign A (pairVars P ∪ B) = wedgeSign A B := by
  unfold wedgeSign
  have hsum : invCount A (pairVars P ∪ B) = invCount A (pairVars P) + invCount A B := by
    unfold invCount; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hPB.symm)]
  rw [hsum, pow_add, (invCount_pairVars_right_even P hPA).neg_one_pow, one_mul]

/-- The set of `QIdx` pairs located at sites in `V : Finset (Site4D L)`. -/
def sitePairSet (V : Finset (Site4D L)) : Finset (Fin (nQ L Nf N)) :=
  Finset.univ.filter fun i => ((qcdEquiv L Nf N).symm i).1 ∈ V

/-- All Grassmann variable indices belonging to sites in `V`. -/
def siteVars (V : Finset (Site4D L)) : Finset (Fin (2 * nQ L Nf N)) :=
  pairVars (sitePairSet (Nf := Nf) (N := N) V)

lemma siteVars_empty : siteVars (L := L) (Nf := Nf) (N := N) ∅ = ∅ := by ext; simp [siteVars, mem_pairVars_iff, sitePairSet]
lemma siteVars_univ : siteVars (L := L) (Nf := Nf) (N := N) Finset.univ = Finset.univ := by ext; simp [siteVars, mem_pairVars_iff, sitePairSet]
lemma siteVars_union (V₁ V₂ : Finset (Site4D L)) : siteVars (Nf := Nf) (N := N) (V₁ ∪ V₂) = siteVars V₁ ∪ siteVars V₂ := by ext; simp [siteVars, mem_pairVars_iff, sitePairSet]

lemma disjoint_siteVars_of_disjoint {V₁ V₂ : Finset (Site4D L)} (h : Disjoint V₁ V₂) :
    Disjoint (siteVars (Nf := Nf) (N := N) V₁) (siteVars V₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mp (mem_pairVars_iff.mp h1)).2
      (Finset.mem_filter.mp (mem_pairVars_iff.mp h2)).2

/-- Support predicate: `a` uses only Grassmann variables at sites in `V`. -/
def SupportedOn (V : Finset (Site4D L)) (a : Grassmann (2 * nQ L Nf N)) : Prop :=
  ∀ S, a S ≠ 0 → S ⊆ siteVars (Nf := Nf) (N := N) V

/-- Support predicate: `a` uses no Grassmann variables at sites in `V`. -/
def SupportedOff (V : Finset (Site4D L)) (a : Grassmann (2 * nQ L Nf N)) : Prop :=
  ∀ S, a S ≠ 0 → Disjoint S (siteVars (Nf := Nf) (N := N) V)

lemma supportedOff_of_supportedOn_disjoint {V W : Finset (Site4D L)} {a : Grassmann (2 * nQ L Nf N)}
    (h : SupportedOn W a) (hd : Disjoint W V) : SupportedOff V a := fun S hS =>
  Finset.disjoint_of_subset_left (h S hS) (disjoint_siteVars_of_disjoint hd)

lemma supportedOn_mono {V W : Finset (Site4D L)} (hVW : V ⊆ W) {a : Grassmann (2 * nQ L Nf N)}
    (ha : SupportedOn V a) : SupportedOn W a := fun S hS =>
  (ha S hS).trans fun r hr => by
    rw [siteVars, mem_pairVars_iff, sitePairSet, Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ _, hVW hr.2⟩

lemma supportedOn_one (V : Finset (Site4D L)) : SupportedOn (Nf := Nf) (N := N) V 1 := fun S hS => by
  by_cases h : S = ∅; (subst h; exact Finset.empty_subset _); exact absurd (by simp [one_apply, h]) hS

lemma supportedOn_add {V : Finset (Site4D L)} {a b : Grassmann (2 * nQ L Nf N)}
    (ha : SupportedOn V a) (hb : SupportedOn V b) : SupportedOn V (a + b) := fun S hS => by
  by_cases h1 : a S = 0
  · exact hb S fun h2 => hS (by change a S + b S = 0; rw [h1, h2, add_zero])
  · exact ha S h1

lemma supportedOn_smul {V : Finset (Site4D L)} (c : ℂ) {a : Grassmann (2 * nQ L Nf N)}
    (ha : SupportedOn V a) : SupportedOn V (c • a) := fun S hS =>
  ha S fun h0 => hS (by change c * a S = 0; rw [h0, mul_zero])

lemma supportedOn_mul {V : Finset (Site4D L)} {a b : Grassmann (2 * nQ L Nf N)}
    (ha : SupportedOn V a) (hb : SupportedOn V b) : SupportedOn V (a * b) := fun U hU => by
  rw [mul_apply] at hU
  obtain ⟨S, hSU, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
  have h1 : a S ≠ 0 := fun h => hne (by rw [h, mul_zero, zero_mul])
  have h2 : b (U \ S) ≠ 0 := fun h => hne (by rw [h, mul_zero])
  rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hSU)]
  exact Finset.union_subset (ha S h1) (hb (U \ S) h2)

lemma supportedOn_sum {ι : Type*} {V : Finset (Site4D L)} (s : Finset ι) (f : ι → Grassmann (2 * nQ L Nf N))
    (hf : ∀ i ∈ s, SupportedOn V (f i)) : SupportedOn V (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro S hS; simp at hS
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact supportedOn_add (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma supportedOn_pow {V : Finset (Site4D L)} {a : Grassmann (2 * nQ L Nf N)} (ha : SupportedOn V a) :
    ∀ k : ℕ, SupportedOn V (a ^ k)
  | 0 => supportedOn_one V
  | k + 1 => by rw [pow_succ]; exact supportedOn_mul (supportedOn_pow ha k) ha

lemma supportedOn_gExp {V : Finset (Site4D L)} {a : Grassmann (2 * nQ L Nf N)} (ha : SupportedOn V a) :
    SupportedOn V (gExp a) :=
  supportedOn_sum _ _ fun k _ => supportedOn_smul _ (supportedOn_pow ha k)

lemma supportedOn_qBar {V : Finset (Site4D L)} {x : Site4D L} (hx : x ∈ V) (f : Fin Nf) (α : Fin 4) (a : Fin N) :
    SupportedOn V (qBar x f α a) := fun S hS => by
  have heq : S = {psiBarIdx (qcdEquiv L Nf N (x, f, α, a))} := by
    by_contra hne; exact hS (by simp [qBar, psiBar, gen, monomial_apply, hne])
  rw [heq, Finset.singleton_subset_iff]
  exact mem_pairVars_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have : (⟨(psiBarIdx (qcdEquiv L Nf N (x, f, α, a))).1 / 2, by omega⟩ : Fin (nQ L Nf N)) =
        qcdEquiv L Nf N (x, f, α, a) := Fin.ext (by simp [psiBarIdx])
    rw [this]; simp [hx]⟩)

lemma supportedOn_qPsi {V : Finset (Site4D L)} {x : Site4D L} (hx : x ∈ V) (f : Fin Nf) (α : Fin 4) (a : Fin N) :
    SupportedOn V (qPsi x f α a) := fun S hS => by
  have heq : S = {psiIdx (qcdEquiv L Nf N (x, f, α, a))} := by
    by_contra hne; exact hS (by simp [qPsi, psi, gen, monomial_apply, hne])
  rw [heq, Finset.singleton_subset_iff]
  exact mem_pairVars_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have : (⟨(psiIdx (qcdEquiv L Nf N (x, f, α, a))).1 / 2, by omega⟩ : Fin (nQ L Nf N)) =
        qcdEquiv L Nf N (x, f, α, a) := Fin.ext (by simp [psiIdx]; omega)
    rw [this]; simp [hx]⟩)

lemma supportedOn_massAt (x : Site4D L) : SupportedOn {x} (massAt (Nf := Nf) (N := N) x) :=
  supportedOn_sum _ _ fun f _ => supportedOn_sum _ _ fun α _ => supportedOn_sum _ _ fun a _ =>
    supportedOn_mul (supportedOn_qBar (Finset.mem_singleton_self x) f α a)
      (supportedOn_qPsi (Finset.mem_singleton_self x) f α a)

lemma supportedOn_massOn (V : Finset (Site4D L)) : SupportedOn V (massOn (Nf := Nf) (N := N) V) :=
  supportedOn_sum _ _ fun x hx => supportedOn_mono (Finset.singleton_subset_iff.mpr hx) (supportedOn_massAt x)

/-- **Sign-Free Partial Berezin Integral over sites `V`:**
`(berezinOn V a) T = a (siteVars V ∪ T)` when `Disjoint T (siteVars V)`, else `0`. -/
def berezinOn (V : Finset (Site4D L)) (a : Grassmann (2 * nQ L Nf N)) : Grassmann (2 * nQ L Nf N) :=
  fun T => if Disjoint T (siteVars (Nf := Nf) (N := N) V) then a (siteVars V ∪ T) else 0

lemma berezinOn_add (V : Finset (Site4D L)) (a b : Grassmann (2 * nQ L Nf N)) :
    berezinOn V (a + b) = berezinOn V a + berezinOn V b :=
  grassmann_ext fun T => by
    change (if Disjoint T (siteVars V) then (a + b) (siteVars V ∪ T) else 0) =
      (if Disjoint T (siteVars V) then a (siteVars V ∪ T) else 0) +
      (if Disjoint T (siteVars V) then b (siteVars V ∪ T) else 0)
    split_ifs <;> simp [Grassmann.add_apply]

lemma berezinOn_smul (V : Finset (Site4D L)) (c : ℂ) (a : Grassmann (2 * nQ L Nf N)) :
    berezinOn V (c • a) = c • berezinOn V a :=
  grassmann_ext fun T => by
    change (if Disjoint T (siteVars V) then (c • a) (siteVars V ∪ T) else 0) =
      c * (if Disjoint T (siteVars V) then a (siteVars V ∪ T) else 0)
    split_ifs <;> simp [Grassmann.smul_apply]

lemma berezinOn_sum {ι : Type*} (V : Finset (Site4D L)) (s : Finset ι) (f : ι → Grassmann (2 * nQ L Nf N)) :
    berezinOn V (∑ i ∈ s, f i) = ∑ i ∈ s, berezinOn V (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact grassmann_ext fun T => by simp [berezinOn]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, berezinOn_add, ih]

lemma berezinOn_empty (a : Grassmann (2 * nQ L Nf N)) : berezinOn (∅ : Finset (Site4D L)) a = a :=
  grassmann_ext fun T => by simp [berezinOn, siteVars_empty]

lemma berezinOn_univ_empty (a : Grassmann (2 * nQ L Nf N)) :
    (berezinOn (Finset.univ : Finset (Site4D L)) a) ∅ = berezinInt a := by
  simp [berezinOn, siteVars_univ, berezinInt_apply]

lemma berezinOn_univ_eq (a : Grassmann (2 * nQ L Nf N)) :
    berezinOn (Finset.univ : Finset (Site4D L)) a = berezinInt a • 1 :=
  grassmann_ext fun T => by
    change (if Disjoint T (siteVars Finset.univ) then a (siteVars Finset.univ ∪ T) else 0) =
      berezinInt a * (1 : Grassmann (2 * nQ L Nf N)) T
    rw [siteVars_univ]
    by_cases hT : T = ∅
    · subst hT; simp [berezinInt_apply, one_apply]
    · have hnd : ¬ Disjoint T Finset.univ := fun hd => by
        obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hT
        exact Finset.disjoint_left.mp hd ht (Finset.mem_univ t)
      simp [hnd, one_apply, hT]

/-- Exact disjoint Fubini for partial Berezin integration. -/
lemma berezinOn_union {V₁ V₂ : Finset (Site4D L)} (hd : Disjoint V₁ V₂) (a : Grassmann (2 * nQ L Nf N)) :
    berezinOn (V₁ ∪ V₂) a = berezinOn V₁ (berezinOn V₂ a) :=
  grassmann_ext fun T => by
    have hdV := disjoint_siteVars_of_disjoint (Nf := Nf) (N := N) hd
    unfold berezinOn; rw [siteVars_union]
    by_cases h1 : Disjoint T (siteVars V₁)
    · by_cases h2 : Disjoint T (siteVars V₂)
      · have h12 : Disjoint T (siteVars V₁ ∪ siteVars V₂) := Finset.disjoint_union_right.mpr ⟨h1, h2⟩
        have h3 : Disjoint (siteVars V₁ ∪ T) (siteVars V₂) := Finset.disjoint_union_left.mpr ⟨hdV, h2⟩
        rw [if_pos h12, if_pos h1, if_pos h3, Finset.union_comm (siteVars V₁) (siteVars V₂), Finset.union_assoc]
      · have h12 : ¬ Disjoint T (siteVars V₁ ∪ siteVars V₂) := fun h => h2 (Finset.disjoint_union_right.mp h).2
        have h3 : ¬ Disjoint (siteVars V₁ ∪ T) (siteVars V₂) := fun h => h2 (Finset.disjoint_union_left.mp h).2
        rw [if_neg h12, if_pos h1, if_neg h3]
    · have h12 : ¬ Disjoint T (siteVars V₁ ∪ siteVars V₂) := fun h => h1 (Finset.disjoint_union_right.mp h).1
      rw [if_neg h12, if_neg h1]

lemma berezinOn_supportedOff_mul_right {V : Finset (Site4D L)} {a c : Grassmann (2 * nQ L Nf N)}
    (hc : SupportedOff V c) : berezinOn V (a * c) = berezinOn V a * c :=
  grassmann_ext fun T => by
    rw [mul_apply]; unfold berezinOn
    by_cases hT : Disjoint T (siteVars V)
    · rw [if_pos hT, mul_apply]
      have hterm : ∀ S ∈ (siteVars V ∪ T).powerset, ¬ siteVars V ⊆ S →
          wedgeSign S ((siteVars V ∪ T) \ S) * a S * c ((siteVars V ∪ T) \ S) = 0 := fun S _ hnot => by
        have hc0 : c ((siteVars V ∪ T) \ S) = 0 := by
          by_contra hne; have hdj := hc _ hne
          apply hnot; intro r hr; by_contra hrS
          exact Finset.disjoint_left.mp hdj (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hr, hrS⟩) hr
        rw [hc0, mul_zero]
      rw [← Finset.sum_filter_of_ne (p := fun S => siteVars V ⊆ S) (fun S hS hne => by
        by_contra hnot; exact hne (hterm S hS hnot))]
      refine Finset.sum_bij (fun S _ => S \ siteVars V) ?_ ?_ ?_ ?_
      · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSp, _⟩
        rw [Finset.mem_powerset] at hSp ⊢
        intro r hr; rcases Finset.mem_sdiff.mp hr with ⟨hrS, hrV⟩
        exact (Finset.mem_union.mp (hSp hrS)).resolve_left hrV
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2,
          ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2, heq]
      · intro S' hS'; have hS'T := Finset.mem_powerset.mp hS'
        refine ⟨siteVars V ∪ S', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset Finset.subset_union_left (hS'T.trans Finset.subset_union_right)), Finset.subset_union_left⟩, ?_⟩
        ext r; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hr, hrV⟩ => hr.resolve_left hrV,
          fun hr => ⟨Or.inr hr, fun hrV => Finset.disjoint_left.mp hT (hS'T hr) hrV⟩⟩
      · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSp, hVS⟩
        set S' := S \ siteVars V
        have hS_eq : S = siteVars V ∪ S' := (Finset.union_sdiff_of_subset hVS).symm
        have hS'T : S' ⊆ T := fun r hr => (Finset.mem_union.mp (Finset.mem_powerset.mp hSp (Finset.mem_sdiff.mp hr).1)).resolve_left (Finset.mem_sdiff.mp hr).2
        have hS'V : Disjoint S' (siteVars V) := Finset.disjoint_of_subset_left hS'T hT
        have hcomp : (siteVars V ∪ T) \ S = T \ S' := by
          ext r; simp only [Finset.mem_sdiff, Finset.mem_union, S']
          exact ⟨fun ⟨hr, hrS⟩ => ⟨hr.resolve_left fun hrV => hrS (hVS hrV), fun ⟨h1, _⟩ => hrS h1⟩,
            fun ⟨hrT, hrS'⟩ => ⟨Or.inr hrT, fun hrS => hrS' ⟨hrS, fun hrV => Finset.disjoint_left.mp hT hrT hrV⟩⟩⟩
        rw [hcomp, if_pos hS'V, ← hS_eq, show wedgeSign S (T \ S') = wedgeSign S' (T \ S') by
          rw [hS_eq]; exact wedgeSign_union_pairVars_left _ hS'V.symm (Finset.disjoint_of_subset_right Finset.sdiff_subset hT.symm)]
    · rw [if_neg hT]; symm; refine Finset.sum_eq_zero fun S hS => ?_
      by_cases hSV : Disjoint S (siteVars V)
      · rw [if_pos hSV]
        have hc0 : c (T \ S) = 0 := by
          by_contra hne; have hdj := hc _ hne
          apply hT; rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)]
          exact Finset.disjoint_union_left.mpr ⟨hSV, hdj⟩
        rw [hc0, mul_zero]
      · rw [if_neg hSV, mul_zero, zero_mul]

lemma berezinOn_supportedOff_mul_left {V : Finset (Site4D L)} {a c : Grassmann (2 * nQ L Nf N)}
    (hc : SupportedOff V c) : berezinOn V (c * a) = c * berezinOn V a :=
  grassmann_ext fun T => by
    rw [mul_apply]; unfold berezinOn
    by_cases hT : Disjoint T (siteVars V)
    · rw [if_pos hT, mul_apply]
      have hterm : ∀ S ∈ (siteVars V ∪ T).powerset, ¬ S ⊆ T →
          wedgeSign S ((siteVars V ∪ T) \ S) * c S * a ((siteVars V ∪ T) \ S) = 0 := fun S hS hnot => by
        have hc0 : c S = 0 := by
          by_contra hne; have hdj := hc S hne
          apply hnot; intro r hr
          exact (Finset.mem_union.mp (Finset.mem_powerset.mp hS hr)).resolve_left (Finset.disjoint_left.mp hdj hr)
        rw [hc0, mul_zero, zero_mul]
      rw [← Finset.sum_filter_of_ne (p := fun S => S ⊆ T) (fun S hS hne => by
        by_contra hnot; exact hne (hterm S hS hnot))]
      refine Finset.sum_bij (fun S _ => S) ?_ (fun _ _ _ _ h => h) ?_ ?_
      · intro S hS; exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hS).2
      · intro S hS; have hST := Finset.mem_powerset.mp hS
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hST.trans Finset.subset_union_right), hST⟩, rfl⟩
      · intro S hS; have hST := (Finset.mem_filter.mp hS).2
        have hcomp : (siteVars V ∪ T) \ S = siteVars V ∪ (T \ S) := by
          ext r; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hr, hrS⟩ => hr.imp id (fun h => ⟨h, hrS⟩),
            fun h => h.elim (fun hrV => ⟨Or.inl hrV, fun hrS => Finset.disjoint_left.mp hT (hST hrS) hrV⟩)
              (fun ⟨hrT, hrS⟩ => ⟨Or.inr hrT, hrS⟩)⟩
        have hdjTS : Disjoint (T \ S) (siteVars V) := Finset.disjoint_of_subset_left Finset.sdiff_subset hT
        rw [hcomp, if_pos hdjTS,
          show wedgeSign S (siteVars (Nf := Nf) (N := N) V ∪ T \ S) = wedgeSign S (T \ S) from
            wedgeSign_union_pairVars_right (sitePairSet (Nf := Nf) (N := N) V)
              (Finset.disjoint_of_subset_left hST hT) hdjTS]
    · rw [if_neg hT]; symm; refine Finset.sum_eq_zero fun S hS => ?_
      by_cases hTS : Disjoint (T \ S) (siteVars V)
      · rw [if_pos hTS]
        have hc0 : c S = 0 := by
          by_contra hne; have hdj := hc S hne
          apply hT; rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)]
          exact Finset.disjoint_union_left.mpr ⟨hdj, hTS⟩
        rw [hc0, mul_zero, zero_mul]
      · rw [if_neg hTS, mul_zero]

lemma berezinOn_supportedOn {V : Finset (Site4D L)} {b : Grassmann (2 * nQ L Nf N)}
    (hb : SupportedOn V b) : berezinOn V b = b (siteVars V) • 1 :=
  grassmann_ext fun T => by
    unfold berezinOn
    by_cases hT : T = ∅
    · subst hT; simp [one_apply]
    · simp only [one_apply, hT, ↓reduceIte, Grassmann.smul_apply, mul_zero]
      split_ifs with hd
      · by_contra hne
        obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hT
        exact Finset.disjoint_left.mp hd ht (hb _ hne (Finset.mem_union_right _ ht))
      · rfl

private lemma gen_mul_gen_of_lt' {m : ℕ} {i j : Fin m} (hij : i < j) :
    gen i * gen j = monomial {i, j} := by
  have h := list_prod_gen_of_pairwise_lt [i, j] (by simp [hij])
  simpa [List.prod_cons, List.prod_nil, mul_one, List.toFinset_cons] using h

private lemma psiBar_mul_psi_sq_zero' {n : ℕ} (i : Fin n) :
    (psiBar i * psi i) * (psiBar i * psi i) = 0 := by
  rw [mul_assoc, ← mul_assoc (psi i), psi, psiBar, gen_mul_comm, neg_mul, mul_neg,
    ← mul_assoc (gen (psiBarIdx i)), ← mul_assoc (gen (psiBarIdx i)), gen_mul_self,
    zero_mul, zero_mul, neg_zero]

def oneAddPairE {n : ℕ} (i : Fin n) : EvenGrassmann (2 * n) :=
  ⟨1 + psiBar i * psi i, isEven_one.add (isEven_psiBar_mul_psi i i)⟩

lemma gExp_massOn_eq_prod (V : Finset (Site4D L)) :
    gExp (massOn (Nf := Nf) (N := N) V) = (∏ i ∈ sitePairSet (Nf := Nf) (N := N) V, oneAddPairE i).1 := by
  have hm : massOn (Nf := Nf) (N := N) V = ∑ i ∈ sitePairSet (Nf := Nf) (N := N) V, psiBar i * psi i := by
    unfold massOn massAt
    trans ∑ x ∈ V, ∑ p : Fin Nf × Fin 4 × Fin N, qBar x p.1 p.2.1 p.2.2 * qPsi x p.1 p.2.1 p.2.2
    · refine Finset.sum_congr rfl fun _ _ => ?_; simp_rw [Fintype.sum_prod_type]
    · rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => qcdEquiv L Nf N (p.1, p.2.1, p.2.2.1, p.2.2.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨_, _, _, _⟩ hp; simp only [sitePairSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact (Finset.mem_product.mp hp).1
      · intro ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h; simpa using (qcdEquiv L Nf N).injective h
      · intro i hi; let q := (qcdEquiv L Nf N).symm i
        exact ⟨(q.1, q.2.1, q.2.2.1, q.2.2.2), Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩,
          (qcdEquiv L Nf N).apply_symm_apply i⟩
  rw [hm]
  let fE : Fin (nQ L Nf N) → EvenGrassmann (2 * nQ L Nf N) := fun i => ⟨psiBar i * psi i, isEven_psiBar_mul_psi i i⟩
  have hE := EvenGrassmann.gExpE_sum (sitePairSet (Nf := Nf) (N := N) V) fE (fun i _ => psiBar_mul_psi_empty i i)
  have h1 : gExp (∑ i ∈ sitePairSet (Nf := Nf) (N := N) V, psiBar i * psi i) =
      (EvenGrassmann.gExpE (∑ i ∈ sitePairSet (Nf := Nf) (N := N) V, fE i)).1 := by
    rw [EvenGrassmann.val_gExpE, EvenGrassmann.val_sum]
  rw [h1, hE]
  exact congrArg (fun x : EvenGrassmann (2 * nQ L Nf N) => x.1)
    (Finset.prod_congr rfl fun i _ => EvenGrassmann.ext (gExp_of_sq_zero (psiBar_mul_psi_sq_zero' i)))

lemma prod_oneAddPairE_apply {n : ℕ} (Q : Finset (Fin n)) (B : Finset (Fin (2 * n))) :
    (∏ i ∈ Q, oneAddPairE i).1 B = if ∃ R ⊆ Q, B = pairVars R then 1 else 0 := by
  have hmem_bar : ∀ j : Fin n, (⟨(psiBarIdx j).1 / 2, by omega⟩ : Fin n) = j := fun j => Fin.ext (by simp [psiBarIdx])
  have hmem_psi : ∀ j : Fin n, (⟨(psiIdx j).1 / 2, by omega⟩ : Fin n) = j := fun j => Fin.ext (by simp [psiIdx]; omega)
  induction Q using Finset.induction_on generalizing B with
  | empty =>
    simp only [Finset.prod_empty, EvenGrassmann.val_one, one_apply]
    by_cases hB : B = ∅
    · subst hB; rw [if_pos rfl, if_pos ⟨∅, Finset.Subset.rfl, by simp [pairVars]⟩]
    · rw [if_neg hB, if_neg]; rintro ⟨R, hR, rfl⟩; rw [Finset.subset_empty.mp hR] at hB; exact hB (by simp [pairVars])
  | insert j Q hj ih =>
    rw [Finset.prod_insert hj, EvenGrassmann.val_mul, show (oneAddPairE j).1 = 1 + psiBar j * psi j from rfl, one_add_mul]
    change (∏ i ∈ Q, oneAddPairE i).1 B + ((psiBar j * psi j) * (∏ i ∈ Q, oneAddPairE i).1) B = _
    have hpm : psiBar j * psi j = monomial {psiBarIdx j, psiIdx j} := by
      rw [psiBar, psi, gen_mul_gen_of_lt' (by simp [psiBarIdx, psiIdx])]
    have h2 : ((psiBar j * psi j) * (∏ i ∈ Q, oneAddPairE i).1) B =
        if ∃ R ⊆ Q, B = pairVars (insert j R) then 1 else 0 := by
      rw [hpm, mul_apply]
      by_cases hsub : {psiBarIdx j, psiIdx j} ⊆ B
      · rw [Finset.sum_eq_single {psiBarIdx j, psiIdx j}]
        · rw [monomial_apply, if_pos rfl, ih (B \ {psiBarIdx j, psiIdx j})]
          have hws : wedgeSign {psiBarIdx j, psiIdx j} (B \ {psiBarIdx j, psiIdx j}) = 1 := by
            have hpair : ({psiBarIdx j, psiIdx j} : Finset (Fin (2 * n))) = pairVars {j} := by simp [pairVars]
            rw [hpair]; exact wedgeSign_pairVars_left {j} (by rw [← hpair]; exact Finset.disjoint_sdiff)
          rw [hws, one_mul, one_mul]
          by_cases hR : ∃ R ⊆ Q, B \ {psiBarIdx j, psiIdx j} = pairVars R
          · rcases hR with ⟨R, hRQ, hBeq⟩
            have hBins : B = pairVars (insert j R) := by
              rw [← Finset.union_sdiff_of_subset hsub, hBeq]
              ext r; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_pairVars_iff]
              constructor
              · exact fun h => h.elim (fun h1 => Or.inl (h1.elim (fun h => h ▸ hmem_bar j) (fun h => h ▸ hmem_psi j))) Or.inr
              · rintro (hr | hr)
                · left; rcases Nat.even_or_odd r.1 with ⟨k, hk⟩ | ⟨k, hk⟩
                  · left; apply Fin.ext; simp only [psiBarIdx]; have := congrArg Fin.val hr; dsimp at this; omega
                  · right; apply Fin.ext; simp only [psiIdx]; have := congrArg Fin.val hr; dsimp at this; omega
                · exact Or.inr hr
            rw [if_pos ⟨R, hRQ, hBeq⟩, if_pos ⟨R, hRQ, hBins⟩]
          · rw [if_neg hR, if_neg]; rintro ⟨R, hRQ, rfl⟩; apply hR; refine ⟨R, hRQ, ?_⟩
            ext r; simp only [Finset.mem_sdiff, mem_pairVars_iff, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ⟨h1, h2⟩ => h1.resolve_left fun h => h2 ?_,
              fun hr => ⟨Or.inr hr, by rintro (rfl | rfl); rw [hmem_bar] at hr; exact hj (hRQ hr); rw [hmem_psi] at hr; exact hj (hRQ hr)⟩⟩
            rcases Nat.even_or_odd r.1 with ⟨k, hk⟩ | ⟨k, hk⟩
            · left; apply Fin.ext; simp only [psiBarIdx]; have := congrArg Fin.val h; dsimp at this; omega
            · right; apply Fin.ext; simp only [psiIdx]; have := congrArg Fin.val h; dsimp at this; omega
        · intro S _ hne; rw [monomial_apply, if_neg hne, mul_zero, zero_mul]
        · intro hnot; exact absurd (Finset.mem_powerset.mpr hsub) hnot
      · rw [Finset.sum_eq_zero (fun S hS => by
          have hne : S ≠ {psiBarIdx j, psiIdx j} := fun h => hsub (h ▸ Finset.mem_powerset.mp hS)
          rw [monomial_apply, if_neg hne, mul_zero, zero_mul]),
          if_neg (fun ⟨R, _, hB⟩ => hsub (hB ▸ Finset.subset_biUnion_of_mem (fun i => ({psiBarIdx i, psiIdx i} : Finset (Fin (2 * n)))) (Finset.mem_insert_self j R)))]
    rw [ih B, h2]
    by_cases h1 : ∃ R ⊆ Q, B = pairVars R
    · have h2f : ¬ ∃ R ⊆ Q, B = pairVars (insert j R) := by
        rintro ⟨R₂, _, hB2⟩; rcases h1 with ⟨R₁, hR₁Q, hB1⟩
        have hin : psiBarIdx j ∈ pairVars R₁ := hB1 ▸ hB2.symm ▸ (mem_pairVars_iff.mpr (by rw [hmem_bar]; exact Finset.mem_insert_self j R₂))
        have := mem_pairVars_iff.mp hin; rw [hmem_bar] at this; exact hj (hR₁Q this)
      rw [if_pos h1, if_neg h2f, add_zero, if_pos]
      rcases h1 with ⟨R, hRQ, hB⟩; exact ⟨R, hRQ.trans (Finset.subset_insert _ _), hB⟩
    · rw [if_neg h1, zero_add]
      by_cases h2t : ∃ R ⊆ Q, B = pairVars (insert j R)
      · rcases h2t with ⟨R, hRQ, hB⟩; rw [if_pos ⟨R, hRQ, hB⟩, if_pos ⟨insert j R, Finset.insert_subset_insert j hRQ, hB⟩]
      · rw [if_neg h2t, if_neg]; rintro ⟨R, hR, rfl⟩
        by_cases hjR : j ∈ R
        · exact h2t ⟨R.erase j, fun x hx => (Finset.mem_insert.mp (hR (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1, by rw [Finset.insert_erase hjR]⟩
        · exact h1 ⟨R, fun x hx => (Finset.mem_insert.mp (hR hx)).resolve_left (fun h => hjR (h ▸ hx)), rfl⟩

/-- Exact coefficient of `gExp (massOn V)` on `siteVars V` is `1`. -/
lemma berezinOn_gExp_massOn (V : Finset (Site4D L)) :
    berezinOn V (gExp (massOn (Nf := Nf) (N := N) V)) = 1 := by
  rw [berezinOn_supportedOn (supportedOn_gExp (supportedOn_massOn V)), gExp_massOn_eq_prod,
    siteVars, prod_oneAddPairE_apply, if_pos ⟨_, Finset.Subset.rfl, rfl⟩, one_smul]

/-- Exact single-site mass-term contraction:
`berezinOn {v} (gExp (massAt v) * (qBar v f₁ α₁ c₁ * qPsi v f₂ α₂ c₂)) = δ_{(f₁,α₁,c₁),(f₂,α₂,c₂)} • 1`. -/
lemma berezinOn_massAt_qBar_qPsi (v : Site4D L) (f₁ f₂ : Fin Nf) (α₁ α₂ : Fin 4) (c₁ c₂ : Fin N) :
    berezinOn {v} (gExp (massAt (Nf := Nf) (N := N) v) * (qBar v f₁ α₁ c₁ * qPsi v f₂ α₂ c₂)) =
      (if f₁ = f₂ ∧ α₁ = α₂ ∧ c₁ = c₂ then (1 : ℂ) else 0) • 1 := by
  let i₁ := qcdEquiv L Nf N (v, f₁, α₁, c₁); let i₂ := qcdEquiv L Nf N (v, f₂, α₂, c₂)
  have hi₁ : i₁ ∈ sitePairSet (Nf := Nf) (N := N) {v} := by simp [i₁, sitePairSet]
  have hbar1 : (⟨(psiBarIdx i₁).1 / 2, by omega⟩ : Fin (nQ L Nf N)) = i₁ := Fin.ext (by simp [psiBarIdx])
  have hpsi1 : (⟨(psiIdx i₁).1 / 2, by omega⟩ : Fin (nQ L Nf N)) = i₁ := Fin.ext (by simp [psiIdx]; omega)
  let restE : EvenGrassmann (2 * nQ L Nf N) := ∏ i ∈ (sitePairSet (Nf := Nf) (N := N) {v}).erase i₁, oneAddPairE i
  have hm_prod : gExp (massAt (Nf := Nf) (N := N) v) = (1 + psiBar i₁ * psi i₁) * restE.1 := by
    have h := gExp_massOn_eq_prod (Nf := Nf) (N := N) {v}
    simp only [massOn, Finset.sum_singleton] at h
    rw [h, ← Finset.mul_prod_erase _ _ hi₁]; rfl
  have hrest_supp : ∀ S, restE.1 S ≠ 0 → S ⊆ pairVars ((sitePairSet (Nf := Nf) (N := N) {v}).erase i₁) := fun S hS => by
    rw [prod_oneAddPairE_apply] at hS
    split_ifs at hS with hR
    · rcases hR with ⟨R, hRQ, rfl⟩; exact Finset.biUnion_subset_biUnion_of_subset_left _ hRQ
    · exact absurd rfl hS
  by_cases heq : f₁ = f₂ ∧ α₁ = α₂ ∧ c₁ = c₂
  · rcases heq with ⟨rfl, rfl, rfl⟩; rw [if_pos ⟨rfl, rfl, rfl⟩]
    have hkill : (1 + psiBar i₁ * psi i₁) * (psiBar i₁ * psi i₁) = psiBar i₁ * psi i₁ := by
      rw [add_mul, one_mul, psiBar_mul_psi_sq_zero', add_zero]
    change berezinOn {v} (gExp (massAt v) * (psiBar i₁ * psi i₁)) = _
    rw [hm_prod, mul_assoc, restE.2.mul_comm, ← mul_assoc, hkill]
    have h1eq : berezinOn {v} ((1 + psiBar i₁ * psi i₁) * restE.1) = 1 := by
      rw [← hm_prod]; simpa [massOn] using berezinOn_gExp_massOn (Nf := Nf) (N := N) {v}
    have h0eq : berezinOn {v} restE.1 = 0 := by
      rw [berezinOn_supportedOn (fun S hS => (hrest_supp S hS).trans (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)))]
      have h0 : restE.1 (siteVars {v}) = 0 := by
        by_contra hne
        have hin := hrest_supp _ hne (mem_pairVars_iff.mpr (by rw [hbar1]; exact hi₁) : psiBarIdx i₁ ∈ siteVars {v})
        have := mem_pairVars_iff.mp hin; rw [hbar1] at this; exact (Finset.mem_erase.mp this).1 rfl
      rw [h0, zero_smul]
    rw [one_add_mul, berezinOn_add, h0eq, zero_add] at h1eq; rw [h1eq, one_smul]
  · rw [if_neg heq, zero_smul]
    have hne : i₁ ≠ i₂ := fun h => heq (by simpa using (qcdEquiv L Nf N).injective h)
    rw [berezinOn_supportedOn (supportedOn_mul (supportedOn_gExp (by simpa [massOn] using supportedOn_massOn (Nf := Nf) (N := N) {v}))
      (supportedOn_mul (supportedOn_qBar (Finset.mem_singleton_self v) f₁ α₁ c₁)
        (supportedOn_qPsi (Finset.mem_singleton_self v) f₂ α₂ c₂)))]
    have h0 : (gExp (massAt (Nf := Nf) (N := N) v) * (psiBar i₁ * psi i₂)) (siteVars (Nf := Nf) (N := N) {v}) = 0 := by
      have hkill : (1 + psiBar i₁ * psi i₁) * (psiBar i₁ * psi i₂) = psiBar i₁ * psi i₂ := by
        rw [add_mul, one_mul, mul_assoc, ← mul_assoc (psi i₁),
          show psi i₁ * psiBar i₁ = -(psiBar i₁ * psi i₁) from by rw [psi, psiBar, gen_mul_comm],
          neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, psiBar_mul_self, zero_mul, zero_mul, neg_zero, add_zero]
      rw [hm_prod, mul_assoc, restE.2.mul_comm, ← mul_assoc, hkill, mul_apply]
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hnot : psiIdx i₁ ∈ S
      · have hzero : (psiBar i₁ * psi i₂) S = 0 := by
          have hne_idx : psiBarIdx i₁ ≠ psiIdx i₂ := fun h => by
            have := congrArg Fin.val h; simp [psiBarIdx, psiIdx] at this; omega
          by_contra h1
          have hSe : S = {psiBarIdx i₁, psiIdx i₂} := by
            rcases lt_or_gt_of_ne hne_idx with hlt | hgt
            · rw [psiBar, psi, gen_mul_gen_of_lt' hlt, monomial_apply] at h1; split_ifs at h1 with he; exact he; exact absurd rfl h1
            · rw [psiBar, psi, gen_mul_comm, Grassmann.neg_apply, gen_mul_gen_of_lt' hgt, monomial_apply] at h1
              split_ifs at h1 with he; (rw [Finset.pair_comm]; exact he); simp at h1
          rw [hSe, Finset.mem_insert, Finset.mem_singleton] at hnot
          rcases hnot with h1' | h2'
          · have := congrArg Fin.val h1'; simp [psiBarIdx, psiIdx] at this
          · exact hne (Fin.ext (by have := congrArg Fin.val h2'; simp [psiIdx] at this; omega))
        rw [hzero, mul_zero, zero_mul]
      · have hzero : restE.1 (siteVars (Nf := Nf) (N := N) {v} \ S) = 0 := by
          by_contra h1
          have hin := hrest_supp _ h1 (Finset.mem_sdiff.mpr ⟨mem_pairVars_iff.mpr (by rw [hpsi1]; exact hi₁), hnot⟩)
          have h2 := mem_pairVars_iff.mp hin; rw [hpsi1] at h2; exact (Finset.mem_erase.mp h2).1 rfl
        rw [hzero, mul_zero]
    change (gExp (massAt (Nf := Nf) (N := N) v) * (psiBar i₁ * psi i₂)) (siteVars (Nf := Nf) (N := N) {v}) • 1 = 0
    rw [h0, zero_smul]

end PartialBerezin

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
