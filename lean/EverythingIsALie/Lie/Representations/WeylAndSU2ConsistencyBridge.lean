/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Gauge.StandardModel.ClassicalBoundedEnumerator
import EverythingIsALie.CompactLie.General.GroupCharacters
import EverythingIsALie.Spacetime.Wigner.Representations

/-!
# Consistency Bridges for `SU(2)` Spin Representations and Weyl Dimension Evaluators

Unifies the two `SU(2)` spin-`j` representation constructions and all four Weyl dimension
evaluators in the library:
1. **Explicit `SU(2)` Representation Equivalence:** Group isomorphism
   `compactSU2EquivSU2 : CompactSU 2 ≃* Spacetime.Wigner.SU2` and linear equivalence
   `su2SpinRepEquiv n : SpinRep n ≃ₗ[ℂ] SU2SpinSpace n` mapping the standard basis to
   `su2SpinBasis n` and intertwining `su2SpinRep n` with `su2SpinGroupRep n` on all of `SU(2)`,
   transferring full group characters, the Weyl character formula, and Weyl-measure orthogonality.
2. **Unified Four-Way Weyl Dimension Bridge:** Connects `WeylDimension.weylDim`,
   `WeylDimension.weylDimFromPosRoots`, `HighestWeightAnomaly.suWeylDim`, and
   `ClassicalBoundedEnumerator.corootWeylDim` via a general coroot-to-Euclidean bridge, an all-rank
   `SU(N)` (`A_r`) three-way equality, all-rank `B_r, C_r, D_r` and exceptional
   `G₂, F₄, E₆, E₇, E₈` equalities, and concrete instantiations across every simple type.
-/

namespace EverythingIsALie.Lie.WeylAndSU2ConsistencyBridge
open EverythingIsALie.CompactLie
open EverythingIsALie.Spacetime.Wigner

open scoped Matrix BigOperators
open EverythingIsALie.Spacetime EverythingIsALie.Lie
open EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.HighestWeightAnomaly
open EverythingIsALie.Gauge.CertifiedReductive EverythingIsALie.Gauge.BoundedWeightEnumerator
open EverythingIsALie.Gauge.ClassicalBoundedEnumerator

/-! ### 1. Explicit `SU(2)` Representation Equivalence (`su2SpinRep` ↔ `su2SpinGroupRep`) -/
section SU2Equiv

/-- Group isomorphism between `CompactSU 2` and `Spacetime.Wigner.SU2`. -/
def compactSU2EquivSU2 : CompactSU 2 ≃* Spacetime.Wigner.SU2 where
  toFun U := ⟨⟨U.1, U.2.2⟩, by change U.1 * U.1ᴴ = 1; simpa [Matrix.star_eq_conjTranspose] using U.2.1.2⟩
  invFun A := ⟨A.1.1, ⟨Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose]; exact A.2), A.1.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)

lemma compactSU2EquivSU2_val (U : CompactSU 2) : (compactSU2EquivSU2 U).1.1 = U.1 := rfl
lemma compactSU2EquivSU2_negOne : compactSU2EquivSU2 CompactLie.su2NegOne = Spacetime.Wigner.su2NegOne := Subtype.ext (Subtype.ext rfl)
/-- Explicit `ℂ`-linear equivalence `SpinRep n ≃ₗ[ℂ] SU2SpinSpace n` built from `su2SpinBasis n`. -/
noncomputable def su2SpinRepEquiv (n : ℕ) : SpinRep n ≃ₗ[ℂ] SU2SpinSpace n := (su2SpinBasis n).equivFun.symm
/-- `su2SpinRepEquiv n` sends the standard basis vector `e_k` to `su2SpinBasis n k`. -/
theorem su2SpinRepEquiv_single (n : ℕ) (k : Fin (n + 1)) : su2SpinRepEquiv n (Pi.single k 1) = su2SpinBasis n k := by
  simp [su2SpinRepEquiv, Module.Basis.equivFun_symm_apply]
private lemma su2SpinBasis_val_eq (n : ℕ) (k : Fin (n + 1)) : (su2SpinBasis n k).1 = MvPolynomial.X 0 ^ (n - k.1) * MvPolynomial.X 1 ^ k.1 := by
  simp only [su2SpinBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (∑ j : Fin (n + 1), (Pi.single (M := fun _ => ℂ) k (1 : ℂ) j) • MvPolynomial.monomial (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1) (1 : ℂ)) = _
  rw [Finset.sum_eq_single k (fun _ _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same, one_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
/-- The underlying polynomial of `su2SpinRepEquiv n c` is `spinPoly n c`. -/
theorem su2SpinRepEquiv_val (n : ℕ) (c : SpinRep n) : (su2SpinRepEquiv n c).1 = spinPoly n c := by
  simp only [su2SpinRepEquiv, Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, su2SpinBasis_val_eq, MvPolynomial.smul_eq_C_mul, spinPoly, mul_assoc]
/-- `su2SpinRepEquiv n` intertwines the full `SU(2)` group actions of `su2SpinRep n` and `su2SpinGroupRep n`. -/
theorem su2SpinRep_intertwines_su2SpinGroupRep (n : ℕ) (U : CompactSU 2) (v : SpinRep n) :
    su2SpinRepEquiv n (su2SpinRep n (compactSU2EquivSU2 U) v) = su2SpinGroupRep n U (su2SpinRepEquiv n v) := by
  apply Subtype.ext
  have hL : (su2SpinRepEquiv n (su2SpinRep n (compactSU2EquivSU2 U) v)).1 = MvPolynomial.aeval ![MvPolynomial.C (U.1 0 0) * MvPolynomial.X 0 + MvPolynomial.C (U.1 1 0) * MvPolynomial.X 1, MvPolynomial.C (U.1 0 1) * MvPolynomial.X 0 + MvPolynomial.C (U.1 1 1) * MvPolynomial.X 1] (spinPoly n v) := by rw [su2SpinRepEquiv_val]; exact spinPoly_spinAction n U.1 v
  have hR : (su2SpinGroupRep n U (su2SpinRepEquiv n v)).1 = MvPolynomial.aeval (fun i : Fin 2 => ∑ j : Fin 2, MvPolynomial.C (U.1 j i) * MvPolynomial.X j) (spinPoly n v) := by rw [← su2SpinRepEquiv_val]; rfl
  rw [hL, hR]; congr 2; funext i; fin_cases i <;> simp [Fin.sum_univ_two]
/-- Endomorphism-conjugation form of the `SU(2)` equivalence. -/
theorem su2SpinGroupRep_eq_conj_su2SpinRep (n : ℕ) (U : CompactSU 2) :
    su2SpinGroupRep n U = (su2SpinRepEquiv n).conj (su2SpinRep n (compactSU2EquivSU2 U)) :=
  LinearMap.ext fun _ => by simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]; rw [su2SpinRep_intertwines_su2SpinGroupRep, LinearEquiv.apply_symm_apply]
/-- Existential summary of the `SU(2)` matrix-vs-polynomial representation equivalence. -/
theorem su2SpinRep_equiv_su2SpinGroupRep (n : ℕ) :
    ∃ e : SpinRep n ≃ₗ[ℂ] SU2SpinSpace n, (∀ k : Fin (n + 1), e (Pi.single k 1) = su2SpinBasis n k) ∧
      (∀ (U : CompactSU 2) (v : SpinRep n), e (su2SpinRep n (compactSU2EquivSU2 U) v) = su2SpinGroupRep n U (e v)) :=
  ⟨su2SpinRepEquiv n, su2SpinRepEquiv_single n, su2SpinRep_intertwines_su2SpinGroupRep n⟩
/-- Full group-character equality between `su2SpinRep n` and `su2SpinGroupRep n` on all of `SU(2)`. -/
theorem char_su2SpinRep_eq_su2SpinGroupRep (n : ℕ) (U : CompactSU 2) :
    LinearMap.trace ℂ (SpinRep n) (su2SpinRep n (compactSU2EquivSU2 U)) = groupChar (su2SpinGroupRep n) U := by
  rw [groupChar, su2SpinGroupRep_eq_conj_su2SpinRep, LinearMap.trace_conj']
/-- Diagonal action of `su2Torus θ` on the standard basis of `SpinRep n`. -/
theorem su2SpinRep_torus_diag (n : ℕ) (θ : ℝ) (k : Fin (n + 1)) :
    su2SpinRep n (compactSU2EquivSU2 (su2Torus θ)) (Pi.single k 1) = Complex.exp (((n : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) • Pi.single k 1 :=
  (su2SpinRepEquiv n).injective <| by rw [su2SpinRep_intertwines_su2SpinGroupRep, map_smul, su2SpinRepEquiv_single, su2SpinGroupRep_torus_diag]
/-- Exact Weyl character formula for `su2SpinRep n` on the maximal torus. -/
theorem su2SpinRep_weyl_character_formula (n : ℕ) (θ : ℝ) :
    (Real.sin θ : ℂ) * LinearMap.trace ℂ (SpinRep n) (su2SpinRep n (compactSU2EquivSU2 (su2Torus θ))) = (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℂ) := by
  rw [char_su2SpinRep_eq_su2SpinGroupRep]; exact su2_compact_weyl_character_formula n θ
/-- Exact Weyl-measure character orthogonality for `su2SpinRep` on `[0, π]`. -/
theorem su2SpinRep_weyl_character_orthogonality (m n : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (LinearMap.trace ℂ (SpinRep m) (su2SpinRep m (compactSU2EquivSU2 (su2Torus θ)))).re *
      (LinearMap.trace ℂ (SpinRep n) (su2SpinRep n (compactSU2EquivSU2 (su2Torus θ)))).re * (Real.sin θ) ^ 2 = if m = n then 1 else 0 := by
  simp_rw [char_su2SpinRep_eq_su2SpinGroupRep]; exact su2_weyl_character_orthogonality m n
end SU2Equiv

/-! ### 2. General `corootWeylDim` ↔ `weylDimFromPosRoots` ↔ `weylDim` Bridge -/
section GeneralBridge

private lemma list_prod_div_nat_loc {α : Type*} (f g : α → ℕ) :
    ∀ l : List α, (l.map fun x => (f x : ℚ) / (g x : ℚ)).prod = ((l.map f).prod : ℚ) / ((l.map g).prod : ℚ)
  | [] => by simp | _ :: t => by simp [list_prod_div_nat_loc f g t, div_mul_div_comm]
private lemma vecDot_vecAdd_loc {u v α : List ℚ} (huv : u.length = v.length) : vecDot (vecAdd u v) α = vecDot u α + vecDot v α := by
  induction u generalizing v α with
  | nil => cases v with | nil => simp [vecDot, vecAdd] | cons _ _ => simp at huv
  | cons _ us ih => cases v with | nil => simp at huv | cons _ vs => cases α with
    | nil => simp [vecDot, vecAdd]
    | cons _ cs => have h := ih (v := vs) (α := cs) (by simpa using huv); simp only [vecAdd, List.zipWith_cons_cons, vecDot, List.sum_cons] at h ⊢; linarith
private lemma vecDot_vecScale_loc (c : ℚ) : ∀ u α : List ℚ, vecDot (vecScale c u) α = c * vecDot u α
  | [], _ => by simp [vecDot, vecScale] | _ :: _, [] => by simp [vecDot, vecScale]
  | _ :: u, _ :: α => by have ih := vecDot_vecScale_loc c u α; simp only [vecScale, List.map_cons, vecDot, List.zipWith_cons_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
private lemma vecDot_rep0_loc (d : ℕ) : ∀ α : List ℚ, vecDot (List.replicate d (0 : ℚ)) α = 0 := by
  induction d with | zero => intro _; simp [vecDot] | succ _ ih => intro α; cases α with
    | nil => simp [vecDot] | cons _ t => have h := ih t; simp only [vecDot, List.replicate_succ, List.zipWith_cons_cons, List.sum_cons] at h ⊢; linarith
private lemma foldl_vecAdd_len_loc (d : ℕ) : ∀ (xs : List (List ℚ)) (acc : List ℚ), acc.length = d → (∀ v ∈ xs, v.length = d) → (xs.foldl vecAdd acc).length = d
  | [], _, h, _ => h | v :: vs, acc, ha, hxs => foldl_vecAdd_len_loc d vs (vecAdd acc v) (by simp [vecAdd, ha, hxs v (by simp)]) (fun w hw => hxs w (by simp [hw]))
private lemma corootPair_foldl_loc (d : ℕ) (α : List ℚ) : ∀ (xs : List (List ℚ)) (acc : List ℚ), acc.length = d → (∀ v ∈ xs, v.length = d) →
    corootPair (xs.foldl vecAdd acc) α = corootPair acc α + (xs.map fun v => corootPair v α).sum
  | [], _, _, _ => by simp
  | v :: vs, acc, ha, hxs => by
    have hv := hxs v (by simp)
    rw [List.foldl_cons, corootPair_foldl_loc d α vs (vecAdd acc v) (by simp [vecAdd, ha, hv]) (fun w hw => hxs w (by simp [hw])),
      show corootPair (vecAdd acc v) α = corootPair acc α + corootPair v α by simp only [corootPair, vecDot_vecAdd_loc (ha.trans hv.symm)]; ring,
      List.map_cons, List.sum_cons]; ring
private lemma zipWith_sum_eq_natDot_general (α : List ℚ) : ∀ {fund : List (List ℚ)} {c : List ℕ} (ds : List ℕ),
    List.Forall₂ (fun (ω : List ℚ) (m : ℕ) => corootPair ω α = (m : ℚ)) fund c →
    ((ds.zipWith (fun (n : ℕ) (ω : List ℚ) => vecScale (n : ℚ) ω) fund).map fun v => corootPair v α).sum = (natDot c ds : ℚ)
  | [], [], _, .nil => by simp [natDot] | _ :: _, _ :: _, [], .cons _ _ => by simp [natDot]
  | ω :: fund, m :: c, n :: ds, .cons hω hrest => by
    have ih := zipWith_sum_eq_natDot_general α ds hrest
    simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, natDot, Nat.cast_add, Nat.cast_mul, corootPair, vecDot_vecScale_loc] at ih ⊢
    rw [show 2 * ((n : ℚ) * vecDot ω α) / vecDot α α = (n : ℚ) * corootPair ω α by simp [corootPair]; ring, hω, ih]; ring

/-- General bridge equating `corootWeylDim` and `weylDimFromPosRoots` whenever a positive-root list
`pos`, fundamental-weight list `fund`, and coroot matrix `C` match entrywise: `⟨ρ, α^∨⟩ = c.sum`
and `⟨ω_k, α^∨⟩ = c_k`. -/
theorem corootWeylDim_eq_weylDimFromPosRoots {d : ℕ} {pos fund : List (List ℚ)} {C : List (List ℕ)}
    (hrho : (rhoFromPos pos).length = d) (hfund : ∀ ω ∈ fund, ω.length = d)
    (hmatch : List.Forall₂ (fun (α : List ℚ) (c : List ℕ) => corootPair (rhoFromPos pos) α = (c.sum : ℚ) ∧
      List.Forall₂ (fun (ω : List ℚ) (m : ℕ) => corootPair ω α = (m : ℚ)) fund c) pos C) (ds : List ℕ) :
    corootWeylDim C ds = weylDimFromPosRoots pos (weightFromFund d fund ds) := by
  have hmem_len : ∀ v ∈ ds.zipWith (fun (n : ℕ) (ω : List ℚ) => vecScale (n : ℚ) ω) fund, v.length = d := fun v hv => by
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩; have hi2 : i < fund.length := by simp at hi; omega
    simp only [List.getElem_zipWith, vecScale, List.length_map]; exact hfund _ (List.getElem_mem hi2)
  have hw_len : (weightFromFund d fund ds).length = d := foldl_vecAdd_len_loc d _ _ (by simp) hmem_len
  rw [corootWeylDim, corootDimNum, corootDimDen, ← list_prod_div_nat_loc, weylDimFromPosRoots]
  set rho := rhoFromPos pos; set w := weightFromFund d fund ds
  have hterm : ∀ {α : List ℚ} {c : List ℕ}, corootPair rho α = (c.sum : ℚ) →
      List.Forall₂ (fun (ω : List ℚ) (m : ℕ) => corootPair ω α = (m : ℚ)) fund c →
      ((natDot c ds + c.sum : ℕ) : ℚ) / (c.sum : ℚ) = corootPair (vecAdd w rho) α / corootPair rho α := by
    intro α c hρ hfc
    have hwα : corootPair w α = (natDot c ds : ℚ) := by
      rw [show w = (ds.zipWith (fun (n : ℕ) (ω : List ℚ) => vecScale (n : ℚ) ω) fund).foldl vecAdd (List.replicate d 0) from rfl,
        corootPair_foldl_loc d α _ _ (by simp) hmem_len, show corootPair (List.replicate d 0) α = 0 by simp [corootPair, vecDot_rep0_loc], zero_add]
      exact zipWith_sum_eq_natDot_general α ds hfc
    rw [show corootPair (vecAdd w rho) α = corootPair w α + corootPair rho α by simp only [corootPair, vecDot_vecAdd_loc (hw_len.trans hrho.symm)]; ring, hwα, hρ]; push_cast; rfl
  have hprod : ∀ {p : List (List ℚ)} {M : List (List ℕ)},
      List.Forall₂ (fun (α : List ℚ) (c : List ℕ) => corootPair rho α = (c.sum : ℚ) ∧
        List.Forall₂ (fun (ω : List ℚ) (m : ℕ) => corootPair ω α = (m : ℚ)) fund c) p M →
      (M.map fun c => ((natDot c ds + c.sum : ℕ) : ℚ) / (c.sum : ℚ)).prod = (p.map fun α => corootPair (vecAdd w rho) α / corootPair rho α).prod := by
    intro p M h; induction h with | nil => simp | cons h1 _ ih => simp only [List.map_cons, List.prod_cons, ih, hterm h1.1 h1.2]
  exact hprod hmatch

/-- Direct bridge from `corootWeylDim` to the abstract `RootPairing` evaluator `weylDim`. -/
theorem corootWeylDim_eq_weylDim {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {P : RootPairing ι ℚ (Fin d → ℚ) (Fin d → ℚ)} [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (hpair : ∀ (x : Fin d → ℚ) (i : ι), P.toLinearMap x (P.coroot i) = 2 * dotProduct x (P.root i) / dotProduct (P.root i) (P.root i))
    (l : List ι) (hnodup : l.Nodup) (hmem : ∀ i, i ∈ l ↔ i ∈ posRoots b) {fund : List (List ℚ)} {C : List (List ℕ)}
    (hrho : (rhoFromPos (l.map fun i => List.ofFn (P.root i))).length = d) (hfund : ∀ ω ∈ fund, ω.length = d)
    (hmatch : List.Forall₂ (fun (α : List ℚ) (c : List ℕ) => corootPair (rhoFromPos (l.map fun i => List.ofFn (P.root i))) α = (c.sum : ℚ) ∧
      List.Forall₂ (fun (ω : List ℚ) (m : ℕ) => corootPair ω α = (m : ℚ)) fund c) (l.map fun i => List.ofFn (P.root i)) C)
    (ds : List ℕ) (lam : Fin d → ℚ) (hlam : List.ofFn lam = weightFromFund d fund ds) : corootWeylDim C ds = weylDim b lam := by
  rw [corootWeylDim_eq_weylDimFromPosRoots hrho hfund hmatch ds, ← hlam, weylDimFromPosRoots_eq_weylDim b hpair l hnodup hmem lam]
end GeneralBridge

/-! ### 3. All-Rank `SU(N)` (`A_r`) Three-Way Bridge (`suWeylDim` = `weylDimFromPosRoots` = `corootWeylDim`) -/
section TypeABridge

/-- Positive coroot matrix of `A_r` (`SU(r + 1)`) in the basis of simple coroots. -/
def corootsA (r : ℕ) : List (List ℕ) :=
  (List.range (r + 1)).flatMap fun i => ((List.range (r + 1)).filter (i < ·)).map fun j => diffCoroot r i j

private lemma fin_card_Ico (n a b : ℕ) (hb : b ≤ n) : (Finset.univ.filter fun k : Fin n => a ≤ k.1 ∧ k.1 < b).card = b - a := by
  rw [show (Finset.univ.filter fun k : Fin n => a ≤ k.1 ∧ k.1 < b).card = (Finset.Ico a b).card from
    Finset.card_bij (fun k _ => k.1) (fun k hk => Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h => Fin.ext h)
      (fun x hx => ⟨⟨x, by have := (Finset.mem_Ico.mp hx).2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩), Nat.card_Ico]
private lemma diffCoroot_sum (r i j : ℕ) (hj : j ≤ r) : (diffCoroot r i j).sum = j - i := by
  rw [diffCoroot, show ((List.range r).map fun k => if i ≤ k ∧ k < j then (1 : ℕ) else 0) =
    List.ofFn (fun k : Fin r => if i ≤ k.1 ∧ k.1 < j then (1 : ℕ) else 0) from List.ext_getElem (by simp) fun _ _ _ => by simp,
    List.sum_ofFn, Finset.sum_boole, Nat.cast_id, fin_card_Ico r i j hj]

/-- `corootsA r` is a valid rank-`r` coroot matrix for every `r : ℕ`. -/
theorem isValidCorootMatrix_A (r : ℕ) : IsValidCorootMatrix r (corootsA r) :=
  ⟨fun _ hc => by rcases List.mem_flatMap.mp hc with ⟨i, hi, h1⟩; rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
                  rw [List.mem_range] at hi; rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj; rw [diffCoroot_sum r i j (by omega)]; omega,
   fun k => List.mem_flatMap.mpr ⟨k.1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨k.1 + 1,
     List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp⟩, List.map_congr_left fun m _ => by by_cases h : m = k.1 <;> (simp [h]; try omega)⟩⟩⟩

@[to_additive] private lemma list_prod_flatMap_loc {α β : Type*} [CommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).prod = (l.map fun x => (f x).prod).prod := by induction l with | nil => simp | cons _ _ ih => simp [ih]
@[to_additive] private lemma prod_pairs_range_eq_suPosPairs {M : Type*} [CommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    (((List.range N).flatMap fun i => ((List.range N).filter (i < ·)).map fun j => f i j)).prod = ∏ p ∈ suPosPairs N, f p.1.1 p.2.1 := by
  rw [list_prod_flatMap_loc, show ∀ g : ℕ → M, ((List.range N).map g).prod = ∏ i : Fin N, g i.1 from fun g => by
    rw [show (List.range N).map g = List.ofFn (fun i : Fin N => g i.1) from List.ext_getElem (by simp) fun _ _ _ => by simp, List.prod_ofFn]]
  have hinner : ∀ i : Fin N, (((List.range N).filter (i.1 < ·)).map (f i.1)).prod = ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), f i.1 j.1 := fun i => by
    rw [← List.prod_toFinset _ (List.nodup_range.filter _)]
    refine Finset.prod_bij (fun j hj => ⟨j, by rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hj; exact hj.1⟩)
      (fun j hj => by rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hj.2⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j hj => ⟨j.1, by rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨j.isLt, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩) (fun _ _ => rfl)
  simp_rw [hinner]; unfold suPosPairs; rw [Finset.prod_filter, Fintype.prod_prod_type]; exact Finset.prod_congr rfl fun _ _ => Finset.prod_filter _ _

private lemma vecAdd_ofFn_loc {d : ℕ} (u v : Fin d → ℚ) : vecAdd (List.ofFn u) (List.ofFn v) = List.ofFn (u + v) := List.ext_getElem (by simp [vecAdd]) fun _ _ _ => by simp [vecAdd]
private lemma replicate_zero_ofFn_loc (d : ℕ) : List.replicate d (0 : ℚ) = List.ofFn (0 : Fin d → ℚ) := List.ext_getElem (by simp) fun _ _ _ => by simp
private lemma foldl_vecAdd_ofFn_loc {d : ℕ} : ∀ (l : List (Fin d → ℚ)) (acc : Fin d → ℚ), (l.map List.ofFn).foldl vecAdd (List.ofFn acc) = List.ofFn (acc + l.sum)
  | [], _ => by simp | v :: vs, acc => by rw [List.map_cons, List.foldl_cons, List.sum_cons, vecAdd_ofFn_loc, foldl_vecAdd_ofFn_loc vs, add_assoc]

private lemma natDot_diffCoroot_dynkin {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ} (hlam : Antitone lam) (i j : ℕ) (hij : i ≤ j) (hj : j < N) :
    natDot (diffCoroot (N - 1) i j) (List.ofFn (dynkinOfPartition N lam)) = lam ⟨i, by omega⟩ - lam ⟨j, hj⟩ := by
  have hdot : ∀ u v : Fin (N - 1) → ℕ, natDot (List.ofFn u) (List.ofFn v) = ∑ k : Fin (N - 1), u k * v k := fun u v => by
    unfold natDot; rw [show List.zipWith (· * ·) (List.ofFn u) (List.ofFn v) = List.ofFn (fun k => u k * v k) from List.ext_getElem (by simp) fun _ _ _ => by simp, List.sum_ofFn]
  rw [show diffCoroot (N - 1) i j = List.ofFn (fun k : Fin (N - 1) => if i ≤ k.1 ∧ k.1 < j then 1 else 0) from List.ext_getElem (by simp [diffCoroot]) fun _ _ _ => by simp [diffCoroot], hdot]
  simp_rw [show ∀ k : Fin (N - 1), (if i ≤ k.1 ∧ k.1 < j then 1 else 0) * dynkinOfPartition N lam k = if i ≤ k.1 ∧ k.1 < j then dynkinOfPartition N lam k else 0 from fun _ => by split_ifs <;> simp]
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            simp
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp only [Nat.sub_self]; exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> [omega; rfl]
    · have him : i ≤ m := by omega
      have hsplit : ∀ k : Fin (N - 1), (if i ≤ k.1 ∧ k.1 < m + 1 then dynkinOfPartition N lam k else 0) =
          (if i ≤ k.1 ∧ k.1 < m then dynkinOfPartition N lam k else 0) + (if k = ⟨m, by omega⟩ then dynkinOfPartition N lam k else 0) := fun k => by
        by_cases hkm : k.1 = m
        · rw [show k = ⟨m, by omega⟩ from Fin.ext hkm]; simp [him]
        · have hne : k ≠ ⟨m, by omega⟩ := fun h => hkm (congrArg Fin.val h); simp only [hne, ↓reduceIte, add_zero]; split_ifs <;> [rfl; omega; omega; rfl]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
      rw [ih him (by omega)]; dsimp only [dynkinOfPartition]
      have h1 : lam ⟨m, by omega⟩ ≤ lam ⟨i, by omega⟩ := hlam (Fin.mk_le_mk.mpr him)
      have h2 : lam ⟨m + 1, hj⟩ ≤ lam ⟨m, by omega⟩ := hlam (Fin.mk_le_mk.mpr (by omega)); omega

/-- Exact all-`N` bridge equating `suWeylDim` and `corootWeylDim (corootsA (N - 1))` for every
`N ≥ 2` and every dominant (antitone) `SU(N)` partition `lam`. -/
theorem suWeylDim_eq_corootWeylDim {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ} (hlam : Antitone lam) :
    suWeylDim N lam = corootWeylDim (corootsA (N - 1)) (List.ofFn (dynkinOfPartition N lam)) := by
  have hNm : N - 1 + 1 = N := by omega
  rw [corootWeylDim, corootDimNum, corootDimDen, ← list_prod_div_nat_loc, corootsA, hNm, List.map_flatMap,
    show ((List.range N).flatMap fun i => (((List.range N).filter (i < ·)).map fun j => diffCoroot (N - 1) i j).map fun c =>
        ((natDot c (List.ofFn (dynkinOfPartition N lam)) + c.sum : ℕ) : ℚ) / (c.sum : ℚ)) =
      (List.range N).flatMap fun i => ((List.range N).filter (i < ·)).map fun j =>
        ((natDot (diffCoroot (N - 1) i j) (List.ofFn (dynkinOfPartition N lam)) + (diffCoroot (N - 1) i j).sum : ℕ) : ℚ) /
          ((diffCoroot (N - 1) i j).sum : ℚ) from List.flatMap_congr fun _ _ => List.map_map,
    prod_pairs_range_eq_suPosPairs, suWeylDim, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2; have hle : lam p.2 ≤ lam p.1 := hlam (Fin.mk_le_mk.mpr hlt.le)
  rw [natDot_diffCoroot_dynkin hN hlam p.1.1 p.2.1 hlt.le p.2.isLt, diffCoroot_sum (N - 1) p.1.1 p.2.1 (by omega)]
  simp only [shiftedWeight, Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub hlt.le]; ring

/-- Dynkin-label form of the `A_r` bridge. -/
theorem suWeylDim_partitionOfDynkin_eq_corootWeylDim {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) :
    suWeylDim (r + 1) (partitionOfDynkin (r + 1) a) = corootWeylDim (corootsA r) (List.ofFn a) := by
  simpa [dynkinOfPartition_partitionOfDynkin] using suWeylDim_eq_corootWeylDim (N := r + 1) (by omega) (partitionOfDynkin_isDominant (r + 1) a).1

private def eDiffA (n i j : ℕ) : Fin n → ℚ := fun m => (if m.1 = i then (1 : ℚ) else 0) - (if m.1 = j then 1 else 0)
private lemma toRatVec_eDiffZ (n i j : ℕ) :
    toRatVec 2 (vecSub ((List.range n).map fun m => if m = i then (2 : ℤ) else 0) ((List.range n).map fun m => if m = j then (2 : ℤ) else 0)) = List.ofFn (eDiffA n i j) :=
  List.ext_getElem (by simp [toRatVec, vecSub]) fun _ _ _ => by simp [toRatVec, vecSub, eDiffA]; split_ifs <;> norm_num
private lemma posRootsA_eq_ofFn (r : ℕ) : posRootsA r = ((List.range (r + 1)).flatMap fun i => ((List.range (r + 1)).filter (i < ·)).map fun j => eDiffA (r + 1) i j).map List.ofFn := by
  have hAZ : posRootsAZ r = (List.range (r + 1)).flatMap fun i => ((List.range (r + 1)).filter (i < ·)).map fun j =>
    vecSub ((List.range (r + 1)).map fun m => if m = i then (2 : ℤ) else 0) ((List.range (r + 1)).map fun m => if m = j then (2 : ℤ) else 0) := rfl
  simp only [posRootsA, hAZ, List.map_flatMap, List.map_map]; exact List.flatMap_congr fun i _ => List.map_congr_left fun j _ => toRatVec_eDiffZ (r + 1) i j
private lemma vecDot_ofFn_rat_loc {d : ℕ} (u v : Fin d → ℚ) : vecDot (List.ofFn u) (List.ofFn v) = ∑ m : Fin d, u m * v m := by
  unfold vecDot; rw [show List.zipWith (· * ·) (List.ofFn u) (List.ofFn v) = List.ofFn (fun i => u i * v i) from List.ext_getElem (by simp) fun _ _ _ => by simp, List.sum_ofFn]
private lemma corootPair_eDiffA {n i j : ℕ} (hij : i < j) (hj : j < n) (v : Fin n → ℚ) : corootPair (List.ofFn v) (List.ofFn (eDiffA n i j)) = v ⟨i, by omega⟩ - v ⟨j, hj⟩ := by
  rw [corootPair, vecDot_ofFn_rat_loc, vecDot_ofFn_rat_loc]
  have h1 : ∑ m : Fin n, v m * eDiffA n i j m = v ⟨i, by omega⟩ - v ⟨j, hj⟩ := by
    simp_rw [eDiffA, mul_sub, Finset.sum_sub_distrib,
      show ∀ m : Fin n, v m * (if m.1 = i then (1 : ℚ) else 0) = if m = ⟨i, by omega⟩ then v m else 0 from fun _ => by simp only [Fin.ext_iff]; split_ifs <;> ring,
      show ∀ m : Fin n, v m * (if m.1 = j then (1 : ℚ) else 0) = if m = ⟨j, hj⟩ then v m else 0 from fun _ => by simp only [Fin.ext_iff]; split_ifs <;> ring, Finset.sum_ite_eq']; simp
  have h2 : ∑ m : Fin n, eDiffA n i j m * eDiffA n i j m = 2 := by
    simp_rw [show ∀ m : Fin n, eDiffA n i j m * eDiffA n i j m = (if m = ⟨i, by omega⟩ then (1 : ℚ) else 0) + (if m = ⟨j, hj⟩ then 1 else 0) from fun m => by
      simp only [eDiffA, Fin.ext_iff]; by_cases h1 : m.1 = i <;> by_cases h2 : m.1 = j
      · omega
      · simp [h1, show i ≠ j by omega]
      · simp [h2, show j ≠ i by omega]
      · simp [h1, h2], Finset.sum_add_distrib, Finset.sum_ite_eq']; simp; norm_num
  rw [h1, h2]; ring

private lemma rhoFromPos_A {r : ℕ} (hr : 1 ≤ r) : rhoFromPos (posRootsA r) = List.ofFn (rhoWeight (r + 1)) := by
  have hne : posRootsA r ≠ [] := fun h => by
    have hmem : List.ofFn (eDiffA (r + 1) 0 1) ∈ posRootsA r := by
      rw [posRootsA_eq_ofFn]; exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by decide⟩, rfl⟩⟩, rfl⟩
    simp [h] at hmem
  cases hp : posRootsA r with
  | nil => exact absurd hp hne
  | cons v t =>
    have hvlen : v.length = r + 1 := by have hv : v ∈ posRootsA r := by rw [hp]; simp
                                        rw [posRootsA_eq_ofFn] at hv; rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; simp
    rw [rhoFromPos, hvlen, ← hp, vecSum, posRootsA_eq_ofFn, replicate_zero_ofFn_loc, foldl_vecAdd_ofFn_loc, zero_add, vecScale, List.map_ofFn]
    congr 1; ext m
    have happly : ∀ l : List (Fin (r + 1) → ℚ), l.sum m = (l.map (· m)).sum := fun l => by induction l with | nil => simp | cons _ _ ih => simp [ih]
    have hval : ((List.range (r + 1)).flatMap fun i => ((List.range (r + 1)).filter (i < ·)).map fun j => eDiffA (r + 1) i j).sum m = (r : ℚ) - 2 * (m.1 : ℚ) := by
      rw [happly, List.map_flatMap,
        show ((List.range (r + 1)).flatMap fun i => (((List.range (r + 1)).filter (i < ·)).map fun j => eDiffA (r + 1) i j).map (· m)) =
          (List.range (r + 1)).flatMap fun i => ((List.range (r + 1)).filter (i < ·)).map fun j => eDiffA (r + 1) i j m from List.flatMap_congr fun _ _ => List.map_map,
        sum_pairs_range_eq_suPosPairs]
      simp_rw [eDiffA, Finset.sum_sub_distrib, suPosPairs, Finset.sum_filter, Fintype.sum_prod_type]
      have hgt : (∑ i : Fin (r + 1), ∑ j : Fin (r + 1), if i < j then (if m.1 = i.1 then (1 : ℚ) else 0) else 0) = ((r - m.1 : ℕ) : ℚ) := by
        simp_rw [show ∀ i j : Fin (r + 1), (if i < j then (if m.1 = i.1 then (1 : ℚ) else 0) else 0) =
          if i = m then (if m.1 + 1 ≤ j.1 ∧ j.1 < r + 1 then (1 : ℚ) else 0) else 0 from fun i j => by
            have := j.isLt; by_cases h : i = m
            · subst h; simp only [↓reduceIte, Fin.lt_def]; split_ifs <;> first | rfl | omega
            · simp only [h, ↓reduceIte]; split_ifs <;> first | rfl | exact absurd (Fin.ext (by omega)) h]
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_boole]
        rw [fin_card_Ico (r + 1) (m.1 + 1) (r + 1) le_rfl]; congr 1; omega
      have hlt : (∑ i : Fin (r + 1), ∑ j : Fin (r + 1), if i < j then (if m.1 = j.1 then (1 : ℚ) else 0) else 0) = (m.1 : ℚ) := by
        rw [Finset.sum_comm]
        simp_rw [show ∀ j i : Fin (r + 1), (if i < j then (if m.1 = j.1 then (1 : ℚ) else 0) else 0) =
          if j = m then (if 0 ≤ i.1 ∧ i.1 < m.1 then (1 : ℚ) else 0) else 0 from fun j i => by
            by_cases h : j = m
            · subst h; simp only [↓reduceIte, Fin.lt_def]; split_ifs <;> first | rfl | omega
            · simp only [h, ↓reduceIte]; split_ifs <;> first | rfl | exact absurd (Fin.ext (by omega)) h]
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_boole]
        rw [fin_card_Ico (r + 1) 0 m.1 m.isLt.le, Nat.sub_zero]
      rw [hgt, hlt, Nat.cast_sub (Nat.lt_succ_iff.mp m.isLt)]; ring
    simp only [Function.comp_apply, hval, rhoWeight, Nat.cast_add, Nat.cast_one]; ring

/-- Shift invariance of `weylDimFromPosRoots (posRootsA r)` under adding `c · (1, ..., 1)`. -/
theorem weylDimFromPosRoots_posRootsA_shift {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → ℚ) (c : ℚ) :
    weylDimFromPosRoots (posRootsA r) (List.ofFn (fun i => v i + c)) = weylDimFromPosRoots (posRootsA r) (List.ofFn v) := by
  simp only [weylDimFromPosRoots, rhoFromPos_A hr, vecAdd_ofFn_loc]; congr 1; refine List.map_congr_left fun α hα => ?_
  rw [posRootsA_eq_ofFn] at hα; rcases List.mem_map.mp hα with ⟨_, hmem, rfl⟩
  rcases List.mem_flatMap.mp hmem with ⟨i, hi, h1⟩; rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hi; rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  simp only [corootPair_eDiffA hj.2 hj.1, Pi.add_apply]; ring

/-- Exact all-`N` bridge equating `suWeylDim` and `weylDimFromPosRoots (posRootsA (N - 1))`. -/
theorem suWeylDim_eq_weylDimFromPosRoots {r : ℕ} (hr : 1 ≤ r) (lam : Fin (r + 1) → ℕ) :
    suWeylDim (r + 1) lam = weylDimFromPosRoots (posRootsA r) (List.ofFn (fun i => (lam i : ℚ))) := by
  simp only [weylDimFromPosRoots, rhoFromPos_A hr, vecAdd_ofFn_loc]
  rw [posRootsA_eq_ofFn, List.map_map, List.map_flatMap,
    show ((List.range (r + 1)).flatMap fun i => (((List.range (r + 1)).filter (i < ·)).map fun j => eDiffA (r + 1) i j).map
        ((fun α => corootPair (List.ofFn ((fun i => (lam i : ℚ)) + rhoWeight (r + 1))) α / corootPair (List.ofFn (rhoWeight (r + 1))) α) ∘ List.ofFn)) =
      (List.range (r + 1)).flatMap fun i => ((List.range (r + 1)).filter (i < ·)).map fun j =>
        corootPair (List.ofFn ((fun m => (lam m : ℚ)) + rhoWeight (r + 1))) (List.ofFn (eDiffA (r + 1) i j)) /
        corootPair (List.ofFn (rhoWeight (r + 1))) (List.ofFn (eDiffA (r + 1) i j)) from List.flatMap_congr fun _ _ => List.map_map,
    prod_pairs_range_eq_suPosPairs, suWeylDim, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
  simp only [corootPair_eDiffA hlt p.2.isLt, Pi.add_apply, shiftedWeight, rhoWeight]; ring

/-- All-rank `A_r` bridge between `weylDimFromPosRoots (posRootsA r)` and `corootWeylDim (corootsA r)`. -/
theorem weylDimFromPosRoots_A_eq_corootWeylDim {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) :
    weylDimFromPosRoots (posRootsA r) (List.ofFn (fun i => (partitionOfDynkin (r + 1) a i : ℚ))) = corootWeylDim (corootsA r) (List.ofFn a) := by
  rw [← suWeylDim_eq_weylDimFromPosRoots hr, suWeylDim_partitionOfDynkin_eq_corootWeylDim hr]
end TypeABridge

/-! ### 4. All Classical & Exceptional Families and Unified Four-Way Bridge -/
section UnifiedBridge

private lemma posRootsDZ_mem_len {r : ℕ} {z : List ℤ} (hz : z ∈ posRootsDZ r) : z.length = r := by
  have hDZ : posRootsDZ r = (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).flatMap fun j =>
    [vecSub ((List.range r).map fun m => if m = i then (2 : ℤ) else 0) ((List.range r).map fun m => if m = j then (2 : ℤ) else 0),
     vecAdd ((List.range r).map fun m => if m = i then (2 : ℤ) else 0) ((List.range r).map fun m => if m = j then (2 : ℤ) else 0)] := rfl
  rw [hDZ] at hz; rcases List.mem_flatMap.mp hz with ⟨_, _, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨_, _, h2⟩
  rcases List.mem_cons.mp h2 with rfl | h3; · simp [vecSub]
  · rcases List.mem_singleton.mp h3 with rfl; simp [vecAdd]
private lemma ambientDim_posRootsD_loc {r : ℕ} (hr : 2 ≤ r) : ambientDim (posRootsD r) = r := by
  have hDZ : posRootsDZ r = (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).flatMap fun j =>
    [vecSub ((List.range r).map fun m => if m = i then (2 : ℤ) else 0) ((List.range r).map fun m => if m = j then (2 : ℤ) else 0),
     vecAdd ((List.range r).map fun m => if m = i then (2 : ℤ) else 0) ((List.range r).map fun m => if m = j then (2 : ℤ) else 0)] := rfl
  have hne : posRootsDZ r ≠ [] := fun h => by
    have hmem : vecSub ((List.range r).map fun m => if m = 0 then (2 : ℤ) else 0) ((List.range r).map fun m => if m = 1 then (2 : ℤ) else 0) ∈ posRootsDZ r := by
      rw [hDZ]; exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by decide⟩, by simp⟩⟩
    simp [h] at hmem
  cases hp : posRootsDZ r with | nil => exact absurd hp hne | cons z _ => simp [posRootsD, hp, ambientDim, toRatVec, posRootsDZ_mem_len (by rw [hp]; simp : z ∈ posRootsDZ r)]
private lemma ambientDim_posRootsBC_loc {r : ℕ} (hr : 1 ≤ r) (c : ℚ) : ambientDim (posRootsD r ++ (List.range r).map fun i => basisVecQ r i c) = r := by
  cases hp : posRootsD r ++ (List.range r).map fun i => basisVecQ r i c with
  | nil => have := congrArg List.length hp; simp at this; omega
  | cons v _ => rcases List.mem_append.mp (by rw [hp]; simp : v ∈ _) with h1 | h2
                · rcases List.mem_map.mp h1 with ⟨z, hz, rfl⟩; simp [ambientDim, toRatVec, posRootsDZ_mem_len hz]
                · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; simp [ambientDim, basisVecQ]

/-- Exact all-rank `B_r`, `C_r`, `D_r` bridges between `corootWeylDim` and `weylDimFromPosRoots`. -/
theorem corootWeylDim_B_eq_weylDimFromPosRoots {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) :
    corootWeylDim (corootsB r) (List.ofFn a) = weylDimFromPosRoots (posRootsB r) (List.ofFn (weightB r hr a)) := by
  simpa [repDim, posRootsOf, show (2 * r + 1) / 2 = r by omega, posRootsB, normWeight, ambientDim_posRootsBC_loc hr 1] using (repDim_B_eq_corootWeylDim hr a).symm
theorem corootWeylDim_C_eq_weylDimFromPosRoots {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) :
    corootWeylDim (corootsC r) (List.ofFn a) = weylDimFromPosRoots (posRootsC r) (List.ofFn (weightC r a)) := by
  simpa [repDim, posRootsOf, posRootsC, normWeight, ambientDim_posRootsBC_loc hr 2] using (repDim_C_eq_corootWeylDim hr a).symm
theorem corootWeylDim_D_eq_weylDimFromPosRoots {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℕ) :
    corootWeylDim (corootsD r) (List.ofFn a) = weylDimFromPosRoots (posRootsD r) (List.ofFn (weightD r hr a)) := by
  simpa [repDim, posRootsOf, show (2 * r) / 2 = r by omega, normWeight, ambientDim_posRootsD_loc hr] using (repDim_D_eq_corootWeylDim hr a).symm

/-- Exact all-weight bridges between `corootWeylDim` and `weylDimFromPosRoots` for `G₂, F₄, E₆, E₇, E₈`. -/
theorem corootWeylDim_G2_eq_weylDimFromPosRoots (ds : List ℕ) : corootWeylDim corootsG2 ds = weylDimFromPosRoots posRootsG2 (weightG2 ds) :=
  ((bridge_of_checkRootSystemZ (posZ := posRootsG2Z) (s := 1) (fundZ := fundG2Z) (by decide)).2.2 ds).symm
theorem corootWeylDim_F4_eq_weylDimFromPosRoots (ds : List ℕ) : corootWeylDim corootsF4 ds = weylDimFromPosRoots posRootsF4 (weightF4 ds) :=
  ((bridge_of_checkRootSystemZ (posZ := posRootsF4Z) (s := 2) (fundZ := fundF4Z) (by decide)).2.2 ds).symm
theorem corootWeylDim_E6_eq_weylDimFromPosRoots (ds : List ℕ) : corootWeylDim corootsE6 ds = weylDimFromPosRoots posRootsE6 (weightE6 ds) :=
  ((bridge_of_checkRootSystemZ (posZ := posRootsE6Z) (s := 6) (fundZ := fundE6Z) (by decide +kernel)).2.2 ds).symm
theorem corootWeylDim_E7_eq_weylDimFromPosRoots (ds : List ℕ) : corootWeylDim corootsE7 ds = weylDimFromPosRoots posRootsE7 (weightE7 ds) :=
  ((bridge_of_checkRootSystemZ (posZ := posRootsE7Z) (s := 2) (fundZ := fundE7Z) (by decide +kernel)).2.2 ds).symm
theorem corootWeylDim_E8_eq_weylDimFromPosRoots (ds : List ℕ) : corootWeylDim corootsE8 ds = weylDimFromPosRoots posRootsE8 (weightE8 ds) :=
  ((bridge_of_checkRootSystemZ (posZ := posRootsE8Z) (s := 2) (fundZ := fundE8Z) (by decide +kernel)).2.2 ds).symm

/-- **Unified Four-Way Weyl Dimension Consistency Bridge:** equates `weylDim`, `weylDimFromPosRoots`,
`suWeylDim`, and `corootWeylDim` across abstract Euclidean root pairings, all ranks of
`A_r, B_r, C_r, D_r`, and all five exceptional root systems `G₂, F₄, E₆, E₇, E₈`. -/
theorem weylDim_four_way_bridge :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {P : RootPairing ι ℚ (Fin d → ℚ) (Fin d → ℚ)} [P.IsCrystallographic] [P.IsReduced] (b : P.Base),
      (∀ (x : Fin d → ℚ) (i : ι), P.toLinearMap x (P.coroot i) = 2 * dotProduct x (P.root i) / dotProduct (P.root i) (P.root i)) →
      ∀ (l : List ι), l.Nodup → (∀ i, i ∈ l ↔ i ∈ posRoots b) → ∀ (lam : Fin d → ℚ), weylDimFromPosRoots (l.map fun i => List.ofFn (P.root i)) (List.ofFn lam) = weylDim b lam) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ (a : Fin r → ℕ),
      suWeylDim (r + 1) (partitionOfDynkin (r + 1) a) = weylDimFromPosRoots (posRootsA r) (List.ofFn (fun i => (partitionOfDynkin (r + 1) a i : ℚ))) ∧
      weylDimFromPosRoots (posRootsA r) (List.ofFn (fun i => (partitionOfDynkin (r + 1) a i : ℚ))) = corootWeylDim (corootsA r) (List.ofFn a)) ∧
    (∀ {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ), corootWeylDim (corootsB r) (List.ofFn a) = weylDimFromPosRoots (posRootsB r) (List.ofFn (weightB r hr a))) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ (a : Fin r → ℕ), corootWeylDim (corootsC r) (List.ofFn a) = weylDimFromPosRoots (posRootsC r) (List.ofFn (weightC r a))) ∧
    (∀ {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℕ), corootWeylDim (corootsD r) (List.ofFn a) = weylDimFromPosRoots (posRootsD r) (List.ofFn (weightD r hr a))) ∧
    (∀ ds : List ℕ, corootWeylDim corootsG2 ds = weylDimFromPosRoots posRootsG2 (weightG2 ds) ∧
      corootWeylDim corootsF4 ds = weylDimFromPosRoots posRootsF4 (weightF4 ds) ∧ corootWeylDim corootsE6 ds = weylDimFromPosRoots posRootsE6 (weightE6 ds) ∧
      corootWeylDim corootsE7 ds = weylDimFromPosRoots posRootsE7 (weightE7 ds) ∧ corootWeylDim corootsE8 ds = weylDimFromPosRoots posRootsE8 (weightE8 ds)) :=
  ⟨fun b hpair l hnd hmem lam => weylDimFromPosRoots_eq_weylDim b hpair l hnd hmem lam,
   fun hr a => ⟨suWeylDim_eq_weylDimFromPosRoots hr _, weylDimFromPosRoots_A_eq_corootWeylDim hr a⟩,
   fun hr a => corootWeylDim_B_eq_weylDimFromPosRoots hr a, fun hr a => corootWeylDim_C_eq_weylDimFromPosRoots hr a,
   fun hr a => corootWeylDim_D_eq_weylDimFromPosRoots hr a,
   fun ds => ⟨corootWeylDim_G2_eq_weylDimFromPosRoots ds, corootWeylDim_F4_eq_weylDimFromPosRoots ds,
     corootWeylDim_E6_eq_weylDimFromPosRoots ds, corootWeylDim_E7_eq_weylDimFromPosRoots ds, corootWeylDim_E8_eq_weylDimFromPosRoots ds⟩⟩
end UnifiedBridge

/-! ### 5. Concrete Instantiations Across Every Simple Type -/
section ConcreteChecks

private lemma corootWeylDim_eq_of_check {C : List (List ℕ)} {ds : List ℕ} {D : ℕ}
    (h : (decide (0 < corootDimDen C) && decide (corootDimNum C ds = D * corootDimDen C)) = true) : corootWeylDim C ds = (D : ℚ) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rw [corootWeylDim, h.2, Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr h.1.ne')]

/-- `A₁` (`SU(2)`): all Weyl dimension evaluators and both representation dimensions agree on `n + 1`. -/
theorem weylDim_A1_all_agree (n : ℕ) :
    suWeylDim 2 (su2Weight n) = (n : ℚ) + 1 ∧ weylDimFromPosRoots (posRootsA 1) [(n : ℚ), 0] = (n : ℚ) + 1 ∧
    weylDimFromPosRoots (posRootsA 1) [(n : ℚ) / 2, -(n : ℚ) / 2] = (n : ℚ) + 1 ∧ corootWeylDim (corootsA 1) [n] = (n : ℚ) + 1 ∧
    (Module.finrank ℂ (SpinRep n) : ℚ) = (n : ℚ) + 1 ∧ (Module.finrank ℂ (SU2SpinSpace n) : ℚ) = (n : ℚ) + 1 := by
  have hpart : partitionOfDynkin 2 ![n] = su2Weight n := by ext i; fin_cases i <;> simp [partitionOfDynkin, su2Weight, singleRowWeight]
  have hlist : List.ofFn (fun i : Fin 2 => (su2Weight n i : ℚ)) = [(n : ℚ), 0] := by simp [List.ofFn_succ, su2Weight, singleRowWeight]
  refine ⟨suWeylDim_su2 n, by rw [← hlist, ← suWeylDim_eq_weylDimFromPosRoots (r := 1) (by omega), suWeylDim_su2], weylDim_A1 n, ?_,
    by rw [finrank_spinRep]; push_cast; rfl, by rw [finrank_su2SpinSpace]; push_cast; rfl⟩
  have hc := suWeylDim_partitionOfDynkin_eq_corootWeylDim (r := 1) (by omega) ![n]; rw [hpart, suWeylDim_su2] at hc; simpa [List.ofFn_succ] using hc.symm

/-- `A₂` (`SU(3)`): all three computable evaluators agree symbolically on `(p+1)(q+1)(p+q+2)/2`. -/
theorem weylDim_A2_all_agree (p q : ℕ) :
    let d := ((p : ℚ) + 1) * ((q : ℚ) + 1) * ((p : ℚ) + (q : ℚ) + 2) / 2
    suWeylDim 3 (partitionOfDynkin 3 ![p, q]) = d ∧
    weylDimFromPosRoots (posRootsA 2) [(2 * (p : ℚ) + q) / 3, (-(p : ℚ) + q) / 3, (-(p : ℚ) - 2 * q) / 3] = d ∧
    corootWeylDim (corootsA 2) [p, q] = d := by
  have hpart : List.ofFn (fun i : Fin 3 => (partitionOfDynkin 3 ![p, q] i : ℚ)) = [(p : ℚ) + (q : ℚ), (q : ℚ), 0] := by
    simp [List.ofFn_succ, partitionOfDynkin, Finset.sum_filter, Fin.sum_univ_two]
  have hshift : weylDimFromPosRoots (posRootsA 2) [(p : ℚ) + (q : ℚ), (q : ℚ), 0] =
      weylDimFromPosRoots (posRootsA 2) [(2 * (p : ℚ) + q) / 3, (-(p : ℚ) + q) / 3, (-(p : ℚ) - 2 * q) / 3] := by
    have hs := weylDimFromPosRoots_posRootsA_shift (r := 2) (by omega) ![(2 * (p : ℚ) + q) / 3, (-(p : ℚ) + q) / 3, (-(p : ℚ) - 2 * q) / 3] (((p : ℚ) + 2 * q) / 3)
    have hL : List.ofFn (fun i : Fin 3 => ![(2 * (p : ℚ) + q) / 3, (-(p : ℚ) + q) / 3, (-(p : ℚ) - 2 * q) / 3] i + ((p : ℚ) + 2 * q) / 3) = [(p : ℚ) + (q : ℚ), (q : ℚ), 0] := by
      simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      exact congrArg₂ List.cons (by ring) (congrArg₂ List.cons (by ring) (congrArg (· :: []) (by ring)))
    have hR : List.ofFn ![(2 * (p : ℚ) + q) / 3, (-(p : ℚ) + q) / 3, (-(p : ℚ) - 2 * q) / 3] = [(2 * (p : ℚ) + q) / 3, (-(p : ℚ) + q) / 3, (-(p : ℚ) - 2 * q) / 3] := by simp [List.ofFn_succ]
    rwa [hL, hR] at hs
  have hsu : suWeylDim 3 (partitionOfDynkin 3 ![p, q]) = ((p : ℚ) + 1) * ((q : ℚ) + 1) * ((p : ℚ) + (q : ℚ) + 2) / 2 := by
    rw [suWeylDim_eq_weylDimFromPosRoots (r := 2) (by omega), hpart, hshift, weylDim_A2]
  have hcor : corootWeylDim (corootsA 2) [p, q] = suWeylDim 3 (partitionOfDynkin 3 ![p, q]) := by
    simpa [List.ofFn_succ] using (suWeylDim_partitionOfDynkin_eq_corootWeylDim (r := 2) (by omega) ![p, q]).symm
  exact ⟨hsu, weylDim_A2 p q, hcor.trans hsu⟩

/-- Concrete cross-evaluator consistency checks for `A₄, B₃, C₂, D₅, G₂, F₄, E₆, E₇, E₈`. -/
theorem weylDim_concrete_classical_and_exceptional :
    (suWeylDim 5 (fundWeight 5) = 5 ∧ weylDimFromPosRoots (posRootsA 4) (toRatVec 5 [4, -1, -1, -1, -1]) = 5 ∧ corootWeylDim (corootsA 4) [1, 0, 0, 0] = 5) ∧
    (suWeylDim 5 (antisym2Weight 5) = 10 ∧ weylDimFromPosRoots (posRootsA 4) (toRatVec 5 [3, 3, -2, -2, -2]) = 10 ∧ corootWeylDim (corootsA 4) [0, 1, 0, 0] = 10) ∧
    (suWeylDim 5 (adjointWeight 5) = 24 ∧ weylDimFromPosRoots (posRootsA 4) (toRatVec 1 [1, 0, 0, 0, -1]) = 24 ∧ corootWeylDim (corootsA 4) [1, 0, 0, 1] = 24) ∧
    (corootWeylDim (corootsB 3) [1, 0, 0] = 7 ∧ weylDimFromPosRoots (posRootsB 3) (List.ofFn (weightB 3 (by omega) ![1, 0, 0])) = 7) ∧
    (corootWeylDim (corootsC 2) [1, 0] = 4 ∧ weylDimFromPosRoots (posRootsC 2) (List.ofFn (weightC 2 ![1, 0])) = 4) ∧
    (corootWeylDim (corootsD 5) [0, 0, 0, 0, 1] = 16 ∧ weylDimFromPosRoots (posRootsD 5) (List.ofFn (weightD 5 (by omega) ![0, 0, 0, 0, 1])) = 16) ∧
    (corootWeylDim corootsG2 [1, 0] = 7 ∧ weylDimFromPosRoots posRootsG2 (weightG2 [1, 0]) = 7) ∧
    (corootWeylDim corootsF4 [0, 0, 0, 1] = 26 ∧ weylDimFromPosRoots posRootsF4 (weightF4 [0, 0, 0, 1]) = 26) ∧
    (corootWeylDim corootsE6 [1, 0, 0, 0, 0, 0] = 27 ∧ weylDimFromPosRoots posRootsE6 (weightE6 [1, 0, 0, 0, 0, 0]) = 27) ∧
    (corootWeylDim corootsE7 [1, 0, 0, 0, 0, 0, 0] = 56 ∧ weylDimFromPosRoots posRootsE7 (weightE7 [1, 0, 0, 0, 0, 0, 0]) = 56) ∧
    (corootWeylDim corootsE8 [1, 0, 0, 0, 0, 0, 0, 0] = 248 ∧ weylDimFromPosRoots posRootsE8 (weightE8 [1, 0, 0, 0, 0, 0, 0, 0]) = 248) := by
  have hB3 : corootWeylDim (corootsB 3) [1, 0, 0] = 7 := corootWeylDim_eq_of_check (by decide)
  have hC2 : corootWeylDim (corootsC 2) [1, 0] = 4 := corootWeylDim_eq_of_check (by decide)
  have hD5 : corootWeylDim (corootsD 5) [0, 0, 0, 0, 1] = 16 := corootWeylDim_eq_of_check (by decide)
  have hG2 : corootWeylDim corootsG2 [1, 0] = 7 := corootWeylDim_eq_of_check (by decide)
  have hF4 : corootWeylDim corootsF4 [0, 0, 0, 1] = 26 := corootWeylDim_eq_of_check (by decide)
  have hE6 : corootWeylDim corootsE6 [1, 0, 0, 0, 0, 0] = 27 := corootWeylDim_eq_of_check (by decide +kernel)
  have hE7 : corootWeylDim corootsE7 [1, 0, 0, 0, 0, 0, 0] = 56 := corootWeylDim_eq_of_check (by decide +kernel)
  have hE8 : corootWeylDim corootsE8 [1, 0, 0, 0, 0, 0, 0, 0] = 248 := corootWeylDim_eq_of_check (by decide +kernel)
  refine ⟨⟨by norm_num [suWeylDim_fund], weylDim_A4_fund, corootWeylDim_eq_of_check (by decide)⟩, ⟨by norm_num [suWeylDim_antisym2], weylDim_A4_antisym, corootWeylDim_eq_of_check (by decide)⟩, ⟨by norm_num [suWeylDim_adjoint], weylDim_A4_adj, corootWeylDim_eq_of_check (by decide)⟩,
    ⟨hB3, (corootWeylDim_B_eq_weylDimFromPosRoots (r := 3) (by omega) ![1, 0, 0]).symm.trans (by simpa [List.ofFn_succ] using hB3)⟩, ⟨hC2, (corootWeylDim_C_eq_weylDimFromPosRoots (r := 2) (by omega) ![1, 0]).symm.trans (by simpa [List.ofFn_succ] using hC2)⟩,
    ⟨hD5, (corootWeylDim_D_eq_weylDimFromPosRoots (r := 5) (by omega) ![0, 0, 0, 0, 1]).symm.trans (by simpa [List.ofFn_succ] using hD5)⟩, ⟨hG2, (corootWeylDim_G2_eq_weylDimFromPosRoots _).symm.trans hG2⟩, ⟨hF4, (corootWeylDim_F4_eq_weylDimFromPosRoots _).symm.trans hF4⟩,
    ⟨hE6, (corootWeylDim_E6_eq_weylDimFromPosRoots _).symm.trans hE6⟩, ⟨hE7, (corootWeylDim_E7_eq_weylDimFromPosRoots _).symm.trans hE7⟩, ⟨hE8, (corootWeylDim_E8_eq_weylDimFromPosRoots _).symm.trans hE8⟩⟩
end ConcreteChecks

end EverythingIsALie.Lie.WeylAndSU2ConsistencyBridge
