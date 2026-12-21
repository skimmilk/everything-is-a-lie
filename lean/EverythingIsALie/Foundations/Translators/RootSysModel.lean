/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.ComputableTrilinearSingletCompiler
import EverythingIsALie.Lie.Representations.FreudenthalMultiplicity

/-!
# Root-System Model, Dynkin Embedding, and Highest-Weight Layer Completeness

Bridges the executable list-based root datum (`RootSys`, `PosRoot`, `Wt`) in
`ComputableTrilinearSingletCompiler.lean` to Mathlib's abstract split semisimple
`[LieAlgebra.IsKilling K L]` root systems:

1. **List and coordinate arithmetic helpers** for `vecAdd`, `vecSub`, `vecNeg`, `vecSubScaled`,
   `dotInt`, `freudDenom`, `incAt`, `subAtOpt`, and `subNatOpt`.
2. **`RootSysModel b R` and `CertifiedPosRoots M posRoots`**: exact correspondence with a Cartan
   base `b` of `rootSystem H`, the Dynkin embedding `wtOfDynkin`, exact simple-reflection
   refinement `reflectSimple_refines`, and Killing-form identities matching `dotInt` and
   `freudDenom`.
3. **Highest-Weight Layer Completeness (`exists_pred_weight_of_depth_pos`)**: every non-highest
   weight `μ ≠ λ` in the support of a finite-dimensional irreducible highest-weight module has a
   predecessor `μ + α_i` in the support for some simple root `α_i ∈ b.support`.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ### 1. List and Coordinate Helpers -/

section ListHelpers

lemma getInt_eq_getElem {xs : List Int} {i : Nat} (hi : i < xs.length) : getInt xs i = xs[i] := by
  simp [getInt, hi]
lemma getInt_vecAdd {a b : List Int} {i : Nat} (ha : i < a.length) (hb : i < b.length) :
    getInt (vecAdd a b) i = getInt a i + getInt b i := by simp [vecAdd, getInt, ha, hb]
lemma getInt_vecSub {a b : List Int} {i : Nat} (ha : i < a.length) (hb : i < b.length) :
    getInt (vecSub a b) i = getInt a i - getInt b i := by simp [vecSub, getInt, ha, hb]
lemma getInt_vecNeg {a : List Int} {i : Nat} (ha : i < a.length) :
    getInt (vecNeg a) i = -getInt a i := by simp [vecNeg, getInt, ha]
lemma getInt_vecSubScaled {a b : List Int} {c : Int} {i : Nat}
    (ha : i < a.length) (hb : i < b.length) :
    getInt (vecSubScaled a b c) i = getInt a i - c * getInt b i := by
  simp [vecSubScaled, getInt, ha, hb]
lemma getInt_replicate {r : Nat} {c : Int} {i : Nat} (hi : i < r) :
    getInt (List.replicate r c) i = c := by simp [getInt, hi]

lemma list_eq_of_getInt_eq {r : Nat} {a b : List Int} (ha : a.length = r) (hb : b.length = r)
    (h : ∀ i : Fin r, getInt a i.1 = getInt b i.1) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm); intro i hi1 hi2
  have hi : i < r := ha ▸ hi1; simpa [getInt, hi1, hi2] using h ⟨i, hi⟩

lemma list_nat_eq_of_getD_eq {r : Nat} {a b : List Nat} (ha : a.length = r) (hb : b.length = r)
    (h : ∀ i : Fin r, a.getD i.1 0 = b.getD i.1 0) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm); intro i hi1 hi2
  have hi : i < r := ha ▸ hi1; simpa [hi1, hi2] using h ⟨i, hi⟩

lemma dotInt_eq_sum : ∀ {r : Nat} {a b : List Int}, a.length = r → b.length = r →
    dotInt a b = ∑ i : Fin r, getInt a i.1 * getInt b i.1
  | 0, [], [], _, _ => by simp [dotInt]
  | r + 1, x :: xs, y :: ys, ha, hb => by
    rw [dotInt, dotInt_eq_sum (by simpa using ha) (by simpa using hb), Fin.sum_univ_succ]
    simp [getInt]

lemma freudDenom_eq_sum : ∀ {r : Nat} {d l m : List Int} {k : List Nat},
    d.length = r → l.length = r → m.length = r → k.length = r →
    freudDenom d l m k =
      ∑ i : Fin r, (k.getD i.1 0 : Int) * getInt d i.1 * (getInt l i.1 + getInt m i.1 + 2)
  | 0, [], [], [], [], _, _, _, _ => by simp [freudDenom]
  | r + 1, d :: ds, l :: ls, m :: ms, k :: ks, hd, hl, hm, hk => by
    rw [freudDenom, freudDenom_eq_sum (by simpa using hd) (by simpa using hl) (by simpa using hm)
      (by simpa using hk), Fin.sum_univ_succ]; simp [getInt]

lemma incAt_length : ∀ (i : Nat) (k : List Nat), (incAt i k).length = k.length
  | 0, [] => rfl | _ + 1, [] => rfl | 0, _ :: _ => rfl
  | i + 1, _ :: xs => by simp [incAt, incAt_length i xs]

lemma incAt_getD : ∀ (i : Nat) (k : List Nat) (j : Nat), i < k.length →
    (incAt i k).getD j 0 = if j = i then k.getD i 0 + 1 else k.getD j 0
  | 0, _ :: _, 0, _ => by simp [incAt]
  | 0, _ :: _, _ + 1, _ => by simp [incAt]
  | _ + 1, _ :: _, 0, _ => by simp [incAt]
  | i + 1, _ :: xs, j + 1, hi => by
    simp only [incAt, List.getD_cons_succ, Nat.succ.injEq]
    exact incAt_getD i xs j (Nat.lt_of_succ_lt_succ hi)

lemma incAt_sum : ∀ (i : Nat) (k : List Nat), i < k.length → (incAt i k).sum = k.sum + 1
  | 0, _ :: _, _ => by simp [incAt]; omega
  | i + 1, _ :: xs, hi => by simp [incAt, incAt_sum i xs (Nat.lt_of_succ_lt_succ hi)]; omega

lemma subAtOpt_some_spec : ∀ {i t : Nat} {k k' : List Nat},
    subAtOpt i t k = some k' →
    k'.length = k.length ∧ i < k.length ∧ t ≤ k.getD i 0 ∧
      k'.sum + t = k.sum ∧
      (∀ j, k'.getD j 0 = if j = i then k.getD i 0 - t else k.getD j 0)
  | 0, t, x :: xs, k', h => by
    dsimp [subAtOpt] at h; split_ifs at h with hlt
    cases h; refine ⟨rfl, Nat.zero_lt_succ _, Nat.le_of_not_lt hlt, ?_, fun j => ?_⟩
    · simp; omega
    · cases j <;> simp
  | i + 1, t, x :: xs, k', h => by
    dsimp [subAtOpt] at h
    cases hs : subAtOpt i t xs with
    | none => simp [hs] at h
    | some ks =>
      rw [hs] at h; cases h
      obtain ⟨hlen, hi, hle, hsum, hget⟩ := subAtOpt_some_spec hs
      refine ⟨by simp [hlen], Nat.succ_lt_succ hi, by simpa using hle, by simp; omega, fun j => ?_⟩
      cases j with | zero => simp | succ j => simpa using hget j
  | 0, _, [], _, h => by simp [subAtOpt] at h
  | _ + 1, _, [], _, h => by simp [subAtOpt] at h

lemma subAtOpt_none_lt : ∀ {i t : Nat} {k : List Nat},
    i < k.length → subAtOpt i t k = none → k.getD i 0 < t
  | 0, t, x :: xs, _, h => by
    dsimp [subAtOpt] at h; split_ifs at h with hlt; simpa using hlt
  | i + 1, t, x :: xs, hi, h => by
    dsimp [subAtOpt] at h
    cases hs : subAtOpt i t xs with
    | none => simpa using subAtOpt_none_lt (Nat.lt_of_succ_lt_succ (by simpa using hi)) hs
    | some ks => simp [hs] at h

lemma subNatOpt_some_spec : ∀ {a b c : List Nat},
    subNatOpt a b = some c →
    c.length = a.length ∧ a.length = b.length ∧ c.sum + b.sum = a.sum ∧
      ∀ j, c.getD j 0 + b.getD j 0 = a.getD j 0
  | [], [], c, h => by cases h; simp
  | x :: xs, y :: ys, c, h => by
    dsimp [subNatOpt] at h; split_ifs at h with hlt
    cases hs : subNatOpt xs ys with
    | none => simp [hs] at h
    | some cs =>
      rw [hs] at h; cases h
      obtain ⟨hl1, hl2, hsum, hget⟩ := subNatOpt_some_spec hs
      refine ⟨by simp [hl1], by simp [hl2], by simp; omega, fun j => ?_⟩
      cases j with | zero => simp; omega | succ j => simpa using hget j
  | [], _ :: _, _, h => by simp [subNatOpt] at h
  | _ :: _, [], _, h => by simp [subNatOpt] at h

lemma subNatOpt_none_exists_lt : ∀ {a b : List Nat},
    a.length = b.length → subNatOpt a b = none → ∃ j < a.length, a.getD j 0 < b.getD j 0
  | [], [], _, h => by simp [subNatOpt] at h
  | x :: xs, y :: ys, hlen, h => by
    dsimp [subNatOpt] at h; split_ifs at h with hlt
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using hlt⟩
    · cases hs : subNatOpt xs ys with
      | none =>
        obtain ⟨j, hj, hlt'⟩ := subNatOpt_none_exists_lt (by simpa using hlen) hs
        exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa using hlt'⟩
      | some cs => simp [hs] at h

lemma sum_getD_eq_list_sum : ∀ {r : Nat} {k : List Nat}, k.length = r →
    ∑ i : Fin r, k.getD i.1 0 = k.sum
  | 0, [], _ => by simp
  | r + 1, x :: xs, h => by
    rw [Fin.sum_univ_succ, List.sum_cons]
    have htail : ∑ i : Fin r, (x :: xs).getD i.succ.1 0 = xs.sum := by
      simpa using sum_getD_eq_list_sum (by simpa using h)
    rw [htail]; simp

end ListHelpers

/-! ### 2. `RootSysModel`, `CertifiedPosRoots`, `wtOfDynkin`, and Killing Bridge -/

section RootSysModelSection
noncomputable section

open scoped BigOperators EverythingIsALie.Lie.WeylGroupWeightInvariance
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylDimension (posRoots mem_posRoots weylRho weylRho_pairing_simple
  support_subset_posRoots)
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.CartanWeylExistence
open EverythingIsALie.Lie.SplitTriangularizability EverythingIsALie.Lie.FreudenthalMultiplicity

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] {b : (rootSystem H).Base} {R : RootSys}

/-- Exact correspondence between an executable `RootSys` and a Cartan base `b` of a split
semisimple `[LieAlgebra.IsKilling K L]` Lie algebra. -/
structure RootSysModel (b : (rootSystem H).Base) (R : RootSys) where
  idxEquiv : Fin R.rank ≃ b.support
  cartan_len : R.cartan.length = R.rank
  row_len : ∀ i : Fin R.rank, (getRow R.cartan i.1).length = R.rank
  symm_len : R.symm.length = R.rank
  cartan_eq : ∀ i j : Fin R.rank,
    (getInt (getRow R.cartan i.1) j.1 : K) =
      (rootSystem H).coroot' (idxEquiv j).1 ((rootSystem H).root (idxEquiv i).1)
  symm_pos : ∀ i : Fin R.rank, 0 < getInt R.symm i.1
  symm_killing : ∃ c₀ : K, c₀ ≠ 0 ∧ ∀ i : Fin R.rank,
    (getInt R.symm i.1 : K) * c₀ =
      killingDualForm H ((rootSystem H).root (idxEquiv i).1) ((rootSystem H).root (idxEquiv i).1)

/-- Embeds a Dynkin-coordinate weight `x : Wt` as the unique element of `Dual K H` pairing with
simple coroot `α_j^∨` to `x_j`. -/
def wtOfDynkin (M : RootSysModel b R) (x : Wt) : Dual K H :=
  b.flip.toWeightBasis.constr K (fun j => (getInt x (M.idxEquiv.symm ⟨j.1, j.2⟩).1 : K))

/-- Weight `wtOfDynkin M lam - ∑ k_i α_i` specified by simple-root lowering coordinates `k`. -/
def wtOfCoords (M : RootSysModel b R) (lam : Wt) (k : List Nat) : Dual K H :=
  wtOfDynkin M lam - ∑ i : Fin R.rank, (k.getD i.1 0 : K) • (rootSystem H).root (M.idxEquiv i).1

lemma wtOfDynkin_coroot' (M : RootSysModel b R) (x : Wt) (j : Fin R.rank) :
    (rootSystem H).coroot' (M.idxEquiv j).1 (wtOfDynkin M x) = (getInt x j.1 : K) := by
  let jf : b.flip.support := ⟨(M.idxEquiv j).1, (M.idxEquiv j).2⟩
  change (wtOfDynkin M x) ((rootSystem H).coroot jf.1) = _
  rw [show (rootSystem H).coroot jf.1 = b.flip.toWeightBasis jf from (b.flip.toWeightBasis_apply jf).symm]
  unfold wtOfDynkin; rw [Basis.constr_basis]
  change (getInt x (M.idxEquiv.symm (M.idxEquiv j)).1 : K) = _
  rw [Equiv.symm_apply_apply]

lemma dual_ext_coroot' (M : RootSysModel b R) {μ ν : Dual K H}
    (h : ∀ j : Fin R.rank, (rootSystem H).coroot' (M.idxEquiv j).1 μ =
      (rootSystem H).coroot' (M.idxEquiv j).1 ν) : μ = ν := by
  refine b.flip.toWeightBasis.ext fun α => ?_
  rw [b.flip.toWeightBasis_apply]
  have h' := h (M.idxEquiv.symm ⟨α.1, α.2⟩)
  change μ ((rootSystem H).coroot (M.idxEquiv (M.idxEquiv.symm ⟨α.1, α.2⟩)).1) =
    ν ((rootSystem H).coroot (M.idxEquiv (M.idxEquiv.symm ⟨α.1, α.2⟩)).1) at h'
  rw [Equiv.apply_symm_apply] at h'; exact h'

lemma wtOfDynkin_injective (M : RootSysModel b R) {x y : Wt}
    (hx : x.length = R.rank) (hy : y.length = R.rank)
    (heq : wtOfDynkin M x = wtOfDynkin M y) : x = y :=
  list_eq_of_getInt_eq hx hy fun j => Int.cast_injective (α := K) <| by
    rw [← wtOfDynkin_coroot' M x j, ← wtOfDynkin_coroot' M y j, heq]

lemma wtOfDynkin_add (M : RootSysModel b R) {x y : Wt}
    (hx : x.length = R.rank) (hy : y.length = R.rank) :
    wtOfDynkin M (vecAdd x y) = wtOfDynkin M x + wtOfDynkin M y :=
  dual_ext_coroot' M fun j => by
    rw [map_add, wtOfDynkin_coroot', wtOfDynkin_coroot', wtOfDynkin_coroot',
      getInt_vecAdd (by omega) (by omega), Int.cast_add]

lemma wtOfDynkin_sub (M : RootSysModel b R) {x y : Wt}
    (hx : x.length = R.rank) (hy : y.length = R.rank) :
    wtOfDynkin M (vecSub x y) = wtOfDynkin M x - wtOfDynkin M y :=
  dual_ext_coroot' M fun j => by
    rw [map_sub, wtOfDynkin_coroot', wtOfDynkin_coroot', wtOfDynkin_coroot',
      getInt_vecSub (by omega) (by omega), Int.cast_sub]

lemma wtOfDynkin_neg (M : RootSysModel b R) {x : Wt} (hx : x.length = R.rank) :
    wtOfDynkin M (vecNeg x) = -wtOfDynkin M x :=
  dual_ext_coroot' M fun j => by
    rw [map_neg, wtOfDynkin_coroot', wtOfDynkin_coroot', getInt_vecNeg (by omega), Int.cast_neg]

lemma wtOfDynkin_rho (M : RootSysModel b R) :
    wtOfDynkin M (List.replicate R.rank 1) = weylRho b := by
  classical
  refine dual_ext_coroot' M fun j => ?_
  rw [wtOfDynkin_coroot', getInt_replicate j.2, Int.cast_one]
  exact (weylRho_pairing_simple (M.idxEquiv j).2).symm

lemma wtOfDynkin_row (M : RootSysModel b R) (i : Fin R.rank) :
    wtOfDynkin M (getRow R.cartan i.1) = (rootSystem H).root (M.idxEquiv i).1 :=
  dual_ext_coroot' M fun j => by rw [wtOfDynkin_coroot', M.cartan_eq i j]

/-- Exact refinement of executable simple reflection `reflectSimple` to `weylGroup.ofIdx`. -/
theorem reflectSimple_refines (M : RootSysModel b R) {i : Nat} (hi : i < R.rank)
    {x : Wt} (hx : x.length = R.rank) :
    wtOfDynkin M (reflectSimple R.cartan i x) =
      weylGroup.ofIdx (rootSystem H) (M.idxEquiv ⟨i, hi⟩).1 • wtOfDynkin M x := by
  refine dual_ext_coroot' M fun j => ?_
  have hrl : (getRow R.cartan i).length = R.rank := M.row_len ⟨i, hi⟩
  change (rootSystem H).coroot' (M.idxEquiv j).1 (wtOfDynkin M (vecSubScaled x (getRow R.cartan i) (getInt x i))) =
    (rootSystem H).coroot' (M.idxEquiv j).1 ((rootSystem H).reflection (M.idxEquiv ⟨i, hi⟩).1 (wtOfDynkin M x))
  rw [wtOfDynkin_coroot', getInt_vecSubScaled (by omega) (by omega),
    RootPairing.reflection_apply, map_sub, map_smul, smul_eq_mul,
    wtOfDynkin_coroot' M x j, wtOfDynkin_coroot' M x ⟨i, hi⟩, ← M.cartan_eq ⟨i, hi⟩ j]
  push_cast; ring

lemma wtOfDynkin_isDominantIntegral (M : RootSysModel b R) {lam : Wt}
    (hlen : lam.length = R.rank) (hdom : ∀ x ∈ lam, 0 ≤ x) :
    IsDominantIntegral b (wtOfDynkin M lam) := by
  intro α hα
  let j : Fin R.rank := M.idxEquiv.symm ⟨α, hα⟩
  have hjl : j.1 < lam.length := by omega
  have hxj : 0 ≤ getInt lam j.1 := by rw [getInt_eq_getElem hjl]; exact hdom _ (List.getElem_mem hjl)
  refine ⟨(getInt lam j.1).toNat, ?_⟩
  have hcor : (rootSystem H).coroot' α (wtOfDynkin M lam) = (getInt lam j.1 : K) := by
    have := wtOfDynkin_coroot' M lam j; simpa [j] using this
  change (rootSystem H).coroot' α (wtOfDynkin M lam) = _; rw [hcor]
  exact_mod_cast (Int.toNat_of_nonneg hxj).symm

/-- Certification that `posRoots : List PosRoot` bijectively represents `WeylDimension.posRoots b`
with exact simple-root coordinates, Dynkin labels, scaled coordinates, and Killing norm squares. -/
structure CertifiedPosRoots (M : RootSysModel b R) (posRoots : List PosRoot) where
  nodup : posRoots.Nodup
  coords_len : ∀ α ∈ posRoots, α.coords.length = R.rank
  dynkin_len : ∀ α ∈ posRoots, α.dynkin.length = R.rank
  scaled_len : ∀ α ∈ posRoots, α.scaled.length = R.rank
  scaled_getInt : ∀ α ∈ posRoots, ∀ i : Fin R.rank,
    getInt α.scaled i.1 = (α.coords.getD i.1 0 : Int) * getInt R.symm i.1
  normSq_eq : ∀ α ∈ posRoots, α.normSq = dotInt α.dynkin α.scaled
  rootEquiv : {α // α ∈ posRoots} ≃ {r // r ∈ WeylDimension.posRoots b}
  root_eq : ∀ α : {α // α ∈ posRoots},
    (rootSystem H).root (rootEquiv α).1 =
      ∑ i : Fin R.rank, (α.1.coords.getD i.1 0 : K) • (rootSystem H).root (M.idxEquiv i).1
  dynkin_eq : ∀ α : {α // α ∈ posRoots},
    wtOfDynkin M α.1.dynkin = (rootSystem H).root (rootEquiv α).1

lemma CertifiedPosRoots.coords_sum_pos {M : RootSysModel b R} {posRoots : List PosRoot}
    (hpos : CertifiedPosRoots M posRoots) {α : PosRoot} (hα : α ∈ posRoots) :
    0 < α.coords.sum := by
  by_contra h0
  have hsum0 : α.coords.sum = 0 := Nat.eq_zero_of_not_pos h0
  have hall : ∀ i : Fin R.rank, α.coords.getD i.1 0 = 0 := fun i => by
    have hle : α.coords.getD i.1 0 ≤ ∑ j : Fin R.rank, α.coords.getD j.1 0 :=
      Finset.single_le_sum (f := fun j : Fin R.rank => α.coords.getD j.1 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [sum_getD_eq_list_sum (hpos.coords_len α hα), hsum0] at hle; omega
  exact (rootSystem H).ne_zero _ <| by
    rw [hpos.root_eq ⟨α, hα⟩]; exact Finset.sum_eq_zero fun i _ => by rw [hall i]; simp

lemma two_mul_killingDualForm_simple (M : RootSysModel b R) {c₀ : K}
    (hc₀ : ∀ i : Fin R.rank, (getInt R.symm i.1 : K) * c₀ =
      killingDualForm H ((rootSystem H).root (M.idxEquiv i).1) ((rootSystem H).root (M.idxEquiv i).1))
    (x : Wt) (i : Fin R.rank) :
    2 * killingDualForm H (wtOfDynkin M x) ((rootSystem H).root (M.idxEquiv i).1) =
      ((getInt x i.1 * getInt R.symm i.1 : Int) : K) * c₀ := by
  have h : 2 * killingDualForm H ((rootSystem H).root (M.idxEquiv i).1) (wtOfDynkin M x) =
      (rootSystem H).coroot' (M.idxEquiv i).1 (wtOfDynkin M x) *
        killingDualForm H ((rootSystem H).root (M.idxEquiv i).1) ((rootSystem H).root (M.idxEquiv i).1) :=
    invariantForm_two_mul_root_apply (killingInvariantForm H) (M.idxEquiv i).1 (wtOfDynkin M x)
  rw [killingDualForm_symm, h, wtOfDynkin_coroot' M x i, ← hc₀ i]; push_cast; ring

lemma two_mul_killingDualForm_posRoot {M : RootSysModel b R} {posRoots : List PosRoot}
    (hpos : CertifiedPosRoots M posRoots) {c₀ : K}
    (hc₀ : ∀ i : Fin R.rank, (getInt R.symm i.1 : K) * c₀ =
      killingDualForm H ((rootSystem H).root (M.idxEquiv i).1) ((rootSystem H).root (M.idxEquiv i).1))
    {x : Wt} (hx : x.length = R.rank) {α : PosRoot} (hα : α ∈ posRoots) :
    2 * killingDualForm H (wtOfDynkin M x) ((rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1) =
      (dotInt x α.scaled : K) * c₀ := by
  rw [hpos.root_eq ⟨α, hα⟩, map_sum, Finset.mul_sum, dotInt_eq_sum hx (hpos.scaled_len α hα),
    Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_left_comm, two_mul_killingDualForm_simple M hc₀ x i,
    hpos.scaled_getInt α hα i]; push_cast; ring

lemma two_mul_killingDualForm_posRoot_self {M : RootSysModel b R} {posRoots : List PosRoot}
    (hpos : CertifiedPosRoots M posRoots) {c₀ : K}
    (hc₀ : ∀ i : Fin R.rank, (getInt R.symm i.1 : K) * c₀ =
      killingDualForm H ((rootSystem H).root (M.idxEquiv i).1) ((rootSystem H).root (M.idxEquiv i).1))
    {α : PosRoot} (hα : α ∈ posRoots) :
    2 * killingDualForm H ((rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1)
        ((rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1) = (α.normSq : K) * c₀ := by
  have h := two_mul_killingDualForm_posRoot hpos hc₀ (hpos.dynkin_len α hα) hα
  rw [hpos.dynkin_eq ⟨α, hα⟩, ← hpos.normSq_eq α hα] at h; exact h

lemma two_mul_casimir_diff (M : RootSysModel b R) {c₀ : K}
    (hc₀ : ∀ i : Fin R.rank, (getInt R.symm i.1 : K) * c₀ =
      killingDualForm H ((rootSystem H).root (M.idxEquiv i).1) ((rootSystem H).root (M.idxEquiv i).1))
    {lam mu : Wt} {k : List Nat} (hlam : lam.length = R.rank) (hmu : mu.length = R.rank)
    (hk : k.length = R.rank) (hwt : wtOfDynkin M mu = wtOfCoords M lam k) :
    2 * (killingDualForm H (wtOfDynkin M lam + weylRho b) (wtOfDynkin M lam + weylRho b) -
        killingDualForm H (wtOfDynkin M mu + weylRho b) (wtOfDynkin M mu + weylRho b)) =
      (freudDenom R.symm lam mu k : K) * c₀ := by
  classical
  set B := killingDualForm H; set ρ := weylRho b
  have hdiff : wtOfDynkin M lam - wtOfDynkin M mu =
      ∑ i : Fin R.rank, (k.getD i.1 0 : K) • (rootSystem H).root (M.idxEquiv i).1 := by
    rw [hwt, wtOfCoords, sub_sub_cancel]
  have hquad : B (wtOfDynkin M lam + ρ) (wtOfDynkin M lam + ρ) -
      B (wtOfDynkin M mu + ρ) (wtOfDynkin M mu + ρ) =
      B (wtOfDynkin M lam - wtOfDynkin M mu) (wtOfDynkin M lam + wtOfDynkin M mu + (2 : K) • ρ) := by
    have hs1 : B ρ (wtOfDynkin M lam) = B (wtOfDynkin M lam) ρ := killingDualForm_symm H _ _
    have hs2 : B ρ (wtOfDynkin M mu) = B (wtOfDynkin M mu) ρ := killingDualForm_symm H _ _
    have hs3 : B (wtOfDynkin M mu) (wtOfDynkin M lam) = B (wtOfDynkin M lam) (wtOfDynkin M mu) :=
      killingDualForm_symm H _ _
    simp only [LinearMap.map_sub₂, map_add, map_smul, LinearMap.add_apply, smul_eq_mul]
    rw [hs1, hs2, hs3]; ring
  rw [hquad, hdiff, map_sum, LinearMap.sum_apply, Finset.mul_sum,
    freudDenom_eq_sum M.symm_len hlam hmu hk, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]
  have hpair := invariantForm_two_mul_root_apply (killingInvariantForm H) (M.idxEquiv i).1
    (wtOfDynkin M lam + wtOfDynkin M mu + (2 : K) • ρ)
  change 2 * B ((rootSystem H).root (M.idxEquiv i).1) _ =
    (rootSystem H).coroot' (M.idxEquiv i).1 (wtOfDynkin M lam + wtOfDynkin M mu + (2 : K) • ρ) *
      B ((rootSystem H).root (M.idxEquiv i).1) ((rootSystem H).root (M.idxEquiv i).1) at hpair
  rw [hpair, map_add, map_add, map_smul, smul_eq_mul,
    wtOfDynkin_coroot' M lam i, wtOfDynkin_coroot' M mu i,
    show (rootSystem H).coroot' (M.idxEquiv i).1 ρ = 1 from weylRho_pairing_simple (M.idxEquiv i).2,
    ← hc₀ i]; push_cast; ring

end
end RootSysModelSection

/-! ### 3. Highest-Weight Layer Completeness and Weight-Coordinate Decomposition -/

section LayerCompleteness
noncomputable section

open scoped BigOperators
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight
open EverythingIsALie.Lie.WeylDimension (posRoots mem_posRoots)
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.SplitTriangularizability

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] (b : (rootSystem H).Base)

private lemma rootSpace_le_lieSpan_simple_neg {α : H.root} (hα : ¬ b.IsPos α) :
    letI := (rootSystem H).indexNeg
    (rootSpace H α.1).toSubmodule ≤
      (LieSubalgebra.lieSpan K L (⨆ i ∈ b.support, (rootSpace H (-i).1 : Set L))).toSubmodule := by
  let := (rootSystem H).indexNeg
  set S := LieSubalgebra.lieSpan K L (⨆ i ∈ b.support, (rootSpace H (-i).1 : Set L))
  have hpos : b.IsPos (-α) := (RootPairing.Base.IsPos.neg_iff_not b α).mpr hα
  have hmain : ∀ β : H.root, b.IsPos β → (rootSpace H (-β).1).toSubmodule ≤ S.toSubmodule := by
    intro β hβ
    refine hβ.induction_on_add (p := fun γ => (rootSpace H (-γ).1).toSubmodule ≤ S.toSubmodule)
      (fun i hi x hx => LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩))
      fun i j k hk hi hj z hz => ?_
    have hneg_add : (rootSystem H).root (-i) + (rootSystem H).root (-j) = (rootSystem H).root (-k) := by
      have hn : ∀ r : H.root, (rootSystem H).root (-r) = -(rootSystem H).root r := fun r =>
        ((rootSystem H).root_reflectionPerm r r).trans ((rootSystem H).reflection_apply_self r)
      rw [hn, hn, hn, ← neg_add, hk]
    have hadd : (((-i).1 : H → K) + (-j).1) = ((-k).1 : H → K) := funext (DFunLike.congr_fun hneg_add)
    obtain ⟨x, hx, y, hy, hne⟩ := exists_lie_ne_zero_of_root_add (H.isNonZero_coe_root (-i))
      (hadd.symm ▸ (-k).1.genWeightSpace_ne_bot)
    have hmem := hadd ▸ lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨⁅x, y⁆, hmem⟩ : rootSpace H (-k).1)
      (by simpa using hne)).mp (finrank_rootSpace_eq_one (-k).1 (H.isNonZero_coe_root (-k))) ⟨z, hz⟩
    exact (show c • ⁅x, y⁆ = z from congrArg Subtype.val hc) ▸ S.smul_mem c
      (S.lie_mem (hi hx) (LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.mpr ⟨j, hj, hy⟩)))
  have hnegneg : -(-α) = α := (rootSystem H).root.injective <| by
    have hn : ∀ r : H.root, (rootSystem H).root (-r) = -(rootSystem H).root r := fun r =>
      ((rootSystem H).root_reflectionPerm r r).trans ((rootSystem H).reflection_apply_self r)
    rw [hn, hn, neg_neg]
  have hres := hmain (-α) hpos; rwa [hnegneg] at hres

/-- **Highest-Weight Layer Completeness:** in any finite-dimensional irreducible `L`-module with
highest weight `lam`, every weight `μ ≠ lam` in the support of `formalChar H M` has at least one
predecessor `μ + α_i` (`i ∈ b.support`) in the support. -/
theorem exists_pred_weight_of_depth_pos [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam)
    {μ : Dual K H} (hμ : μ ∈ (formalChar H M).coeff.support) (hne : μ ≠ lam) :
    ∃ i ∈ b.support, μ + (rootSystem H).root i ∈ (formalChar H M).coeff.support := by
  let := (rootSystem H).indexNeg
  have : IsTriangularizable K H M := isTriangularizable_of_isKilling
  by_contra! hnone
  have hbot_pred : ∀ i ∈ b.support, genWeightSpace M (μ + (rootSystem H).root i) = ⊥ := fun i hi =>
    by_contra fun h => hnone i hi ((formalChar_support_iff H M _).mpr h)
  let T₀ : Submodule K M :=
    ⨆ (i ∈ b.support), Submodule.span K {x : M | ∃ y ∈ rootSpace H (-i).1, ∃ w : M, ⁅y, w⁆ = x}
  let stab : LieSubalgebra K L :=
    { carrier := {x : L | ∀ w : M, ⁅x, w⁆ ∈ T₀}
      zero_mem' := fun _ => by simp
      add_mem' := fun hx hy w => by show ⁅_ + _, w⁆ ∈ T₀; rw [add_lie]; exact add_mem (hx w) (hy w)
      smul_mem' := fun c _ hx w => by show ⁅c • _, w⁆ ∈ T₀; rw [smul_lie]; exact T₀.smul_mem c (hx w)
      lie_mem' := fun {x y} hx hy w => by
        show ⁅⁅x, y⁆, w⁆ ∈ T₀; rw [lie_lie]; exact sub_mem (hx ⁅y, w⁆) (hy ⁅x, w⁆) }
  have hsimp_le : LieSubalgebra.lieSpan K L (⨆ i ∈ b.support, (rootSpace H (-i).1 : Set L)) ≤ stab :=
    LieSubalgebra.lieSpan_le.mpr fun y hy w => by
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        (Submodule.subset_span ⟨y, hyi, w, rfl⟩))
  have hneg_stab : ∀ y ∈ negRootSubmodule b, ∀ w : M, ⁅y, w⁆ ∈ T₀ := fun y hy => by
    have hle : (negRootSubmodule b).toSubmodule ≤ stab.toSubmodule := by
      rw [negRootSubmodule, LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun α => ?_; rw [LieSubmodule.iSup_toSubmodule]
      exact iSup_le fun hα => (rootSpace_le_lieSpan_simple_neg b hα).trans hsimp_le
    exact hle hy
  have hspan_le : negSpan b v ≤ (K ∙ v) ⊔ T₀ := iSup_le fun
    | 0 => le_sup_left
    | n + 1 => le_sup_of_le_right (Submodule.span_le.mpr fun _ ⟨y, hy, w, _, h⟩ => h ▸ hneg_stab y hy w)
  have htop : (K ∙ v) ⊔ T₀ = ⊤ := eq_top_iff.mpr <| by
    have hcyc : LieSubmodule.lieSpan K L {v} = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hb => hv.ne_zero <| by
        have h : v ∈ LieSubmodule.lieSpan K L {v} := LieSubmodule.subset_lieSpan rfl; rwa [hb] at h
    calc (⊤ : Submodule K M) = (LieSubmodule.lieSpan K L {v}).toSubmodule := by rw [hcyc]; rfl
      _ = negSpan b v := lieSpan_singleton_eq_negSpan b hv
      _ ≤ (K ∙ v) ⊔ T₀ := hspan_le
  set W : LieSubmodule K H M := ⨆ (χ : H → K) (_ : χ ≠ (μ : H → K)), genWeightSpace M χ
  have hv_mem : (K ∙ v) ≤ W.toSubmodule := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr <|
    LieSubmodule.mem_iSup_of_mem (lam : H → K) (LieSubmodule.mem_iSup_of_mem
      ((DFunLike.coe_injective (F := Dual K H)).ne hne.symm) (hv.mem_genWeightSpace b)))
  have hT₀_le : T₀ ≤ W.toSubmodule := iSup₂_le fun i hi =>
    Submodule.span_le.mpr <| by
      rintro _ ⟨y, hy, w, rfl⟩
      have hw : w ∈ ⨆ χ : H → K, genWeightSpace M χ := by rw [iSup_genWeightSpace_eq_top K H M]; trivial
      induction hw using LieSubmodule.iSup_induction' with
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
      | mem χ z hz =>
        have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace hy hz
        by_cases heq : (((-i).1 : H → K) + χ) = (μ : H → K)
        · have hχ : χ = ((μ + (rootSystem H).root i : Dual K H) : H → K) := by
            ext h; have h1 := congrFun heq h
            have hneg_i : ((-i).1 : H → K) h = -(i.1 : H → K) h :=
              DFunLike.congr_fun (((rootSystem H).root_reflectionPerm i i).trans
                ((rootSystem H).reflection_apply_self i)) h
            simp only [Pi.add_apply, hneg_i] at h1
            change χ h = μ h + i.1 h; linear_combination h1
          rw [hχ, hbot_pred i hi] at hz; have hz0 : z = 0 := hz; simp [hz0]
        · exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem heq hmem)
  have hWtop : W = ⊤ := LieSubmodule.toSubmodule_injective (eq_top_iff.mpr (htop ▸ sup_le hv_mem hT₀_le))
  have hbotμ : genWeightSpace M (μ : H → K) = ⊥ :=
    disjoint_top.mp (hWtop ▸ iSupIndep_genWeightSpace K H M (μ : H → K))
  exact ((formalChar_support_iff H M μ).mp hμ) hbotμ

/-- Membership in the simple-root nonnegative integer cone is equivalent to a natural-number
coordinate expansion on `b.support`. -/
lemma mem_closure_iff_exists_nat {x : Dual K H} :
    x ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support) ↔
      ∃ f : b.support → ℕ, x = ∑ j : b.support, (f j : K) • (rootSystem H).root j.1 := by
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy; classical
      exact ⟨fun j => if j = ⟨i, hi⟩ then 1 else 0, by simp⟩
    | zero => exact ⟨fun _ => 0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨f₁, rfl⟩ := ih₁; obtain ⟨f₂, rfl⟩ := ih₂
      refine ⟨fun j => f₁ j + f₂ j, ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by push_cast; rw [add_smul]
  · rintro ⟨f, rfl⟩
    refine AddSubmonoid.sum_mem _ fun j _ => ?_
    have hj : (rootSystem H).root j.1 ∈ (rootSystem H).root '' b.support := ⟨j.1, j.2, rfl⟩
    rw [Nat.cast_smul_eq_nsmul]; exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure hj) _

private lemma repr_sum_idxEquiv {R : RootSys} (M : RootSysModel b R) (c : Fin R.rank → K)
    (i : Fin R.rank) :
    b.toWeightBasis.repr (∑ j : Fin R.rank, c j • (rootSystem H).root (M.idxEquiv j).1) (M.idxEquiv i) = c i := by
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have hbas : ∀ j : Fin R.rank,
      b.toWeightBasis.repr ((rootSystem H).root (M.idxEquiv j).1) (M.idxEquiv i) =
        if j = i then 1 else 0 := fun j => by
    rw [show (rootSystem H).root (M.idxEquiv j).1 = b.toWeightBasis (M.idxEquiv j) from
      (RootPairing.Base.toWeightBasis_apply b (M.idxEquiv j)).symm, Basis.repr_self]
    by_cases hji : j = i <;> simp [hji]
  simp only [hbas, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma wtOfCoords_injective {R : RootSys} (M : RootSysModel b R) (lam : Wt)
    {k₁ k₂ : List Nat} (h₁ : k₁.length = R.rank) (h₂ : k₂.length = R.rank)
    (heq : wtOfCoords M lam k₁ = wtOfCoords M lam k₂) : k₁ = k₂ := by
  have hsum := sub_right_inj.mp heq
  refine list_nat_eq_of_getD_eq h₁ h₂ fun i => Nat.cast_injective (R := K) ?_
  have hrepr := congrArg (fun x => b.toWeightBasis.repr x (M.idxEquiv i)) hsum
  rw [repr_sum_idxEquiv, repr_sum_idxEquiv] at hrepr; exact hrepr

lemma not_weightLE_of_neg_coord {R : RootSys} (M : RootSysModel b R) {lam : Wt} {ν : Dual K H}
    {z : Fin R.rank → Int}
    (hdiff : wtOfDynkin M lam - ν = ∑ i : Fin R.rank, (z i : K) • (rootSystem H).root (M.idxEquiv i).1)
    {i₀ : Fin R.rank} (hneg : z i₀ < 0) : ¬ WeightLE b ν (wtOfDynkin M lam) := by
  intro hle
  obtain ⟨f, hf⟩ := (mem_closure_iff_exists_nat b).mp hle
  have hsum : ∑ i : Fin R.rank, (z i : K) • (rootSystem H).root (M.idxEquiv i).1 =
      ∑ i : Fin R.rank, (f (M.idxEquiv i) : K) • (rootSystem H).root (M.idxEquiv i).1 := by
    rw [← hdiff, hf]; exact (Fintype.sum_equiv M.idxEquiv _ _ fun _ => rfl).symm
  have hrepr := congrArg (fun x => b.toWeightBasis.repr x (M.idxEquiv i₀)) hsum
  rw [repr_sum_idxEquiv, repr_sum_idxEquiv] at hrepr
  have hz : z i₀ = (f (M.idxEquiv i₀) : Int) := Int.cast_injective (α := K) (by simpa using hrepr)
  omega

lemma exists_nat_coords_of_weightLE {R : RootSys} (M : RootSysModel b R) {lam : Wt}
    {μ : Dual K H} (hle : WeightLE b μ (wtOfDynkin M lam)) :
    ∃ k : List Nat, k.length = R.rank ∧ μ = wtOfCoords M lam k := by
  obtain ⟨f, hf⟩ := (mem_closure_iff_exists_nat b).mp hle
  refine ⟨List.ofFn (fun i : Fin R.rank => f (M.idxEquiv i)), by simp, ?_⟩
  have hsum : wtOfDynkin M lam - μ =
      ∑ i : Fin R.rank, ((List.ofFn (fun i : Fin R.rank => f (M.idxEquiv i))).getD i.1 0 : K) •
        (rootSystem H).root (M.idxEquiv i).1 := by
    rw [hf]; refine (Fintype.sum_equiv M.idxEquiv _ _ fun i => ?_).symm; simp
  rw [wtOfCoords, ← hsum, sub_sub_cancel]

end
end LayerCompleteness

end EverythingIsALie.Foundations.Translators