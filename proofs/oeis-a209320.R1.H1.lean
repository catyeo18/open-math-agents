import OMAReductions.R_oeis_a209320_R1

open OMA.S_oeis_a209320
open Finset

/-- Practical in the divisor-sum form; it implies `IsPractical` since `m ≤ σ(m)`. -/
private def Practical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

-- In descending order, a divisor can be added once the smaller divisors
-- already represent all values up to one below it.
private def covering : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ∉ ds ∧ d ≤ ds.sum+1) && covering ds

private theorem covers (ds : List ℕ) (h : covering ds = true) (k : ℕ) (hk : k ≤ ds.sum) :
    ∃ s : Finset ℕ, s ⊆ ds.toFinset ∧ ∑ d ∈ s, d = k := by
  induction ds generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    simp only [covering, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hf, hd⟩, hds⟩ := h
    simp only [List.sum_cons] at hk
    rw [List.toFinset_cons]
    by_cases ht : k ≤ ds.sum
    · obtain ⟨s, hs, he⟩ := ih hds k ht
      exact ⟨s, hs.trans (Finset.subset_insert _ _), he⟩
    · obtain ⟨s, hs, he⟩ := ih hds (k-d) (by omega)
      have hn : d ∉ s := fun hm => hf (List.mem_toFinset.mp (hs hm))
      exact ⟨insert d s, Finset.insert_subset_insert _ hs, by rw [Finset.sum_insert hn, he]; omega⟩


private def Complete (S : Finset ℕ) : Prop :=
  ∀ k ≤ ∑ d ∈ S, d, ∃ t : Finset ℕ, t ⊆ S ∧ ∑ d ∈ t, d = k

private theorem grow (A E : Finset ℕ) (ha : Complete A)
    (hb : ∀ d ∈ E, d ≤ (∑ x ∈ A, x)+1) : Complete (E ∪ A) := by
  induction E using Finset.induction_on with
  | empty => simpa using ha
  | @insert d E hd ih =>
    have h := ih (fun x hx => hb x (Finset.mem_insert_of_mem hx))
    rw [Finset.insert_union]
    by_cases hd' : d ∈ E ∪ A
    · simpa only [Finset.insert_eq_of_mem hd'] using h
    intro k hk
    rw [Finset.sum_insert hd'] at hk
    by_cases hk' : k ≤ ∑ x ∈ E ∪ A, x
    · obtain ⟨t, ht, hv⟩ := h k hk'
      exact ⟨t, ht.trans (Finset.subset_insert _ _), hv⟩
    · have hd0 := hb d (Finset.mem_insert_self d E)
      have hs : (∑ x ∈ A, x) ≤ ∑ x ∈ E ∪ A, x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right
      obtain ⟨t, ht, hv⟩ := h (k-d) (by omega)
      have hdt : d ∉ t := fun hh => hd' (ht hh)
      exact ⟨insert d t, Finset.insert_subset_insert _ ht, by rw [Finset.sum_insert hdt, hv]; omega⟩

private theorem covered_sum {ds : List ℕ} (h : covering ds = true) :
    (∑ d ∈ ds.toFinset, d) = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [covering, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd : d ∉ ds.toFinset := fun hmem => h.1.1 (List.mem_toFinset.mp hmem)
    rw [List.toFinset_cons, Finset.sum_insert hd, List.sum_cons, ih h.2]

private def checkDivs (m : ℕ) (ds : List ℕ) := covering ds &&
  decide (0 < m ∧ m ≤ ds.sum) && ds.all (fun d => decide (d ∣ m))

private theorem practicalOf {m : ℕ} {ds : List ℕ} (h : checkDivs m ds = true) : Practical m := by
  simp only [checkDivs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hc, hm, hsum⟩, hdiv⟩ := h
  have htotal := covered_sum hc
  rw [← htotal] at hsum
  have hsub : ds.toFinset ⊆ m.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨hdiv x (List.mem_toFinset.mp hx), hm.ne'⟩
  have hcover : Complete ds.toFinset := fun k hk => covers ds hc k (hk.trans htotal.le)
  have he := grow ds.toFinset m.divisors hcover (fun d hd =>
    (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1).trans (by omega))
  rw [Finset.union_eq_left.mpr hsub] at he
  exact ⟨hm, he⟩


private theorem factorialValue : Nat.factorial 255 = 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e4580000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

private def smallTest (q : ℕ) : Bool :=
  if q ≤ 255 then decide (2 ≤ q ∧ q.gcd (Nat.factorial (q - 1)) = 1) else decide (q < 65536 ∧ q.gcd 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e4580000000000000000000000000000000000000000000000000000000000000 = 1)

private theorem smallSound {q : ℕ} (h : smallTest q = true) : q.Prime := by
  unfold smallTest at h
  split at h
  · rename_i hl0
    obtain ⟨h2, hg0⟩ : 2 ≤ q ∧ q.gcd (Nat.factorial (q - 1)) = 1 := of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩
    intro p hp hsq hd
    have hlt : q.sqrt < q := Nat.sqrt_lt_self (by omega)
    have ff := Nat.dvd_factorial (by omega : 0 < p) (by omega : p ≤ q - 1)
    have hh := Nat.dvd_gcd hd ff
    rw [hg0, Nat.dvd_one] at hh
    omega
  · rename_i hl
    obtain ⟨hq,hg⟩ : q < 65536 ∧ q.gcd (Nat.factorial 255) = 1 := by rw [factorialValue]; exact of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro p hp hsq hd
    have hlt : q.sqrt < 256 := Nat.sqrt_lt.mpr (by omega)
    have ff := Nat.dvd_factorial (by omega : 0 < p) (by omega : p ≤ 255)
    have hh := Nat.dvd_gcd hd ff
    rw [hg,Nat.dvd_one] at hh
    omega

private def practicalValueWord (j : ℕ) : ℕ :=
  (if j < 5 then (if j < 2 then (if j < 1 then 0x4b023010007e03801b00d006403001680b0050027012008403c01b00a8050024010007803801800a004802000c0040018008002 else 0xd806903301900c606002f41700b005702a014a09c04d026412608c045022010e08003c01d40e4070034818c0c406002d014409c) else (if j < 3 then 0x1800be05e82ee1720b605ac2bc1590a8052828414009d84d026412c094848023a11108704142080fa07983a01ce0e607203801b8 else (if j < 4 then 0x28413809a04ce26012c092448023411888b844420d10207f83f01f00f787903c61dc0ea07403981cb0dc86e035a19e0cd065832a else 0x3841bd8de06cc35d1ae0d4069c33c1950c8063c30f1830bf45d02e51720b7c5b22d61650b005642ae1540a5c52828b1450a2050a))) else (if j < 8 then (if j < 6 then 0x4c426112b094c4a4249120c8f847423711948ac44121c10bc85242821010508204021fb0fc07da3e71e78f1876c3b01d40e88726 else (if j < 7 then 0x618309180cbfa5fa2f817b8bb85cd2e61710b645a32cb1650b225882bc15ccac05552aa1524a8052b29214409fc4fb27d13d49d8 else 0x7583a69d1ce7473839a9cb0e2e70e37c9ba8dc86db36a9b18d806bd35a1a78d2068134019eccf067232e1928c9063931b18c0c40)) else (if j < 9 then 0x8f747423411828c0457a2b11468a244121810b0852424210d06882840fa040ffc7ec3f49fa0fba7da3e81eccf427983c91ddced0 else (if j < 10 then 0xa5051d28e146aa2c50ba8413f89f64f5273d3869c04da26b935698c4bf25bd2d09604ad252d27c938490246d23091548a24191fa else 0x2eb9740b915c22df16e0b6d5af2d51692b3759b2c89638b0c5822b995c0add5642af9566aa054aaa494e2))))

private def practicalValue (i : ℕ) := (practicalValueWord (i/32) >>> (13*(i%32))) % 8192

private theorem practical_0 : Practical (practicalValue 0) := practicalOf (m:=2) (ds:=[2,1]) (by decide +kernel)
private theorem practical_1 : Practical (practicalValue 1) := practicalOf (m:=4) (ds:=[4,2,1]) (by decide +kernel)
private theorem practical_2 : Practical (practicalValue 2) := practicalOf (m:=6) (ds:=[6,3,2,1]) (by decide +kernel)
private theorem practical_3 : Practical (practicalValue 3) := practicalOf (m:=8) (ds:=[8,4,2,1]) (by decide +kernel)
private theorem practical_4 : Practical (practicalValue 4) := practicalOf (m:=12) (ds:=[12,6,4,3,2,1]) (by decide +kernel)
private theorem practical_5 : Practical (practicalValue 5) := practicalOf (m:=16) (ds:=[16,8,4,2,1]) (by decide +kernel)
private theorem practical_6 : Practical (practicalValue 6) := practicalOf (m:=18) (ds:=[18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_7 : Practical (practicalValue 7) := practicalOf (m:=20) (ds:=[20,10,5,4,2,1]) (by decide +kernel)
private theorem practical_8 : Practical (practicalValue 8) := practicalOf (m:=24) (ds:=[24,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_9 : Practical (practicalValue 9) := practicalOf (m:=28) (ds:=[28,14,7,4,2,1]) (by decide +kernel)
private theorem practical_10 : Practical (practicalValue 10) := practicalOf (m:=30) (ds:=[30,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_11 : Practical (practicalValue 11) := practicalOf (m:=32) (ds:=[32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_12 : Practical (practicalValue 12) := practicalOf (m:=36) (ds:=[36,18,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_13 : Practical (practicalValue 13) := practicalOf (m:=40) (ds:=[40,20,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_14 : Practical (practicalValue 14) := practicalOf (m:=42) (ds:=[42,21,14,7,6,3,2,1]) (by decide +kernel)
private theorem practical_15 : Practical (practicalValue 15) := practicalOf (m:=54) (ds:=[54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_16 : Practical (practicalValue 16) := practicalOf (m:=60) (ds:=[60,30,20,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_17 : Practical (practicalValue 17) := practicalOf (m:=66) (ds:=[66,33,22,11,6,3,2,1]) (by decide +kernel)
private theorem practical_18 : Practical (practicalValue 18) := practicalOf (m:=72) (ds:=[72,36,24,18,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_19 : Practical (practicalValue 19) := practicalOf (m:=78) (ds:=[78,39,26,13,6,3,2,1]) (by decide +kernel)
private theorem practical_20 : Practical (practicalValue 20) := practicalOf (m:=80) (ds:=[80,40,20,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_21 : Practical (practicalValue 21) := practicalOf (m:=88) (ds:=[88,44,22,11,8,4,2,1]) (by decide +kernel)
private theorem practical_22 : Practical (practicalValue 22) := practicalOf (m:=90) (ds:=[90,45,30,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_23 : Practical (practicalValue 23) := practicalOf (m:=96) (ds:=[96,48,32,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_24 : Practical (practicalValue 24) := practicalOf (m:=100) (ds:=[100,50,25,20,10,5,4,2,1]) (by decide +kernel)
private theorem practical_25 : Practical (practicalValue 25) := practicalOf (m:=104) (ds:=[104,52,26,13,8,4,2,1]) (by decide +kernel)
private theorem practical_26 : Practical (practicalValue 26) := practicalOf (m:=108) (ds:=[108,54,36,27,18,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_27 : Practical (practicalValue 27) := practicalOf (m:=112) (ds:=[112,56,28,16,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_28 : Practical (practicalValue 28) := practicalOf (m:=126) (ds:=[126,63,42,21,18,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_29 : Practical (practicalValue 29) := practicalOf (m:=128) (ds:=[128,64,32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_30 : Practical (practicalValue 30) := practicalOf (m:=140) (ds:=[140,70,35,28,20,14,10,7,5,4,2,1]) (by decide +kernel)
private theorem practical_31 : Practical (practicalValue 31) := practicalOf (m:=150) (ds:=[150,75,50,30,25,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_32 : Practical (practicalValue 32) := practicalOf (m:=156) (ds:=[156,78,52,39,26,13,12,6,4,3,2,1]) (by decide +kernel)
private theorem practical_33 : Practical (practicalValue 33) := practicalOf (m:=162) (ds:=[162,81,54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_34 : Practical (practicalValue 34) := practicalOf (m:=180) (ds:=[180,90,60,45,36,30,20,18,15,12,10,9,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_35 : Practical (practicalValue 35) := practicalOf (m:=192) (ds:=[192,96,64,48,32,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_36 : Practical (practicalValue 36) := practicalOf (m:=196) (ds:=[196,98,49,28,14,7,4,2,1]) (by decide +kernel)
private theorem practical_37 : Practical (practicalValue 37) := practicalOf (m:=198) (ds:=[198,99,66,33,22,18,11,9,6,3,2,1]) (by decide +kernel)
private theorem practical_38 : Practical (practicalValue 38) := practicalOf (m:=210) (ds:=[210,105,70,42,35,30,21,15,14,10,7,6,5,3,2,1]) (by decide +kernel)
private theorem practical_39 : Practical (practicalValue 39) := practicalOf (m:=224) (ds:=[224,112,56,32,28,16,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_40 : Practical (practicalValue 40) := practicalOf (m:=228) (ds:=[228,114,76,57,38,19,12,6,4,3,2,1]) (by decide +kernel)
private theorem practical_41 : Practical (practicalValue 41) := practicalOf (m:=234) (ds:=[234,117,78,39,26,18,13,9,6,3,2,1]) (by decide +kernel)
private theorem practical_42 : Practical (practicalValue 42) := practicalOf (m:=240) (ds:=[240,120,80,60,48,40,30,24,20,16,15,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_43 : Practical (practicalValue 43) := practicalOf (m:=256) (ds:=[256,128,64,32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_44 : Practical (practicalValue 44) := practicalOf (m:=270) (ds:=[270,135,90,54,45,30,27,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_45 : Practical (practicalValue 45) := practicalOf (m:=272) (ds:=[272,136,68,34,17,16,8,4,2,1]) (by decide +kernel)
private theorem practical_46 : Practical (practicalValue 46) := practicalOf (m:=276) (ds:=[276,138,92,69,46,23,12,6,4,3,2,1]) (by decide +kernel)
private theorem practical_47 : Practical (practicalValue 47) := practicalOf (m:=280) (ds:=[280,140,70,56,40,35,28,20,14,10,8,7,5,4,2,1]) (by decide +kernel)
private theorem practical_48 : Practical (practicalValue 48) := practicalOf (m:=294) (ds:=[294,147,98,49,42,21,14,7,6,3,2,1]) (by decide +kernel)
private theorem practical_49 : Practical (practicalValue 49) := practicalOf (m:=306) (ds:=[306,153,102,51,34,18,17,9,6,3,2,1]) (by decide +kernel)
private theorem practical_50 : Practical (practicalValue 50) := practicalOf (m:=308) (ds:=[308,154,77,44,28,22,14,11,7,4,2,1]) (by decide +kernel)
private theorem practical_51 : Practical (practicalValue 51) := practicalOf (m:=312) (ds:=[312,156,104,78,52,39,26,24,13,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_52 : Practical (practicalValue 52) := practicalOf (m:=330) (ds:=[330,165,110,66,55,33,30,22,15,11,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_53 : Practical (practicalValue 53) := practicalOf (m:=336) (ds:=[336,168,112,84,56,48,42,28,24,21,16,14,12,8,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_54 : Practical (practicalValue 54) := practicalOf (m:=348) (ds:=[348,174,116,87,58,29,12,6,4,3,2,1]) (by decide +kernel)
private theorem practical_55 : Practical (practicalValue 55) := practicalOf (m:=352) (ds:=[352,176,88,44,32,22,16,11,8,4,2,1]) (by decide +kernel)
private theorem practical_56 : Practical (practicalValue 56) := practicalOf (m:=368) (ds:=[368,184,92,46,23,16,8,4,2,1]) (by decide +kernel)
private theorem practical_57 : Practical (practicalValue 57) := practicalOf (m:=378) (ds:=[378,189,126,63,54,42,27,21,18,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_58 : Practical (practicalValue 58) := practicalOf (m:=384) (ds:=[384,192,128,96,64,48,32,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_59 : Practical (practicalValue 59) := practicalOf (m:=396) (ds:=[396,198,132,99,66,44,36,33,22,18,12,11,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_60 : Practical (practicalValue 60) := practicalOf (m:=400) (ds:=[400,200,100,80,50,40,25,20,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_61 : Practical (practicalValue 61) := practicalOf (m:=408) (ds:=[408,204,136,102,68,51,34,24,17,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_62 : Practical (practicalValue 62) := practicalOf (m:=420) (ds:=[420,210,140,105,84,70,60,42,35,30,28,21,20,15,14,12,10,7,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_63 : Practical (practicalValue 63) := practicalOf (m:=432) (ds:=[432,216,144,108,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_64 : Practical (practicalValue 64) := practicalOf (m:=440) (ds:=[440,220,110,88,55,44,40,22,20,11,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_65 : Practical (practicalValue 65) := practicalOf (m:=448) (ds:=[448,224,112,64,56,32,28,16,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_66 : Practical (practicalValue 66) := practicalOf (m:=456) (ds:=[456,228,152,114,76,57,38,24,19,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_67 : Practical (practicalValue 67) := practicalOf (m:=460) (ds:=[460,230,115,92,46,23,20,10,5,4,2,1]) (by decide +kernel)
private theorem practical_68 : Practical (practicalValue 68) := practicalOf (m:=462) (ds:=[462,231,154,77,66,42,33,22,21,14,11,7,6,3,2,1]) (by decide +kernel)
private theorem practical_69 : Practical (practicalValue 69) := practicalOf (m:=464) (ds:=[464,232,116,58,29,16,8,4,2,1]) (by decide +kernel)
private theorem practical_70 : Practical (practicalValue 70) := practicalOf (m:=486) (ds:=[486,243,162,81,54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_71 : Practical (practicalValue 71) := practicalOf (m:=500) (ds:=[500,250,125,100,50,25,20,10,5,4,2,1]) (by decide +kernel)
private theorem practical_72 : Practical (practicalValue 72) := practicalOf (m:=520) (ds:=[520,260,130,104,65,52,40,26,20,13,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_73 : Practical (practicalValue 73) := practicalOf (m:=522) (ds:=[522,261,174,87,58,29,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_74 : Practical (practicalValue 74) := practicalOf (m:=540) (ds:=[540,270,180,135,108,90,60,54,45,36,30,27,20,18,15,12,10,9,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_75 : Practical (practicalValue 75) := practicalOf (m:=546) (ds:=[546,273,182,91,78,42,39,26,21,14,13,7,6,3,2,1]) (by decide +kernel)
private theorem practical_76 : Practical (practicalValue 76) := practicalOf (m:=570) (ds:=[570,285,190,114,95,57,38,30,19,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_77 : Practical (practicalValue 77) := practicalOf (m:=576) (ds:=[576,288,192,144,96,72,64,48,36,32,24,18,16,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_78 : Practical (practicalValue 78) := practicalOf (m:=594) (ds:=[594,297,198,99,66,54,33,27,22,18,11,9,6,3,2,1]) (by decide +kernel)
private theorem practical_79 : Practical (practicalValue 79) := practicalOf (m:=600) (ds:=[600,300,200,150,120,100,75,60,50,40,30,25,24,20,15,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_80 : Practical (practicalValue 80) := practicalOf (m:=612) (ds:=[612,306,204,153,102,68,51,36,34,18,17,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_81 : Practical (practicalValue 81) := practicalOf (m:=616) (ds:=[616,308,154,88,77,56,44,28,22,14,11,8,7,4,2,1]) (by decide +kernel)
private theorem practical_82 : Practical (practicalValue 82) := practicalOf (m:=630) (ds:=[630,315,210,126,105,90,70,63,45,42,35,30,21,18,15,14,10,9,7,6,5,3,2,1]) (by decide +kernel)
private theorem practical_83 : Practical (practicalValue 83) := practicalOf (m:=640) (ds:=[640,320,160,128,80,64,40,32,20,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_84 : Practical (practicalValue 84) := practicalOf (m:=644) (ds:=[644,322,161,92,46,28,23,14,7,4,2,1]) (by decide +kernel)
private theorem practical_85 : Practical (practicalValue 85) := practicalOf (m:=660) (ds:=[660,330,220,165,132,110,66,60,55,44,33,30,22,20,15,12,11,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_86 : Practical (practicalValue 86) := practicalOf (m:=672) (ds:=[672,336,224,168,112,96,84,56,48,42,32,28,24,21,16,14,12,8,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_87 : Practical (practicalValue 87) := practicalOf (m:=690) (ds:=[690,345,230,138,115,69,46,30,23,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_88 : Practical (practicalValue 88) := practicalOf (m:=700) (ds:=[700,350,175,140,100,70,50,35,28,25,20,14,10,7,5,4,2,1]) (by decide +kernel)
private theorem practical_89 : Practical (practicalValue 89) := practicalOf (m:=726) (ds:=[726,363,242,121,66,33,22,11,6,3,2,1]) (by decide +kernel)
private theorem practical_90 : Practical (practicalValue 90) := practicalOf (m:=728) (ds:=[728,364,182,104,91,56,52,28,26,14,13,8,7,4,2,1]) (by decide +kernel)
private theorem practical_91 : Practical (practicalValue 91) := practicalOf (m:=740) (ds:=[740,370,185,148,74,37,20,10,5,4,2,1]) (by decide +kernel)
private theorem practical_92 : Practical (practicalValue 92) := practicalOf (m:=750) (ds:=[750,375,250,150,125,75,50,30,25,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_93 : Practical (practicalValue 93) := practicalOf (m:=756) (ds:=[756,378,252,189,126,108,84,63,54,42,36,28,27,21,18,14,12,9,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_94 : Practical (practicalValue 94) := practicalOf (m:=760) (ds:=[760,380,190,152,95,76,40,38,20,19,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_95 : Practical (practicalValue 95) := practicalOf (m:=768) (ds:=[768,384,256,192,128,96,64,48,32,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_96 : Practical (practicalValue 96) := practicalOf (m:=810) (ds:=[810,405,270,162,135,90,81,54,45,30,27,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_97 : Practical (practicalValue 97) := practicalOf (m:=812) (ds:=[812,406,203,116,58,29,28,14,7,4,2,1]) (by decide +kernel)
private theorem practical_98 : Practical (practicalValue 98) := practicalOf (m:=820) (ds:=[820,410,205,164,82,41,20,10,5,4,2,1]) (by decide +kernel)
private theorem practical_99 : Practical (practicalValue 99) := practicalOf (m:=828) (ds:=[828,414,276,207,138,92,69,46,36,23,18,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_100 : Practical (practicalValue 100) := practicalOf (m:=858) (ds:=[858,429,286,143,78,66,39,33,26,22,13,11,6,3,2,1]) (by decide +kernel)
private theorem practical_101 : Practical (practicalValue 101) := practicalOf (m:=880) (ds:=[880,440,220,176,110,88,80,55,44,40,22,20,16,11,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_102 : Practical (practicalValue 102) := practicalOf (m:=882) (ds:=[882,441,294,147,126,98,63,49,42,21,18,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_103 : Practical (practicalValue 103) := practicalOf (m:=918) (ds:=[918,459,306,153,102,54,51,34,27,18,17,9,6,3,2,1]) (by decide +kernel)
private theorem practical_104 : Practical (practicalValue 104) := practicalOf (m:=920) (ds:=[920,460,230,184,115,92,46,40,23,20,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_105 : Practical (practicalValue 105) := practicalOf (m:=928) (ds:=[928,464,232,116,58,32,29,16,8,4,2,1]) (by decide +kernel)
private theorem practical_106 : Practical (practicalValue 106) := practicalOf (m:=936) (ds:=[936,468,312,234,156,117,104,78,72,52,39,36,26,24,18,13,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_107 : Practical (practicalValue 107) := practicalOf (m:=952) (ds:=[952,476,238,136,119,68,56,34,28,17,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_108 : Practical (practicalValue 108) := practicalOf (m:=966) (ds:=[966,483,322,161,138,69,46,42,23,21,14,7,6,3,2,1]) (by decide +kernel)
private theorem practical_109 : Practical (practicalValue 109) := practicalOf (m:=968) (ds:=[968,484,242,121,88,44,22,11,8,4,2,1]) (by decide +kernel)
private theorem practical_110 : Practical (practicalValue 110) := practicalOf (m:=990) (ds:=[990,495,330,198,165,110,99,90,66,55,45,33,30,22,18,15,11,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_111 : Practical (practicalValue 111) := practicalOf (m:=992) (ds:=[992,496,248,124,62,32,31,16,8,4,2,1]) (by decide +kernel)
private theorem practical_112 : Practical (practicalValue 112) := practicalOf (m:=1008) (ds:=[1008,504,336,252,168,144,126,112,84,72,63,56,48,42,36,28,24,21,18,16,14,12,9,8,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_113 : Practical (practicalValue 113) := practicalOf (m:=1020) (ds:=[1020,510,340,255,204,170,102,85,68,60,51,34,30,20,17,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_114 : Practical (practicalValue 114) := practicalOf (m:=1032) (ds:=[1032,516,344,258,172,129,86,43,24,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_115 : Practical (practicalValue 115) := practicalOf (m:=1050) (ds:=[1050,525,350,210,175,150,105,75,70,50,42,35,30,25,21,15,14,10,7,6,5,3,2,1]) (by decide +kernel)
private theorem practical_116 : Practical (practicalValue 116) := practicalOf (m:=1092) (ds:=[1092,546,364,273,182,156,91,84,78,52,42,39,28,26,21,14,13,12,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_117 : Practical (practicalValue 117) := practicalOf (m:=1116) (ds:=[1116,558,372,279,186,124,93,62,36,31,18,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_118 : Practical (practicalValue 118) := practicalOf (m:=1122) (ds:=[1122,561,374,187,102,66,51,34,33,22,17,11,6,3,2,1]) (by decide +kernel)
private theorem practical_119 : Practical (practicalValue 119) := practicalOf (m:=1128) (ds:=[1128,564,376,282,188,141,94,47,24,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_120 : Practical (practicalValue 120) := practicalOf (m:=1152) (ds:=[1152,576,384,288,192,144,128,96,72,64,48,36,32,24,18,16,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_121 : Practical (practicalValue 121) := practicalOf (m:=1170) (ds:=[1170,585,390,234,195,130,117,90,78,65,45,39,30,26,18,15,13,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_122 : Practical (practicalValue 122) := practicalOf (m:=1200) (ds:=[1200,600,400,300,240,200,150,120,100,80,75,60,50,48,40,30,25,24,20,16,15,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_123 : Practical (practicalValue 123) := practicalOf (m:=1216) (ds:=[1216,608,304,152,76,64,38,32,19,16,8,4,2,1]) (by decide +kernel)
private theorem practical_124 : Practical (practicalValue 124) := practicalOf (m:=1230) (ds:=[1230,615,410,246,205,123,82,41,30,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_125 : Practical (practicalValue 125) := practicalOf (m:=1232) (ds:=[1232,616,308,176,154,112,88,77,56,44,28,22,16,14,11,8,7,4,2,1]) (by decide +kernel)
private theorem practical_126 : Practical (practicalValue 126) := practicalOf (m:=1248) (ds:=[1248,624,416,312,208,156,104,96,78,52,48,39,32,26,24,16,13,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_127 : Practical (practicalValue 127) := practicalOf (m:=1288) (ds:=[1288,644,322,184,161,92,56,46,28,23,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_128 : Practical (practicalValue 128) := practicalOf (m:=1290) (ds:=[1290,645,430,258,215,129,86,43,30,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_129 : Practical (practicalValue 129) := practicalOf (m:=1296) (ds:=[1296,648,432,324,216,162,144,108,81,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_130 : Practical (practicalValue 130) := practicalOf (m:=1300) (ds:=[1300,650,325,260,130,100,65,52,50,26,25,20,13,10,5,4,2,1]) (by decide +kernel)
private theorem practical_131 : Practical (practicalValue 131) := practicalOf (m:=1302) (ds:=[1302,651,434,217,186,93,62,42,31,21,14,7,6,3,2,1]) (by decide +kernel)
private theorem practical_132 : Practical (practicalValue 132) := practicalOf (m:=1320) (ds:=[1320,660,440,330,264,220,165,132,120,110,88,66,60,55,44,40,33,30,24,22,20,15,12,11,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_133 : Practical (practicalValue 133) := practicalOf (m:=1326) (ds:=[1326,663,442,221,102,78,51,39,34,26,17,13,6,3,2,1]) (by decide +kernel)
private theorem practical_134 : Practical (practicalValue 134) := practicalOf (m:=1360) (ds:=[1360,680,340,272,170,136,85,80,68,40,34,20,17,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_135 : Practical (practicalValue 135) := practicalOf (m:=1372) (ds:=[1372,686,343,196,98,49,28,14,7,4,2,1]) (by decide +kernel)
private theorem practical_136 : Practical (practicalValue 136) := practicalOf (m:=1380) (ds:=[1380,690,460,345,276,230,138,115,92,69,60,46,30,23,20,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_137 : Practical (practicalValue 137) := practicalOf (m:=1408) (ds:=[1408,704,352,176,128,88,64,44,32,22,16,11,8,4,2,1]) (by decide +kernel)
private theorem practical_138 : Practical (practicalValue 138) := practicalOf (m:=1428) (ds:=[1428,714,476,357,238,204,119,102,84,68,51,42,34,28,21,17,14,12,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_139 : Practical (practicalValue 139) := practicalOf (m:=1452) (ds:=[1452,726,484,363,242,132,121,66,44,33,22,12,11,6,4,3,2,1]) (by decide +kernel)
private theorem practical_140 : Practical (practicalValue 140) := practicalOf (m:=1458) (ds:=[1458,729,486,243,162,81,54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_141 : Practical (practicalValue 141) := practicalOf (m:=1470) (ds:=[1470,735,490,294,245,210,147,105,98,70,49,42,35,30,21,15,14,10,7,6,5,3,2,1]) (by decide +kernel)
private theorem practical_142 : Practical (practicalValue 142) := practicalOf (m:=1480) (ds:=[1480,740,370,296,185,148,74,40,37,20,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_143 : Practical (practicalValue 143) := practicalOf (m:=1482) (ds:=[1482,741,494,247,114,78,57,39,38,26,19,13,6,3,2,1]) (by decide +kernel)
private theorem practical_144 : Practical (practicalValue 144) := practicalOf (m:=1488) (ds:=[1488,744,496,372,248,186,124,93,62,48,31,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_145 : Practical (practicalValue 145) := practicalOf (m:=1530) (ds:=[1530,765,510,306,255,170,153,102,90,85,51,45,34,30,18,17,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_146 : Practical (practicalValue 146) := practicalOf (m:=1548) (ds:=[1548,774,516,387,258,172,129,86,43,36,18,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_147 : Practical (practicalValue 147) := practicalOf (m:=1566) (ds:=[1566,783,522,261,174,87,58,54,29,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_148 : Practical (practicalValue 148) := practicalOf (m:=1596) (ds:=[1596,798,532,399,266,228,133,114,84,76,57,42,38,28,21,19,14,12,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_149 : Practical (practicalValue 149) := practicalOf (m:=1600) (ds:=[1600,800,400,320,200,160,100,80,64,50,40,32,25,20,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_150 : Practical (practicalValue 150) := practicalOf (m:=1620) (ds:=[1620,810,540,405,324,270,180,162,135,108,90,81,60,54,45,36,30,27,20,18,15,12,10,9,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_151 : Practical (practicalValue 151) := practicalOf (m:=1656) (ds:=[1656,828,552,414,276,207,184,138,92,72,69,46,36,24,23,18,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_152 : Practical (practicalValue 152) := practicalOf (m:=1692) (ds:=[1692,846,564,423,282,188,141,94,47,36,18,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_153 : Practical (practicalValue 153) := practicalOf (m:=1696) (ds:=[1696,848,424,212,106,53,32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_154 : Practical (practicalValue 154) := practicalOf (m:=1720) (ds:=[1720,860,430,344,215,172,86,43,40,20,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_155 : Practical (practicalValue 155) := practicalOf (m:=1722) (ds:=[1722,861,574,287,246,123,82,42,41,21,14,7,6,3,2,1]) (by decide +kernel)
private theorem practical_156 : Practical (practicalValue 156) := practicalOf (m:=1740) (ds:=[1740,870,580,435,348,290,174,145,116,87,60,58,30,29,20,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_157 : Practical (practicalValue 157) := practicalOf (m:=1776) (ds:=[1776,888,592,444,296,222,148,111,74,48,37,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_158 : Practical (practicalValue 158) := practicalOf (m:=1782) (ds:=[1782,891,594,297,198,162,99,81,66,54,33,27,22,18,11,9,6,3,2,1]) (by decide +kernel)
private theorem practical_159 : Practical (practicalValue 159) := practicalOf (m:=1800) (ds:=[1800,900,600,450,360,300,225,200,180,150,120,100,90,75,72,60,50,45,40,36,30,25,24,20,18,15,12,10,9,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_160 : Practical (practicalValue 160) := practicalOf (m:=1830) (ds:=[1830,915,610,366,305,183,122,61,30,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_161 : Practical (practicalValue 161) := practicalOf (m:=1860) (ds:=[1860,930,620,465,372,310,186,155,124,93,62,60,31,30,20,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_162 : Practical (practicalValue 162) := practicalOf (m:=1872) (ds:=[1872,936,624,468,312,234,208,156,144,117,104,78,72,52,48,39,36,26,24,18,16,13,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_163 : Practical (practicalValue 163) := practicalOf (m:=1888) (ds:=[1888,944,472,236,118,59,32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_164 : Practical (practicalValue 164) := practicalOf (m:=1900) (ds:=[1900,950,475,380,190,100,95,76,50,38,25,20,19,10,5,4,2,1]) (by decide +kernel)
private theorem practical_165 : Practical (practicalValue 165) := practicalOf (m:=1932) (ds:=[1932,966,644,483,322,276,161,138,92,84,69,46,42,28,23,21,14,12,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_166 : Practical (practicalValue 166) := practicalOf (m:=1950) (ds:=[1950,975,650,390,325,195,150,130,78,75,65,50,39,30,26,25,15,13,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_167 : Practical (practicalValue 167) := practicalOf (m:=1998) (ds:=[1998,999,666,333,222,111,74,54,37,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_168 : Practical (practicalValue 168) := practicalOf (m:=2010) (ds:=[2010,1005,670,402,335,201,134,67,30,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_169 : Practical (practicalValue 169) := practicalOf (m:=2016) (ds:=[2016,1008,672,504,336,288,252,224,168,144,126,112,96,84,72,63,56,48,42,36,32,28,24,21,18,16,14,12,9,8,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_170 : Practical (practicalValue 170) := practicalOf (m:=2028) (ds:=[2028,1014,676,507,338,169,156,78,52,39,26,13,12,6,4,3,2,1]) (by decide +kernel)
private theorem practical_171 : Practical (practicalValue 171) := practicalOf (m:=2052) (ds:=[2052,1026,684,513,342,228,171,114,108,76,57,54,38,36,27,19,18,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_172 : Practical (practicalValue 172) := practicalOf (m:=2080) (ds:=[2080,1040,520,416,260,208,160,130,104,80,65,52,40,32,26,20,16,13,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_173 : Practical (practicalValue 173) := practicalOf (m:=2088) (ds:=[2088,1044,696,522,348,261,232,174,116,87,72,58,36,29,24,18,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_174 : Practical (practicalValue 174) := practicalOf (m:=2112) (ds:=[2112,1056,704,528,352,264,192,176,132,96,88,66,64,48,44,33,32,24,22,16,12,11,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_175 : Practical (practicalValue 175) := practicalOf (m:=2128) (ds:=[2128,1064,532,304,266,152,133,112,76,56,38,28,19,16,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_176 : Practical (practicalValue 176) := practicalOf (m:=2130) (ds:=[2130,1065,710,426,355,213,142,71,30,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_177 : Practical (practicalValue 177) := practicalOf (m:=2142) (ds:=[2142,1071,714,357,306,238,153,126,119,102,63,51,42,34,21,18,17,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_178 : Practical (practicalValue 178) := practicalOf (m:=2160) (ds:=[2160,1080,720,540,432,360,270,240,216,180,144,135,120,108,90,80,72,60,54,48,45,40,36,30,27,24,20,18,16,15,12,10,9,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_179 : Practical (practicalValue 179) := practicalOf (m:=2178) (ds:=[2178,1089,726,363,242,198,121,99,66,33,22,18,11,9,6,3,2,1]) (by decide +kernel)
private theorem practical_180 : Practical (practicalValue 180) := practicalOf (m:=2220) (ds:=[2220,1110,740,555,444,370,222,185,148,111,74,60,37,30,20,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_181 : Practical (practicalValue 181) := practicalOf (m:=2250) (ds:=[2250,1125,750,450,375,250,225,150,125,90,75,50,45,30,25,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_182 : Practical (practicalValue 182) := practicalOf (m:=2268) (ds:=[2268,1134,756,567,378,324,252,189,162,126,108,84,81,63,54,42,36,28,27,21,18,14,12,9,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_183 : Practical (practicalValue 183) := practicalOf (m:=2280) (ds:=[2280,1140,760,570,456,380,285,228,190,152,120,114,95,76,60,57,40,38,30,24,20,19,15,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_184 : Practical (practicalValue 184) := practicalOf (m:=2296) (ds:=[2296,1148,574,328,287,164,82,56,41,28,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_185 : Practical (practicalValue 185) := practicalOf (m:=2310) (ds:=[2310,1155,770,462,385,330,231,210,165,154,110,105,77,70,66,55,42,35,33,30,22,21,15,14,11,10,7,6,5,3,2,1]) (by decide +kernel)
private theorem practical_186 : Practical (practicalValue 186) := practicalOf (m:=2340) (ds:=[2340,1170,780,585,468,390,260,234,195,180,156,130,117,90,78,65,60,52,45,39,36,30,26,20,18,15,13,12,10,9,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_187 : Practical (practicalValue 187) := practicalOf (m:=2376) (ds:=[2376,1188,792,594,396,297,264,216,198,132,108,99,88,72,66,54,44,36,33,27,24,22,18,12,11,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_188 : Practical (practicalValue 188) := practicalOf (m:=2380) (ds:=[2380,1190,595,476,340,238,170,140,119,85,70,68,35,34,28,20,17,14,10,7,5,4,2,1]) (by decide +kernel)
private theorem practical_189 : Practical (practicalValue 189) := practicalOf (m:=2392) (ds:=[2392,1196,598,299,184,104,92,52,46,26,23,13,8,4,2,1]) (by decide +kernel)
private theorem practical_190 : Practical (practicalValue 190) := practicalOf (m:=2436) (ds:=[2436,1218,812,609,406,348,203,174,116,87,84,58,42,29,28,21,14,12,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_191 : Practical (practicalValue 191) := practicalOf (m:=2440) (ds:=[2440,1220,610,488,305,244,122,61,40,20,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_192 : Practical (practicalValue 192) := practicalOf (m:=2520) (ds:=[2520,1260,840,630,504,420,360,315,280,252,210,180,168,140,126,120,105,90,84,72,70,63,60,56,45,42,40,36,35,30,28,24,21,20,18,15,14,12,10,9,8,7,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_193 : Practical (practicalValue 193) := practicalOf (m:=2538) (ds:=[2538,1269,846,423,282,141,94,54,47,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_194 : Practical (practicalValue 194) := practicalOf (m:=2548) (ds:=[2548,1274,637,364,196,182,98,91,52,49,28,26,14,13,7,4,2,1]) (by decide +kernel)
private theorem practical_195 : Practical (practicalValue 195) := practicalOf (m:=2550) (ds:=[2550,1275,850,510,425,255,170,150,102,85,75,51,50,34,30,25,17,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_196 : Practical (practicalValue 196) := practicalOf (m:=2556) (ds:=[2556,1278,852,639,426,284,213,142,71,36,18,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_197 : Practical (practicalValue 197) := practicalOf (m:=2592) (ds:=[2592,1296,864,648,432,324,288,216,162,144,108,96,81,72,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_198 : Practical (practicalValue 198) := practicalOf (m:=2632) (ds:=[2632,1316,658,376,329,188,94,56,47,28,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_199 : Practical (practicalValue 199) := practicalOf (m:=2646) (ds:=[2646,1323,882,441,378,294,189,147,126,98,63,54,49,42,27,21,18,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_200 : Practical (practicalValue 200) := practicalOf (m:=2688) (ds:=[2688,1344,896,672,448,384,336,224,192,168,128,112,96,84,64,56,48,42,32,28,24,21,16,14,12,8,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_201 : Practical (practicalValue 201) := practicalOf (m:=2706) (ds:=[2706,1353,902,451,246,123,82,66,41,33,22,11,6,3,2,1]) (by decide +kernel)
private theorem practical_202 : Practical (practicalValue 202) := practicalOf (m:=2728) (ds:=[2728,1364,682,341,248,124,88,62,44,31,22,11,8,4,2,1]) (by decide +kernel)
private theorem practical_203 : Practical (practicalValue 203) := practicalOf (m:=2730) (ds:=[2730,1365,910,546,455,390,273,210,195,182,130,105,91,78,70,65,42,39,35,30,26,21,15,14,13,10,7,6,5,3,2,1]) (by decide +kernel)
private theorem practical_204 : Practical (practicalValue 204) := practicalOf (m:=2752) (ds:=[2752,1376,688,344,172,86,64,43,32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_205 : Practical (practicalValue 205) := practicalOf (m:=2790) (ds:=[2790,1395,930,558,465,310,279,186,155,93,90,62,45,31,30,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_206 : Practical (practicalValue 206) := practicalOf (m:=2800) (ds:=[2800,1400,700,560,400,350,280,200,175,140,112,100,80,70,56,50,40,35,28,25,20,16,14,10,8,7,5,4,2,1]) (by decide +kernel)
private theorem practical_207 : Practical (practicalValue 207) := practicalOf (m:=2832) (ds:=[2832,1416,944,708,472,354,236,177,118,59,48,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_208 : Practical (practicalValue 208) := practicalOf (m:=2850) (ds:=[2850,1425,950,570,475,285,190,150,114,95,75,57,50,38,30,25,19,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_209 : Practical (practicalValue 209) := practicalOf (m:=2856) (ds:=[2856,1428,952,714,476,408,357,238,204,168,136,119,102,84,68,56,51,42,34,28,24,21,17,14,12,8,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_210 : Practical (practicalValue 210) := practicalOf (m:=2860) (ds:=[2860,1430,715,572,286,260,220,143,130,110,65,55,52,44,26,22,20,13,11,10,5,4,2,1]) (by decide +kernel)
private theorem practical_211 : Practical (practicalValue 211) := practicalOf (m:=2886) (ds:=[2886,1443,962,481,222,111,78,74,39,37,26,13,6,3,2,1]) (by decide +kernel)
private theorem practical_212 : Practical (practicalValue 212) := practicalOf (m:=2916) (ds:=[2916,1458,972,729,486,324,243,162,108,81,54,36,27,18,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_213 : Practical (practicalValue 213) := practicalOf (m:=2952) (ds:=[2952,1476,984,738,492,369,328,246,164,123,82,72,41,36,24,18,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_214 : Practical (practicalValue 214) := practicalOf (m:=2968) (ds:=[2968,1484,742,424,371,212,106,56,53,28,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_215 : Practical (practicalValue 215) := practicalOf (m:=2970) (ds:=[2970,1485,990,594,495,330,297,270,198,165,135,110,99,90,66,55,54,45,33,30,27,22,18,15,11,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_216 : Practical (practicalValue 216) := practicalOf (m:=3000) (ds:=[3000,1500,1000,750,600,500,375,300,250,200,150,125,120,100,75,60,50,40,30,25,24,20,15,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_217 : Practical (practicalValue 217) := practicalOf (m:=3036) (ds:=[3036,1518,1012,759,506,276,253,138,132,92,69,66,46,44,33,23,22,12,11,6,4,3,2,1]) (by decide +kernel)
private theorem practical_218 : Practical (practicalValue 218) := practicalOf (m:=3040) (ds:=[3040,1520,760,608,380,304,190,160,152,95,80,76,40,38,32,20,19,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_219 : Practical (practicalValue 219) := practicalOf (m:=3060) (ds:=[3060,1530,1020,765,612,510,340,306,255,204,180,170,153,102,90,85,68,60,51,45,36,34,30,20,18,17,15,12,10,9,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_220 : Practical (practicalValue 220) := practicalOf (m:=3066) (ds:=[3066,1533,1022,511,438,219,146,73,42,21,14,7,6,3,2,1]) (by decide +kernel)
private theorem practical_221 : Practical (practicalValue 221) := practicalOf (m:=3078) (ds:=[3078,1539,1026,513,342,171,162,114,81,57,54,38,27,19,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_222 : Practical (practicalValue 222) := practicalOf (m:=3108) (ds:=[3108,1554,1036,777,518,444,259,222,148,111,84,74,42,37,28,21,14,12,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_223 : Practical (practicalValue 223) := practicalOf (m:=3120) (ds:=[3120,1560,1040,780,624,520,390,312,260,240,208,195,156,130,120,104,80,78,65,60,52,48,40,39,30,26,24,20,16,15,13,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_224 : Practical (practicalValue 224) := practicalOf (m:=3136) (ds:=[3136,1568,784,448,392,224,196,112,98,64,56,49,32,28,16,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_225 : Practical (practicalValue 225) := practicalOf (m:=3168) (ds:=[3168,1584,1056,792,528,396,352,288,264,198,176,144,132,99,96,88,72,66,48,44,36,33,32,24,22,18,16,12,11,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_226 : Practical (practicalValue 226) := practicalOf (m:=3180) (ds:=[3180,1590,1060,795,636,530,318,265,212,159,106,60,53,30,20,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_227 : Practical (practicalValue 227) := practicalOf (m:=3186) (ds:=[3186,1593,1062,531,354,177,118,59,54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_228 : Practical (practicalValue 228) := practicalOf (m:=3216) (ds:=[3216,1608,1072,804,536,402,268,201,134,67,48,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_229 : Practical (practicalValue 229) := practicalOf (m:=3220) (ds:=[3220,1610,805,644,460,322,230,161,140,115,92,70,46,35,28,23,20,14,10,7,5,4,2,1]) (by decide +kernel)
private theorem practical_230 : Practical (practicalValue 230) := practicalOf (m:=3256) (ds:=[3256,1628,814,407,296,148,88,74,44,37,22,11,8,4,2,1]) (by decide +kernel)
private theorem practical_231 : Practical (practicalValue 231) := practicalOf (m:=3300) (ds:=[3300,1650,1100,825,660,550,330,300,275,220,165,150,132,110,100,75,66,60,55,50,44,33,30,25,22,20,15,12,11,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_232 : Practical (practicalValue 232) := practicalOf (m:=3312) (ds:=[3312,1656,1104,828,552,414,368,276,207,184,144,138,92,72,69,48,46,36,24,23,18,16,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_233 : Practical (practicalValue 233) := practicalOf (m:=3318) (ds:=[3318,1659,1106,553,474,237,158,79,42,21,14,7,6,3,2,1]) (by decide +kernel)
private theorem practical_234 : Practical (practicalValue 234) := practicalOf (m:=3328) (ds:=[3328,1664,832,416,256,208,128,104,64,52,32,26,16,13,8,4,2,1]) (by decide +kernel)
private theorem practical_235 : Practical (practicalValue 235) := practicalOf (m:=3330) (ds:=[3330,1665,1110,666,555,370,333,222,185,111,90,74,45,37,30,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_236 : Practical (practicalValue 236) := practicalOf (m:=3360) (ds:=[3360,1680,1120,840,672,560,480,420,336,280,240,224,210,168,160,140,120,112,105,96,84,80,70,60,56,48,42,40,35,32,30,28,24,21,20,16,15,14,12,10,8,7,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_237 : Practical (practicalValue 237) := practicalOf (m:=3388) (ds:=[3388,1694,847,484,308,242,154,121,77,44,28,22,14,11,7,4,2,1]) (by decide +kernel)
private theorem practical_238 : Practical (practicalValue 238) := practicalOf (m:=3432) (ds:=[3432,1716,1144,858,572,429,312,286,264,156,143,132,104,88,78,66,52,44,39,33,26,24,22,13,12,11,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_239 : Practical (practicalValue 239) := practicalOf (m:=3450) (ds:=[3450,1725,1150,690,575,345,230,150,138,115,75,69,50,46,30,25,23,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_240 : Practical (practicalValue 240) := practicalOf (m:=3456) (ds:=[3456,1728,1152,864,576,432,384,288,216,192,144,128,108,96,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_241 : Practical (practicalValue 241) := practicalOf (m:=3468) (ds:=[3468,1734,1156,867,578,289,204,102,68,51,34,17,12,6,4,3,2,1]) (by decide +kernel)
private theorem practical_242 : Practical (practicalValue 242) := practicalOf (m:=3498) (ds:=[3498,1749,1166,583,318,159,106,66,53,33,22,11,6,3,2,1]) (by decide +kernel)
private theorem practical_243 : Practical (practicalValue 243) := practicalOf (m:=3510) (ds:=[3510,1755,1170,702,585,390,351,270,234,195,135,130,117,90,78,65,54,45,39,30,27,26,18,15,13,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_244 : Practical (practicalValue 244) := practicalOf (m:=3528) (ds:=[3528,1764,1176,882,588,504,441,392,294,252,196,168,147,126,98,84,72,63,56,49,42,36,28,24,21,18,14,12,9,8,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_245 : Practical (practicalValue 245) := practicalOf (m:=3540) (ds:=[3540,1770,1180,885,708,590,354,295,236,177,118,60,59,30,20,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_246 : Practical (practicalValue 246) := practicalOf (m:=3570) (ds:=[3570,1785,1190,714,595,510,357,255,238,210,170,119,105,102,85,70,51,42,35,34,30,21,17,15,14,10,7,6,5,3,2,1]) (by decide +kernel)
private theorem practical_247 : Practical (practicalValue 247) := practicalOf (m:=3612) (ds:=[3612,1806,1204,903,602,516,301,258,172,129,86,84,43,42,28,21,14,12,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_248 : Practical (practicalValue 248) := practicalOf (m:=3630) (ds:=[3630,1815,1210,726,605,363,330,242,165,121,110,66,55,33,30,22,15,11,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_249 : Practical (practicalValue 249) := practicalOf (m:=3672) (ds:=[3672,1836,1224,918,612,459,408,306,216,204,153,136,108,102,72,68,54,51,36,34,27,24,18,17,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_250 : Practical (practicalValue 250) := practicalOf (m:=3690) (ds:=[3690,1845,1230,738,615,410,369,246,205,123,90,82,45,41,30,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_251 : Practical (practicalValue 251) := practicalOf (m:=3696) (ds:=[3696,1848,1232,924,616,528,462,336,308,264,231,176,168,154,132,112,88,84,77,66,56,48,44,42,33,28,24,22,21,16,14,12,11,8,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_252 : Practical (practicalValue 252) := practicalOf (m:=3700) (ds:=[3700,1850,925,740,370,185,148,100,74,50,37,25,20,10,5,4,2,1]) (by decide +kernel)
private theorem practical_253 : Practical (practicalValue 253) := practicalOf (m:=3726) (ds:=[3726,1863,1242,621,414,207,162,138,81,69,54,46,27,23,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_254 : Practical (practicalValue 254) := practicalOf (m:=3738) (ds:=[3738,1869,1246,623,534,267,178,89,42,21,14,7,6,3,2,1]) (by decide +kernel)
private theorem practical_255 : Practical (practicalValue 255) := practicalOf (m:=3760) (ds:=[3760,1880,940,752,470,376,235,188,94,80,47,40,20,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_256 : Practical (practicalValue 256) := practicalOf (m:=3792) (ds:=[3792,1896,1264,948,632,474,316,237,158,79,48,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_257 : Practical (practicalValue 257) := practicalOf (m:=3822) (ds:=[3822,1911,1274,637,546,294,273,182,147,98,91,78,49,42,39,26,21,14,13,7,6,3,2,1]) (by decide +kernel)
private theorem practical_258 : Practical (practicalValue 258) := practicalOf (m:=3876) (ds:=[3876,1938,1292,969,646,323,228,204,114,102,76,68,57,51,38,34,19,17,12,6,4,3,2,1]) (by decide +kernel)
private theorem practical_259 : Practical (practicalValue 259) := practicalOf (m:=3888) (ds:=[3888,1944,1296,972,648,486,432,324,243,216,162,144,108,81,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_260 : Practical (practicalValue 260) := practicalOf (m:=3906) (ds:=[3906,1953,1302,651,558,434,279,217,186,126,93,63,62,42,31,21,18,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_261 : Practical (practicalValue 261) := practicalOf (m:=3942) (ds:=[3942,1971,1314,657,438,219,146,73,54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_262 : Practical (practicalValue 262) := practicalOf (m:=4000) (ds:=[4000,2000,1000,800,500,400,250,200,160,125,100,80,50,40,32,25,20,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_263 : Practical (practicalValue 263) := practicalOf (m:=4020) (ds:=[4020,2010,1340,1005,804,670,402,335,268,201,134,67,60,30,20,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_264 : Practical (practicalValue 264) := practicalOf (m:=4026) (ds:=[4026,2013,1342,671,366,183,122,66,61,33,22,11,6,3,2,1]) (by decide +kernel)
private theorem practical_265 : Practical (practicalValue 265) := practicalOf (m:=4048) (ds:=[4048,2024,1012,506,368,253,184,176,92,88,46,44,23,22,16,11,8,4,2,1]) (by decide +kernel)
private theorem practical_266 : Practical (practicalValue 266) := practicalOf (m:=4050) (ds:=[4050,2025,1350,810,675,450,405,270,225,162,150,135,90,81,75,54,50,45,30,27,25,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_267 : Practical (practicalValue 267) := practicalOf (m:=4056) (ds:=[4056,2028,1352,1014,676,507,338,312,169,156,104,78,52,39,26,24,13,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_268 : Practical (practicalValue 268) := practicalOf (m:=4092) (ds:=[4092,2046,1364,1023,682,372,341,186,132,124,93,66,62,44,33,31,22,12,11,6,4,3,2,1]) (by decide +kernel)
private theorem practical_269 : Practical (practicalValue 269) := practicalOf (m:=4128) (ds:=[4128,2064,1376,1032,688,516,344,258,172,129,96,86,48,43,32,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_270 : Practical (practicalValue 270) := practicalOf (m:=4158) (ds:=[4158,2079,1386,693,594,462,378,297,231,198,189,154,126,99,77,66,63,54,42,33,27,22,21,18,14,11,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_271 : Practical (practicalValue 271) := practicalOf (m:=4176) (ds:=[4176,2088,1392,1044,696,522,464,348,261,232,174,144,116,87,72,58,48,36,29,24,18,16,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_272 : Practical (practicalValue 272) := practicalOf (m:=4200) (ds:=[4200,2100,1400,1050,840,700,600,525,420,350,300,280,210,200,175,168,150,140,120,105,100,84,75,70,60,56,50,42,40,35,30,28,25,24,21,20,15,14,12,10,8,7,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_273 : Practical (practicalValue 273) := practicalOf (m:=4230) (ds:=[4230,2115,1410,846,705,470,423,282,235,141,94,90,47,45,30,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_274 : Practical (practicalValue 274) := practicalOf (m:=4240) (ds:=[4240,2120,1060,848,530,424,265,212,106,80,53,40,20,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_275 : Practical (practicalValue 275) := practicalOf (m:=4260) (ds:=[4260,2130,1420,1065,852,710,426,355,284,213,142,71,60,30,20,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_276 : Practical (practicalValue 276) := practicalOf (m:=4272) (ds:=[4272,2136,1424,1068,712,534,356,267,178,89,48,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_277 : Practical (practicalValue 277) := practicalOf (m:=4288) (ds:=[4288,2144,1072,536,268,134,67,64,32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_278 : Practical (practicalValue 278) := practicalOf (m:=4356) (ds:=[4356,2178,1452,1089,726,484,396,363,242,198,132,121,99,66,44,36,33,22,18,12,11,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_279 : Practical (practicalValue 279) := practicalOf (m:=4420) (ds:=[4420,2210,1105,884,442,340,260,221,170,130,85,68,65,52,34,26,20,17,13,10,5,4,2,1]) (by decide +kernel)
private theorem practical_280 : Practical (practicalValue 280) := practicalOf (m:=4422) (ds:=[4422,2211,1474,737,402,201,134,67,66,33,22,11,6,3,2,1]) (by decide +kernel)
private theorem practical_281 : Practical (practicalValue 281) := practicalOf (m:=4440) (ds:=[4440,2220,1480,1110,888,740,555,444,370,296,222,185,148,120,111,74,60,40,37,30,24,20,15,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_282 : Practical (practicalValue 282) := practicalOf (m:=4446) (ds:=[4446,2223,1482,741,494,342,247,234,171,117,114,78,57,39,38,26,19,18,13,9,6,3,2,1]) (by decide +kernel)
private theorem practical_283 : Practical (practicalValue 283) := practicalOf (m:=4480) (ds:=[4480,2240,1120,896,640,560,448,320,280,224,160,140,128,112,80,70,64,56,40,35,32,28,20,16,14,10,8,7,5,4,2,1]) (by decide +kernel)
private theorem practical_284 : Practical (practicalValue 284) := practicalOf (m:=4482) (ds:=[4482,2241,1494,747,498,249,166,83,54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_285 : Practical (practicalValue 285) := practicalOf (m:=4512) (ds:=[4512,2256,1504,1128,752,564,376,282,188,141,96,94,48,47,32,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_286 : Practical (practicalValue 286) := practicalOf (m:=4560) (ds:=[4560,2280,1520,1140,912,760,570,456,380,304,285,240,228,190,152,120,114,95,80,76,60,57,48,40,38,30,24,20,19,16,15,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_287 : Practical (practicalValue 287) := practicalOf (m:=4590) (ds:=[4590,2295,1530,918,765,510,459,306,270,255,170,153,135,102,90,85,54,51,45,34,30,27,18,17,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_288 : Practical (practicalValue 288) := practicalOf (m:=4602) (ds:=[4602,2301,1534,767,354,177,118,78,59,39,26,13,6,3,2,1]) (by decide +kernel)
private theorem practical_289 : Practical (practicalValue 289) := practicalOf (m:=4620) (ds:=[4620,2310,1540,1155,924,770,660,462,420,385,330,308,231,220,210,165,154,140,132,110,105,84,77,70,66,60,55,44,42,35,33,30,28,22,21,20,15,14,12,11,10,7,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_290 : Practical (practicalValue 290) := practicalOf (m:=4648) (ds:=[4648,2324,1162,664,581,332,166,83,56,28,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_291 : Practical (practicalValue 291) := practicalOf (m:=4650) (ds:=[4650,2325,1550,930,775,465,310,186,155,150,93,75,62,50,31,30,25,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_292 : Practical (practicalValue 292) := practicalOf (m:=4656) (ds:=[4656,2328,1552,1164,776,582,388,291,194,97,48,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_293 : Practical (practicalValue 293) := practicalOf (m:=4662) (ds:=[4662,2331,1554,777,666,518,333,259,222,126,111,74,63,42,37,21,18,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_294 : Practical (practicalValue 294) := practicalOf (m:=4672) (ds:=[4672,2336,1168,584,292,146,73,64,32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_295 : Practical (practicalValue 295) := practicalOf (m:=4720) (ds:=[4720,2360,1180,944,590,472,295,236,118,80,59,40,20,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_296 : Practical (practicalValue 296) := practicalOf (m:=4732) (ds:=[4732,2366,1183,676,364,338,182,169,91,52,28,26,14,13,7,4,2,1]) (by decide +kernel)
private theorem practical_297 : Practical (practicalValue 297) := practicalOf (m:=4758) (ds:=[4758,2379,1586,793,366,183,122,78,61,39,26,13,6,3,2,1]) (by decide +kernel)
private theorem practical_298 : Practical (practicalValue 298) := practicalOf (m:=4788) (ds:=[4788,2394,1596,1197,798,684,532,399,342,266,252,228,171,133,126,114,84,76,63,57,42,38,36,28,21,19,18,14,12,9,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_299 : Practical (practicalValue 299) := practicalOf (m:=4800) (ds:=[4800,2400,1600,1200,960,800,600,480,400,320,300,240,200,192,160,150,120,100,96,80,75,64,60,50,48,40,32,30,25,24,20,16,15,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_300 : Practical (practicalValue 300) := practicalOf (m:=4816) (ds:=[4816,2408,1204,688,602,344,301,172,112,86,56,43,28,16,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_301 : Practical (practicalValue 301) := practicalOf (m:=4830) (ds:=[4830,2415,1610,966,805,690,483,345,322,230,210,161,138,115,105,70,69,46,42,35,30,23,21,15,14,10,7,6,5,3,2,1]) (by decide +kernel)
private theorem practical_302 : Practical (practicalValue 302) := practicalOf (m:=4860) (ds:=[4860,2430,1620,1215,972,810,540,486,405,324,270,243,180,162,135,108,90,81,60,54,45,36,30,27,20,18,15,12,10,9,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_303 : Practical (practicalValue 303) := practicalOf (m:=4888) (ds:=[4888,2444,1222,611,376,188,104,94,52,47,26,13,8,4,2,1]) (by decide +kernel)
private theorem practical_304 : Practical (practicalValue 304) := practicalOf (m:=4950) (ds:=[4950,2475,1650,990,825,550,495,450,330,275,225,198,165,150,110,99,90,75,66,55,50,45,33,30,25,22,18,15,11,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_305 : Practical (practicalValue 305) := practicalOf (m:=4956) (ds:=[4956,2478,1652,1239,826,708,413,354,236,177,118,84,59,42,28,21,14,12,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_306 : Practical (practicalValue 306) := practicalOf (m:=4968) (ds:=[4968,2484,1656,1242,828,621,552,414,276,216,207,184,138,108,92,72,69,54,46,36,27,24,23,18,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_307 : Practical (practicalValue 307) := practicalOf (m:=4992) (ds:=[4992,2496,1664,1248,832,624,416,384,312,208,192,156,128,104,96,78,64,52,48,39,32,26,24,16,13,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_308 : Practical (practicalValue 308) := practicalOf (m:=4998) (ds:=[4998,2499,1666,833,714,357,294,238,147,119,102,98,51,49,42,34,21,17,14,7,6,3,2,1]) (by decide +kernel)
private theorem practical_309 : Practical (practicalValue 309) := practicalOf (m:=5022) (ds:=[5022,2511,1674,837,558,279,186,162,93,81,62,54,31,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_310 : Practical (practicalValue 310) := practicalOf (m:=5076) (ds:=[5076,2538,1692,1269,846,564,423,282,188,141,108,94,54,47,36,27,18,12,9,6,4,3,2,1]) (by decide +kernel)
private theorem practical_311 : Practical (practicalValue 311) := practicalOf (m:=5100) (ds:=[5100,2550,1700,1275,1020,850,510,425,340,300,255,204,170,150,102,100,85,75,68,60,51,50,34,30,25,20,17,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_312 : Practical (practicalValue 312) := practicalOf (m:=5112) (ds:=[5112,2556,1704,1278,852,639,568,426,284,213,142,72,71,36,24,18,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_313 : Practical (practicalValue 313) := practicalOf (m:=5152) (ds:=[5152,2576,1288,736,644,368,322,224,184,161,112,92,56,46,32,28,23,16,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_314 : Practical (practicalValue 314) := practicalOf (m:=5166) (ds:=[5166,2583,1722,861,738,574,369,287,246,126,123,82,63,42,41,21,18,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_315 : Practical (practicalValue 315) := practicalOf (m:=5208) (ds:=[5208,2604,1736,1302,868,744,651,434,372,248,217,186,168,124,93,84,62,56,42,31,28,24,21,14,12,8,7,6,4,3,2,1]) (by decide +kernel)
private theorem practical_316 : Practical (practicalValue 316) := practicalOf (m:=5226) (ds:=[5226,2613,1742,871,402,201,134,78,67,39,26,13,6,3,2,1]) (by decide +kernel)
private theorem practical_317 : Practical (practicalValue 317) := practicalOf (m:=5232) (ds:=[5232,2616,1744,1308,872,654,436,327,218,109,48,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_318 : Practical (practicalValue 318) := practicalOf (m:=5236) (ds:=[5236,2618,1309,748,476,374,308,238,187,154,119,77,68,44,34,28,22,17,14,11,7,4,2,1]) (by decide +kernel)
private theorem practical_319 : Practical (practicalValue 319) := practicalOf (m:=5280) (ds:=[5280,2640,1760,1320,1056,880,660,528,480,440,352,330,264,240,220,176,165,160,132,120,110,96,88,80,66,60,55,48,44,40,33,32,30,24,22,20,16,15,12,11,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_320 : Practical (practicalValue 320) := practicalOf (m:=5346) (ds:=[5346,2673,1782,891,594,486,297,243,198,162,99,81,66,54,33,27,22,18,11,9,6,3,2,1]) (by decide +kernel)
private theorem practical_321 : Practical (practicalValue 321) := practicalOf (m:=5412) (ds:=[5412,2706,1804,1353,902,492,451,246,164,132,123,82,66,44,41,33,22,12,11,6,4,3,2,1]) (by decide +kernel)
private theorem practical_322 : Practical (practicalValue 322) := practicalOf (m:=5418) (ds:=[5418,2709,1806,903,774,602,387,301,258,129,126,86,63,43,42,21,18,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_323 : Practical (practicalValue 323) := practicalOf (m:=5440) (ds:=[5440,2720,1360,1088,680,544,340,320,272,170,160,136,85,80,68,64,40,34,32,20,17,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_324 : Practical (practicalValue 324) := practicalOf (m:=5478) (ds:=[5478,2739,1826,913,498,249,166,83,66,33,22,11,6,3,2,1]) (by decide +kernel)
private theorem practical_325 : Practical (practicalValue 325) := practicalOf (m:=5500) (ds:=[5500,2750,1375,1100,550,500,275,250,220,125,110,100,55,50,44,25,22,20,11,10,5,4,2,1]) (by decide +kernel)
private theorem practical_326 : Practical (practicalValue 326) := practicalOf (m:=5520) (ds:=[5520,2760,1840,1380,1104,920,690,552,460,368,345,276,240,230,184,138,120,115,92,80,69,60,48,46,40,30,24,23,20,16,15,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_327 : Practical (practicalValue 327) := practicalOf (m:=5562) (ds:=[5562,2781,1854,927,618,309,206,103,54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_328 : Practical (practicalValue 328) := practicalOf (m:=5568) (ds:=[5568,2784,1856,1392,928,696,464,348,232,192,174,116,96,87,64,58,48,32,29,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_329 : Practical (practicalValue 329) := practicalOf (m:=5580) (ds:=[5580,2790,1860,1395,1116,930,620,558,465,372,310,279,186,180,155,124,93,90,62,60,45,36,31,30,20,18,15,12,10,9,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_330 : Practical (practicalValue 330) := practicalOf (m:=5640) (ds:=[5640,2820,1880,1410,1128,940,705,564,470,376,282,235,188,141,120,94,60,47,40,30,24,20,15,12,10,8,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_331 : Practical (practicalValue 331) := practicalOf (m:=5656) (ds:=[5656,2828,1414,808,707,404,202,101,56,28,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_332 : Practical (practicalValue 332) := practicalOf (m:=5688) (ds:=[5688,2844,1896,1422,948,711,632,474,316,237,158,79,72,36,24,18,12,9,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_333 : Practical (practicalValue 333) := practicalOf (m:=5700) (ds:=[5700,2850,1900,1425,1140,950,570,475,380,300,285,228,190,150,114,100,95,76,75,60,57,50,38,30,25,20,19,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_334 : Practical (practicalValue 334) := practicalOf (m:=5740) (ds:=[5740,2870,1435,1148,820,574,410,287,205,164,140,82,70,41,35,28,20,14,10,7,5,4,2,1]) (by decide +kernel)
private theorem practical_335 : Practical (practicalValue 335) := practicalOf (m:=5742) (ds:=[5742,2871,1914,957,638,522,319,261,198,174,99,87,66,58,33,29,22,18,11,9,6,3,2,1]) (by decide +kernel)
private theorem practical_336 : Practical (practicalValue 336) := practicalOf (m:=5778) (ds:=[5778,2889,1926,963,642,321,214,107,54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_337 : Practical (practicalValue 337) := practicalOf (m:=5800) (ds:=[5800,2900,1450,1160,725,580,290,232,200,145,116,100,58,50,40,29,25,20,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_338 : Practical (practicalValue 338) := practicalOf (m:=5820) (ds:=[5820,2910,1940,1455,1164,970,582,485,388,291,194,97,60,30,20,15,12,10,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_339 : Practical (practicalValue 339) := practicalOf (m:=5850) (ds:=[5850,2925,1950,1170,975,650,585,450,390,325,234,225,195,150,130,117,90,78,75,65,50,45,39,30,26,25,18,15,13,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_340 : Practical (practicalValue 340) := practicalOf (m:=5856) (ds:=[5856,2928,1952,1464,976,732,488,366,244,183,122,96,61,48,32,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_341 : Practical (practicalValue 341) := practicalOf (m:=5880) (ds:=[5880,2940,1960,1470,1176,980,840,735,588,490,420,392,294,280,245,210,196,168,147,140,120,105,98,84,70,60,56,49,42,40,35,30,28,24,21,20,15,14,12,10,8,7,6,5,4,3,2,1]) (by decide +kernel)
private theorem practical_342 : Practical (practicalValue 342) := practicalOf (m:=5896) (ds:=[5896,2948,1474,737,536,268,134,88,67,44,22,11,8,4,2,1]) (by decide +kernel)
private theorem practical_343 : Practical (practicalValue 343) := practicalOf (m:=5922) (ds:=[5922,2961,1974,987,846,658,423,329,282,141,126,94,63,47,42,21,18,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_344 : Practical (practicalValue 344) := practicalOf (m:=5952) (ds:=[5952,2976,1984,1488,992,744,496,372,248,192,186,124,96,93,64,62,48,32,31,24,16,12,8,6,4,3,2,1]) (by decide +kernel)
private theorem practical_345 : Practical (practicalValue 345) := practicalOf (m:=5980) (ds:=[5980,2990,1495,1196,598,460,299,260,230,130,115,92,65,52,46,26,23,20,13,10,5,4,2,1]) (by decide +kernel)

private theorem practicalAt (j : Fin 346) : Practical (practicalValue j.val) := by
  fin_cases j
  · exact practical_0
  · exact practical_1
  · exact practical_2
  · exact practical_3
  · exact practical_4
  · exact practical_5
  · exact practical_6
  · exact practical_7
  · exact practical_8
  · exact practical_9
  · exact practical_10
  · exact practical_11
  · exact practical_12
  · exact practical_13
  · exact practical_14
  · exact practical_15
  · exact practical_16
  · exact practical_17
  · exact practical_18
  · exact practical_19
  · exact practical_20
  · exact practical_21
  · exact practical_22
  · exact practical_23
  · exact practical_24
  · exact practical_25
  · exact practical_26
  · exact practical_27
  · exact practical_28
  · exact practical_29
  · exact practical_30
  · exact practical_31
  · exact practical_32
  · exact practical_33
  · exact practical_34
  · exact practical_35
  · exact practical_36
  · exact practical_37
  · exact practical_38
  · exact practical_39
  · exact practical_40
  · exact practical_41
  · exact practical_42
  · exact practical_43
  · exact practical_44
  · exact practical_45
  · exact practical_46
  · exact practical_47
  · exact practical_48
  · exact practical_49
  · exact practical_50
  · exact practical_51
  · exact practical_52
  · exact practical_53
  · exact practical_54
  · exact practical_55
  · exact practical_56
  · exact practical_57
  · exact practical_58
  · exact practical_59
  · exact practical_60
  · exact practical_61
  · exact practical_62
  · exact practical_63
  · exact practical_64
  · exact practical_65
  · exact practical_66
  · exact practical_67
  · exact practical_68
  · exact practical_69
  · exact practical_70
  · exact practical_71
  · exact practical_72
  · exact practical_73
  · exact practical_74
  · exact practical_75
  · exact practical_76
  · exact practical_77
  · exact practical_78
  · exact practical_79
  · exact practical_80
  · exact practical_81
  · exact practical_82
  · exact practical_83
  · exact practical_84
  · exact practical_85
  · exact practical_86
  · exact practical_87
  · exact practical_88
  · exact practical_89
  · exact practical_90
  · exact practical_91
  · exact practical_92
  · exact practical_93
  · exact practical_94
  · exact practical_95
  · exact practical_96
  · exact practical_97
  · exact practical_98
  · exact practical_99
  · exact practical_100
  · exact practical_101
  · exact practical_102
  · exact practical_103
  · exact practical_104
  · exact practical_105
  · exact practical_106
  · exact practical_107
  · exact practical_108
  · exact practical_109
  · exact practical_110
  · exact practical_111
  · exact practical_112
  · exact practical_113
  · exact practical_114
  · exact practical_115
  · exact practical_116
  · exact practical_117
  · exact practical_118
  · exact practical_119
  · exact practical_120
  · exact practical_121
  · exact practical_122
  · exact practical_123
  · exact practical_124
  · exact practical_125
  · exact practical_126
  · exact practical_127
  · exact practical_128
  · exact practical_129
  · exact practical_130
  · exact practical_131
  · exact practical_132
  · exact practical_133
  · exact practical_134
  · exact practical_135
  · exact practical_136
  · exact practical_137
  · exact practical_138
  · exact practical_139
  · exact practical_140
  · exact practical_141
  · exact practical_142
  · exact practical_143
  · exact practical_144
  · exact practical_145
  · exact practical_146
  · exact practical_147
  · exact practical_148
  · exact practical_149
  · exact practical_150
  · exact practical_151
  · exact practical_152
  · exact practical_153
  · exact practical_154
  · exact practical_155
  · exact practical_156
  · exact practical_157
  · exact practical_158
  · exact practical_159
  · exact practical_160
  · exact practical_161
  · exact practical_162
  · exact practical_163
  · exact practical_164
  · exact practical_165
  · exact practical_166
  · exact practical_167
  · exact practical_168
  · exact practical_169
  · exact practical_170
  · exact practical_171
  · exact practical_172
  · exact practical_173
  · exact practical_174
  · exact practical_175
  · exact practical_176
  · exact practical_177
  · exact practical_178
  · exact practical_179
  · exact practical_180
  · exact practical_181
  · exact practical_182
  · exact practical_183
  · exact practical_184
  · exact practical_185
  · exact practical_186
  · exact practical_187
  · exact practical_188
  · exact practical_189
  · exact practical_190
  · exact practical_191
  · exact practical_192
  · exact practical_193
  · exact practical_194
  · exact practical_195
  · exact practical_196
  · exact practical_197
  · exact practical_198
  · exact practical_199
  · exact practical_200
  · exact practical_201
  · exact practical_202
  · exact practical_203
  · exact practical_204
  · exact practical_205
  · exact practical_206
  · exact practical_207
  · exact practical_208
  · exact practical_209
  · exact practical_210
  · exact practical_211
  · exact practical_212
  · exact practical_213
  · exact practical_214
  · exact practical_215
  · exact practical_216
  · exact practical_217
  · exact practical_218
  · exact practical_219
  · exact practical_220
  · exact practical_221
  · exact practical_222
  · exact practical_223
  · exact practical_224
  · exact practical_225
  · exact practical_226
  · exact practical_227
  · exact practical_228
  · exact practical_229
  · exact practical_230
  · exact practical_231
  · exact practical_232
  · exact practical_233
  · exact practical_234
  · exact practical_235
  · exact practical_236
  · exact practical_237
  · exact practical_238
  · exact practical_239
  · exact practical_240
  · exact practical_241
  · exact practical_242
  · exact practical_243
  · exact practical_244
  · exact practical_245
  · exact practical_246
  · exact practical_247
  · exact practical_248
  · exact practical_249
  · exact practical_250
  · exact practical_251
  · exact practical_252
  · exact practical_253
  · exact practical_254
  · exact practical_255
  · exact practical_256
  · exact practical_257
  · exact practical_258
  · exact practical_259
  · exact practical_260
  · exact practical_261
  · exact practical_262
  · exact practical_263
  · exact practical_264
  · exact practical_265
  · exact practical_266
  · exact practical_267
  · exact practical_268
  · exact practical_269
  · exact practical_270
  · exact practical_271
  · exact practical_272
  · exact practical_273
  · exact practical_274
  · exact practical_275
  · exact practical_276
  · exact practical_277
  · exact practical_278
  · exact practical_279
  · exact practical_280
  · exact practical_281
  · exact practical_282
  · exact practical_283
  · exact practical_284
  · exact practical_285
  · exact practical_286
  · exact practical_287
  · exact practical_288
  · exact practical_289
  · exact practical_290
  · exact practical_291
  · exact practical_292
  · exact practical_293
  · exact practical_294
  · exact practical_295
  · exact practical_296
  · exact practical_297
  · exact practical_298
  · exact practical_299
  · exact practical_300
  · exact practical_301
  · exact practical_302
  · exact practical_303
  · exact practical_304
  · exact practical_305
  · exact practical_306
  · exact practical_307
  · exact practical_308
  · exact practical_309
  · exact practical_310
  · exact practical_311
  · exact practical_312
  · exact practical_313
  · exact practical_314
  · exact practical_315
  · exact practical_316
  · exact practical_317
  · exact practical_318
  · exact practical_319
  · exact practical_320
  · exact practical_321
  · exact practical_322
  · exact practical_323
  · exact practical_324
  · exact practical_325
  · exact practical_326
  · exact practical_327
  · exact practical_328
  · exact practical_329
  · exact practical_330
  · exact practical_331
  · exact practical_332
  · exact practical_333
  · exact practical_334
  · exact practical_335
  · exact practical_336
  · exact practical_337
  · exact practical_338
  · exact practical_339
  · exact practical_340
  · exact practical_341
  · exact practical_342
  · exact practical_343
  · exact practical_344
  · exact practical_345

private def iaWord (j : ℕ) : ℕ :=
  (if j < 47 then (if j < 23 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then 0x38180c07020100602008040401018080201020100602008040401018080201008000000 else 0x301028030100404010580c0401010040e030100408100180802030100406020080c0401) else (if j < 3 then 0xf80c0401038183e070204006020080c0401018080214070400e060502c081a018080207 else (if j < 4 then 0xc8103e030100416040700c040103818140b0206806020081c0804018080201010041604 else 0x100406020082c141a058280c07030100e0301004040101808020b050103203010040c10))) else (if j < 8 then (if j < 6 then 0x82c14220c8380c07030101603010040401038103e030100406020081c0c12038101c03 else (if j < 7 then 0xf0101c030100432040500c0401138100c03010041603010040401038181c14020680602 else 0x110400e0607050082a01808020b050a00e060301c0804018080201010042803010040c23)) else (if j < 9 then 0x82c141a038181c070206806020080c0401038180c14020100602008042010058281e14 else (if j < 10 then 0x180802070301028030100404010e8103e0301004160a0f81c0c12038109803010040602 else 0x204006020081c0c12138101c030100432040500c0401058280c14070100e03010040822)))) else (if j < 17 then (if j < 14 then (if j < 12 then 0x10040401018080214080680e0607050083a01808021d0f868160a030641c040380c0401 else (if j < 13 then 0x380c0401020400602008781c1a0a08c1c0b05088320e0501c0c3f058100c03010040e03 else 0x20100602008042410038181e190206806020082c142a0c8381407030a016040300c0401)) else (if j < 15 then 0x10040c12058100c03010040e0301004081a01808023208154160a050503e3a038180c27 else (if j < 16 then 0x58104a03010040e06079140812018080227090400e060509c080801808020b050102803 else 0xf8e8160a0f8781c2303818c00b0206806020081c0c280a0109203010044e040f80c0401))) else (if j < 20 then (if j < 18 then 0x1281c0c230381092030100406020080c04010e868c807030884e040f80c04010c8385814 else (if j < 19 then 0x13810980301004160a160501c2a03818980b020a006020081c0c2a19010880301004160a else 0x5040320e0781c0c33058101c03010040e060509c083301808020b050103203010040c4f)) else (if j < 21 then 0x701c083a018080203010040e060301c0804018080201010040602008041c121c08c880b else (if j < 22 then 0xa02c14070306832040300c04010a00c0401090102803010041c10058281e0b050400e06 else 0x204006020080c0401138481c07030483c040500c04010c81c0c19070103a0301004141a))))) else (if j < 35 then (if j < 29 then (if j < 26 then (if j < 24 then 0x8501c28138381c0b05068160a0501c0c08038100c03010040602008040812018080207 else (if j < 25 then 0x58291e19070680e063302c08840180802070308c16040f80c0401038190027020400602 else 0x10043a100782c142a0a08c1c07030a032040500c04010f01c0c07030102803010040401)) else (if j < 27 then 0x804142a2d01c0c07030104e0301004040113848c00b050cc4e101281c0c120c810e603 else (if j < 28 then 0x180802030100464140782c1412190381c070304016040500c0401038180c14020100602 else 0x91c80e060f864082a01808020b05068320e2201c0c4f058109203010040e061281c0812))) else (if j < 32 then (if j < 30 then 0x309c1c040a00c0401050107003010040c230c81092030100464040f80c0401058289814 else (if j < 31 then 0x58289819070480e061602c0810018080207030404e040700c04010c840141d0f8a03c07 else 0x30d816040f80c040103810c00301004060200850081a018080227128688a0e160747c3a)) else (if j < 33 then 0x501c0c3a0c8100c030100428030100414220a040c807030888e042200c04010c8383e07 else (if j < 34 then 0x58101c03010040e0605064081201808020b020100602008040c280e8101c03010043210 else 0x306832040f80c04010a0389219090cc160a531141c12038194e0b0204006020081c0cad)))) else (if j < 41 then (if j < 38 then (if j < 36 then 0x10040c4f2281098030100416040f80c04010381898190208806020082c14360c88c9207 else (if j < 37 then 0x138cc88070304032041600c0401058281c27118fc0e0605064082301808020b050103a03 else 0xf8d8a80b050501c080c81c0c0b050104e03010040c040a00c0401010043a1a1802c1412)) else (if j < 39 then 0x1289c3e1a190681c19070884e0b0502c14122281c0c07030103c030100404010e8401c47 else (if j < 40 then 0x180802010206806020081c0c2a138103e03010045a143e05088121c048c027118407010 else 0x504828105381c0c10228101e03010048a0e0702c1423058281407030880e040300c0401))) else (if j < 44 then (if j < 42 then 0x78747e2a058281c140f8a00e0605064081a01808021d0d0103203010041c230a048520b else (if j < 43 then 0x38180c27020100602008041c22038182c0b020f806020081c0c12340103e03010043c0e else 0xd0100e0301004081201808021908040280b0509c2428138380c14080101603010043433)) else (if j < 45 then 0x301c0c040380c04010100406020081c0c780f0101c0301004320e050784412058280c27 else (if j < 46 then 0x30868c0070304828041280c0401058281e14080680e06070c8083601808020b05020160a else 0x1004160a050501c23038180c0b020100602008040c1a0a01092030100432270f82c1423)))))) else (if j < 70 then (if j < 58 then (if j < 52 then (if j < 49 then (if j < 48 then 0x80c04011681c0c070301028030100404011907c520b050403c121601c0c3a138101c03 else 0x378105803010045a040f80c040105828c019070400e062202c0828018080207020680602) else (if j < 50 then 0x204006020080c04010c8101c03010043210050641c230a01c0c0b050102803010040c3a else (if j < 51 then 0x10041cd822848140b050685a070301c0c042380c040101004160a2202c1412038189807 else 0x18080203010043a041600c0401138501c140d04832120506466101901c0c190f8102803))) else (if j < 55 then (if j < 53 then 0x504064120781c0c2a190101c0301004160a050781c33038180c0b020100602008040812 else (if j < 54 then 0x1281c0c100e8101e0301004321207074343a0c84014191288c2807030641c040a00c0401 else 0x180802140208806020082c141a190405807030a0fa040f80c04010f011de03010043c2a)) else (if j < 56 then 0x208c06020082c1422238689207030a04e045300c0401058103e03010040e061289c0823 else (if j < 57 then 0x5302c0833018080207030a83a043e00c04010c83898140d0d8160a160781e78038184a27 else 0x380c04010100406020081c0c3f1c010880301004320e300784a72058285827070fc0e06)))) else (if j < 64 then (if j < 61 then (if j < 59 then 0x220101603010042410038181e14020f8060200874083601808020b05020160a0301c0c04 else (if j < 60 then 0x4009c081201808020b0504028360781c0c1a0a0101c0301004320b051682008228380c14 else 0xa0104a0301004d0045380c04010f07d1e14110683c0e3e11c504f058283e320d1d00e06)) else (if j < 62 then 0x818c0e0612850082301808025a0f888160a418781c2803818cc0b0215406020081c0c78 else (if j < 63 then 0x80c04010a01c0c2709010320301004202a19068c819128a0280e3e064248a058285814 else 0x228381c0b050e8160a0501c0c12038100c03010040602008041436038181c07022400602))) else (if j < 67 then (if j < 65 then 0x506832100f81c0c3a2a010c0030100428125382c14123e840c8070304028040780c0401 else (if j < 66 then 0x2201c0c6319010cc03010048a0e0f81c0c2305810c803010040e0680850087201808020b else 0xe8101c03010044e040500c0401058280c14128100e0301004082301808020b05088b425)) else (if j < 68 then 0xf84080120785034df0c8401c1d0fa948e100509c1c120a01c0c0b050103c03010040c2a else (if j < 69 then 0x870783e71228a1de270706870230f82c143a13868e607031e03c043e00c04010e8893614 else 0x58281e0b050880e060701c0884018080203010040e060305008040180802010f8887010))))) else (if j < 82 then (if j < 76 then (if j < 73 then (if j < 71 then 0x504064220781c0c1a0a0101c0301004160a050c82008038180c27020100602008041c10 else (if j < 72 then 0x968082201808020b0506832123301c0c840e8103e03010042814161141c120c869000b else 0x1808020301004060200804142813838cc07030d816040f80c0401038184a190208c0602)) else (if j < 74 then 0x901028030100420120e8401c2d08040320e050501c08058280c0b050100e03010040823 else (if j < 75 then 0xf80c0401058281e27110400e060711c08360180802190d06832070307498040a00c0401 else 0x58281c5a118880e060509c081a01808020b050104e03010040c8a138109203010043c04))) else (if j < 79 then (if j < 77 then 0x160688e100507466220a01c0c19070103c03010041412138a03e07030404e040f80c0401 else (if j < 78 then 0x1601c0c33058113603010040e040f80c04010180802400f8408a271605034f40c8481c1e else 0x58289814078a00e060f850083301808020b050d80e061281c082301808020301004da0e)) else (if j < 80 then 0x10048a042200c04010a068c007030f83c041280c04010a0689c1409088640e41864202a else (if j < 81 then 0x50500808018080232128103c03010041c3e0e848c80b050f83c102201c0c2a0c810cc03 else 0x380c04010100406020081c0c1213810980301004b40e078644433058281c1411a280e06)))) else (if j < 88 then (if j < 85 then (if j < 83 then 0x504828120f81c0c100e8101e0301004fa12070c81c4f0c838140b05068160a0301c0c04 else (if j < 84 then 0x87078588403818cc14022a8060200878441a3404092190d08832285389c1c3f1c0689c0b else 0x38184a070208c06020080c040122888921d082d8a82358900502a138383e190f8a0160a)) else (if j < 86 then 0x160400e0607850084f018080238080a83a10050e05428228380c27070101603010041471 else (if j < 87 then 0x9141c100a0d81e0b050683a250701c0c3a19010140301004320e030646c040580c0401 else 0x22840c019070883c252202c141a0e838cc07032d816040f80c040103810c803010040602))) else (if j < 91 then (if j < 89 then 0x10043a0b050641c222d01c0c0b050103203010040c3e190103e030100428101289c2423 else (if j < 90 then 0x31500804018080201070a8b6141802c1412190cc98070304070041600c0401138101c03 else 0xa0380c1d090101603010042010038181e19020d80602008504a90058281414128680e06)) else (if j < 92 then 0x1004160a3e01c0c1203810e6030100406020082c141a0c8641c07030885a040500c0401 else (if j < 93 then 0xf8749ec8038181c140208c0602008641c220f01c0c0b050103a03010040c2a2d0103e03 else 0x7030781c040f00c0401050883a144181c0c1213810880301004160a)))))))

private def ia (i : ℕ) := (iaWord (i/32) >>> (9*(i%32))) % 512

private def ibWord (j : ℕ) : ℕ :=
  (if j < 47 then (if j < 23 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then 0x70381a0c070341c0e07034180c050281409030140c06030140804010080401000000000 else 0xd06c1c1b0d86c341a0986030180b85c26150a85426090984c2612090482211088402010) else (if j < 3 then 0x688844221088412201086c42211088040200f87c3e120d054381c0d86838090e070381a else (if j < 4 then 0xf8a8302a150a84c28120a050281309848231306c4c261308c4a24128944a241188c4222 else 0x198cc6231188b85c24160b05e2e170bc582f178bc5c2e160b0582a150ac422b158ac5424))) else (if j < 8 then (if j < 6 then 0x1c8d86c24160d06e361b0dc68371b8dc6c361a0d448351a8d468341a0cc662b188cc5e33 else (if j < 7 then 0x188fc783f1f8fc683e1e0f87c3e128f4783d1e8f4723c1e0f0763b1c8e46e331c8bc7239 else 0x1a1048c46218f88c2b231188c42210ac8844219088843221108843211087241209047e2b)) else (if j < 9 then 0x2612894432592c904a25904964b25928944a24924904224920924924920884323118863f else (if j < 10 then 0x29148a45028144965128944a0502313c864f2793c984c209349a48261340a4d26934984c else 0x2b94cae572b958ac5122158a6562b158985529954aa5529148a64d2814ca4532994ca443)))) else (if j < 17 then (if j < 14 then (if j < 12 then 0x2f178ba5d2e170b8562b94cb2592c154b2372c964b24f26944ae572c140ac582b960b058 else (if j < 13 then 0x30188c46230178c06030158be582c940bc5f2f944ae5c2f17cbe372e17cbc5f2f97cb85e else 0x33194cc6633194c06232190c45f32178c8643218cc6512e180c46331944c0633118cc663)) else (if j < 15 then 0x359acd465339a8d26a351a8ce69349a4ce623399cce50320accc663298cba4833198ca56 else (if j < 16 then 0x371c0c470381c0dc6e35928dc69371b8dc5f339a4d86c35974d86b361b0d86a351accc6b else 0x35160e673349a8e465399cc5672399ace673399c8e462361c89072391c8c071329c4e271))) else (if j < 20 then (if j < 18 then 0x359dcee6b3b1dca2773b9dcec763b1d4ea75371c056743a1a4cc74359d0e874371ccc470 else (if j < 19 then 0x371e8a67a3d1e8f279349d4f06b3c9e4a2783c9acf2793c9e0f069321e0b0783c1e0ec76 else 0x3f1ecf27c3d9f8fc6b3e1f8f67e3f1f8f87c3d9c4f8693e1f0f87a3d1ecec7b3d9ecf451)) else (if j < 21 then 0x412110a6b42a150a8442211068341205068241a0d068240a050080401fcfc7b339d0c47e else (if j < 22 then 0x42a1d0e88441fd008843a21108841a1d0e8741a19008643219088242a150484421fd0a85 else 0x46225188c4622d168b3e221128a4521d068a44a29148a42a25128444225008944a251082))))) else (if j < 35 then (if j < 29 then (if j < 26 then (if j < 24 then 0x48a2d208241a3d1c90482251e8f47241208e47a411c90482411e8f47a391a8946a351a8b else (if j < 25 then 0x49a4c36904923926932c249262b49a4d26924921d229244a49249248a44568448a392291 else 0x4ba5d22944aa592c8949a2d2a964b22522964aa592c9647a552a944a25522954aa552894)) else (if j < 27 then 0x4da69308e3726532984c2651e994ca65309846a58ca974ba1d18964725d2e9549a5ca297 else (if j < 28 then 0x4f2793c9d4ea751a994d27138994626d349c4e265369c4d271389c4da6d34974da69369b else 0x4f18940a04ca71409550281409f4fa69369e4327d3e7b4f27cfe9f4fa7d3c9e4aa753c9a))) else (if j < 32 then (if j < 30 then 0x5226144a45029148a45128d22a351a8d44994f2890ca25128926a14d28542a150280fe9d else (if j < 31 then 0x5329912a252a914ca64ca954ca4532994ca552a8d36a5522954aa550289489f4ea653ca4 else 0x5526550aa51aa954aa542a4f6a954aa550a8542954ea453a9d4e9d4fa8d22a64d2852695)) else (if j < 33 then 0x562b55a9a53ab558ad56ab550ac562b156a453aa4f6ab55a8d26ab4aaad56ab532a148aa else (if j < 34 then 0x58ac95eb2592c962b157aad62ac58ac562ae582bd60b0582bd5ca453ab958ae572b950ab else 0x5a2bd60b4562d168b458acd32ae58a9166b315a7164af59acc48b259abd66b359ac96415)))) else (if j < 41 then (if j < 38 then (if j < 36 then 0x5c2e16e99502dd34b75badd6ab657ad96cb65aad532b25aab16ab55aad168a458aad34b4 else (if j < 37 then 0x58aad48ba5d2e16aba562e974ba5cae570ae58a9172b95c2d172af5cae572b75bae166b8 else 0x5bab13cbd5eae976bd5caf57abb5daf566bd5eaf576bc5caf178bc5daed6ab6562e974b8)) else (if j < 39 then 0x5c2d974bc59aed7ebb5f2e16abf5faf97cbd53afd7ebe5f2fd72bf5fafd7cbe5caed7aa5 else (if j < 40 then 0x61b0d86c260afd82c160b0180b85cb0178c0603016abf3faf956bf58af932b75cafd60be else 0x62b0982c428b158ac258b1584c562b1560c36131188bd61b0d84c4622f586c46131188c4))) else (if j < 44 then (if j < 42 then 0x633116abf63b1d8cc5602fd8ec7633118ec263b1d8ec060b1982c6633198abf61b117ac5 else (if j < 43 then 0x65b2d94c065b2996cb65b2990c264b258cc864ae192c964b2190c64f32184c86432186c7 else 0x64b399ace673399aca66b359ac865b2992cc6631192c261b2d98c864b3196cc663318ebf)) else (if j < 45 then 0x69345a2d268349a4d268b45a0d06833d9e9964b3d9ccf67b3d96cd673218ecc66b359cc5 else (if j < 46 then 0x5833d5ed46a349a0d465351a8d469b4da4cf68339a6d369315a6c269b4da6d168b49a0d0 else 0x6c361aed76b351aace6bb5dacd56bb59aed76bb59aad269b557ed56ab55a0ca67351a8cc)))))) else (if j < 70 then (if j < 58 then (if j < 52 then (if j < 49 then (if j < 48 then 0x6e36db6db66b69b4d96cb69aeda6d369b2d965b4d9cd86c359a6d566361b0c666b61acd8 else 0x58b7da4df6fb7da0de6b379bcde6eb7570d86db69badd6336dbad26eb75badb6e359b8dc) else (if j < 50 then 0x71b81c6e371b89c4e26eb85c0e170b85b8de7036dbed66eb81c0df6fb81b8e070381becc else (if j < 51 then 0x73399c82b66b89cae472381aee572b91c8e565b95cae572391c6e366389c4e071b8d8ce2 else 0x74ba5d2e8743a1c6e76d39dcee76eb95cce471b95c6e473389aee56bb99cce16fb99c6e6))) else (if j < 55 then (if j < 53 then 0x763a9bae8753b1d8e06e3b1d4ec763b1d6eb75391d0da75badd4e875ba9d6eb75ba9d2e6 else (if j < 54 then 0x733b9dced74bb9daee773b9d6ec76b9dd2da74bb1dae872395d6ed76b9dd8ed74bb5daed else 0x79bcde6ee793a9e4f2793c5e2ed71bb9caf178b996af1753c5e2f175bc00af0783c1d2e4)) else (if j < 56 then 0x7b3b5ecf67b3d5eaed6e3c1b4f57aba9d6f54abd5eaf579bd1daf47a3d1e6f37539de6ea else (if j < 57 then 0x4cbddf0ea7c3e1f0f77bbb5e4f75ebddeef779bd9b4f479399ecf6753c1eabf7b3d9daec else 0x7d3f1f8fc7dbedf4fa7d3e5f2e674be5caf97cbe5ecf8693d1e2c67c3e1daee7bb95f0f8)))) else (if j < 64 then (if j < 61 then (if j < 59 then 0x743fdfcff7fbfdf4fc7f3f9f8f97f3a9fcfe7f3ddfaed7ebf5fafb7dbf1f4fa7e3edf6fc else (if j < 60 then 0x613de02ff80c060300803fdfcf17fc0200fc7ec01ff0080401f4ff7fb6dfaff74bf9fefb else 0x80c0df90381c0daf0251c0a05027f3f57b007d3fdfb01633b1f0e680c05f8f57f3320301)) else (if j < 62 then 0x823820b057fc0a0aff82c160ae4803fe09046340206fc82411b5038239a09048240e06cc else (if j < 63 then 0x8441e0f0782c1a0d0082c1a09068341a0aff7d40dc103803fe09056640a08c282c15f903 else 0x7c42a130b85bf2150a84c2e17068542e130b85c2e150a854260efc844220d078430a1108))) else (if j < 67 then (if j < 65 then 0x86c26150c834361aff79435d50d86c36150b57c32190969c2dcd0c86426110c84c32190c else (if j < 66 then 0x7fc4220ed82441d51088441fd0e84c3e1f068743dd50f87c3e1d0e1bc321ce08743a1d0d else 0x8745225148a45215138944e271388c46250f85c4a23128944a230988c46231088425e508)) else (if j < 68 then 0x8845609148ac4e227b88c522b1087af603138ac32291288c562b148a4561d158ac562909 else (if j < 69 then 0x15c5226ed82c3cd70f8b45611108945a2d0687451d5168b39623167045a2d1688c3d8d14 else 0x8d46a2f198cc56351a8bc6634e08d46a35198cc6631188bc5a31178c46231178a44a1516))))) else (if j < 82 then (if j < 76 then (if j < 73 then (if j < 71 then 0x8ec6e23168dc763b178d476371d8ec76391c8dc42351b8e47237148e46e391c8e46e3317 else (if j < 72 then 0x9040a3f178fc7e3f1e8f46e391d7e47a3ce68d47a2f1e8f47a391b8ac323b1b8d465cd1d else 0x92c964b2492492472391c8a43178c481ff2190c5641218dc864321904822f1d9045e4120)) else (if j < 74 then 0x92c9e472793c9e4b228fc924d1991c8a412593486492692c964d249249a4b269349a4b1b else (if j < 75 then 0x914aa552a94ca6511e9049e532994452531794ca6532491c8a4728944861f2892ca25128 else 0x96cb6590d92c9a5b2d964865b2896cb65b2b95cb2412c964b256ed8fcae2b2b95cae4b2a))) else (if j < 79 then (if j < 77 then 0x924b2312e97caa412896cbe5f2b974be532f97cbe5d2c92c92512e974b2472e93cba5d2e else (if j < 78 then 0x93cca6526984c9cd32994ca6131964c66331984c2611d95cbe3927934ba5a8996cba5f2a else 0x9acd6373299cb26b3597cc66b279acd66b3399c9a6934964ce692c9a4d2693399cce1130)) else (if j < 80 then 0x9c4e24737914de6f379acce2b369b49a613697cda6d369a4ca37339a4be53357fcc6692c else (if j < 81 then 0x9ccde75399d4ea752e994e66b399cce671289acda2b389c49e6936934e2712f9ace22538 else 0x9e4fa7d3e9ecf6793c9e4ee77399a4ee453b9dcee393a9ccde6b2f9d4ea73389a3fe753a)))) else (if j < 88 then (if j < 85 then (if j < 83 then 0x9fcfa793d9ccfe7f3e9d4fe7d3f9fcfe153b9f4ca7b269d4f27d3d9ece6793c9f4f67b3e else (if j < 84 then 0x3dcf66f09a0502373fa03aa8140a04ee753e8c4fe593d9e4e67937754de7f2f984ee4f3f else 0xa150a7d41a14fa8542a15068341984f65f3fa0382533b734c675399d5027d3f9ece68140)) else (if j < 86 then 0x9ed0e8944a1d06892fa25128938a14fa8141a1cde793e9a50a873da0d0e8543a1d0e8317 else (if j < 87 then 0xa3cde8d45a24ee8b46a350e8540a2d1a8d399e51a8b46a351a8544a2d067545a25168b45 else 0x9d5225946a4d0e89429cd269345a251e4f49a4baa8f49a1d269349a3d224f48a45228f47))) else (if j < 91 then (if j < 89 then 0xa65328f4ba5d2695459852e974aa552e8f4ba5d2e953ea052a8b4aa552a8f49a1d068f43 else (if j < 90 then 0xa74e29f4ea7d3e9f4ea6d16694ba1d369b4ba1506734da6d2e814da1d369b4da2532974c else 0xa7d42a34ca7d46a151a8d469f4ea85429d4ca850ea150a85369315a7d3e9d4ca452e9f4f)) else (if j < 92 then 0xaad56a75391552a951a9d525954aa552a753a9d4aa54ea7d3aa352a952e8f52a8d4aa552 else (if j < 93 then 0xa8d4a80e6abd5ead54abd3aaf57abd4aab4ea855aad55aad5aa156ab55aab4b9d5569d55 else 0x159acd52b159a9d66b359ac546a75693562b156a7d628b58ac562af57)))))))

private def ib (i : ℕ) := (ibWord (i/32) >>> (9*(i%32))) % 512

private def valid (n : ℕ) : Bool :=
  decide (n ≤ 2 ∨ 3000 < n ∨ (ia n < 346 ∧ ib n < 346 ∧ 1 ≤ practicalValue (ia n) ∧
    practicalValue (ia n) - 1 + (practicalValue (ib n) + 1) = 2 * n ∧
    smallTest (practicalValue (ia n) - 1) = true ∧ smallTest (practicalValue (ib n) + 1) = true))

private def rowsBlock (j : ℕ) := (List.range 50).all (fun i => valid (50*j+i))

private theorem rows_0 : rowsBlock 0 = true := by decide +kernel
private theorem rows_1 : rowsBlock 1 = true := by decide +kernel
private theorem rows_2 : rowsBlock 2 = true := by decide +kernel
private theorem rows_3 : rowsBlock 3 = true := by decide +kernel
private theorem rows_4 : rowsBlock 4 = true := by decide +kernel
private theorem rows_5 : rowsBlock 5 = true := by decide +kernel
private theorem rows_6 : rowsBlock 6 = true := by decide +kernel
private theorem rows_7 : rowsBlock 7 = true := by decide +kernel
private theorem rows_8 : rowsBlock 8 = true := by decide +kernel
private theorem rows_9 : rowsBlock 9 = true := by decide +kernel
private theorem rows_10 : rowsBlock 10 = true := by decide +kernel
private theorem rows_11 : rowsBlock 11 = true := by decide +kernel
private theorem rows_12 : rowsBlock 12 = true := by decide +kernel
private theorem rows_13 : rowsBlock 13 = true := by decide +kernel
private theorem rows_14 : rowsBlock 14 = true := by decide +kernel
private theorem rows_15 : rowsBlock 15 = true := by decide +kernel
private theorem rows_16 : rowsBlock 16 = true := by decide +kernel
private theorem rows_17 : rowsBlock 17 = true := by decide +kernel
private theorem rows_18 : rowsBlock 18 = true := by decide +kernel
private theorem rows_19 : rowsBlock 19 = true := by decide +kernel
private theorem rows_20 : rowsBlock 20 = true := by decide +kernel
private theorem rows_21 : rowsBlock 21 = true := by decide +kernel
private theorem rows_22 : rowsBlock 22 = true := by decide +kernel
private theorem rows_23 : rowsBlock 23 = true := by decide +kernel
private theorem rows_24 : rowsBlock 24 = true := by decide +kernel
private theorem rows_25 : rowsBlock 25 = true := by decide +kernel
private theorem rows_26 : rowsBlock 26 = true := by decide +kernel
private theorem rows_27 : rowsBlock 27 = true := by decide +kernel
private theorem rows_28 : rowsBlock 28 = true := by decide +kernel
private theorem rows_29 : rowsBlock 29 = true := by decide +kernel
private theorem rows_30 : rowsBlock 30 = true := by decide +kernel
private theorem rows_31 : rowsBlock 31 = true := by decide +kernel
private theorem rows_32 : rowsBlock 32 = true := by decide +kernel
private theorem rows_33 : rowsBlock 33 = true := by decide +kernel
private theorem rows_34 : rowsBlock 34 = true := by decide +kernel
private theorem rows_35 : rowsBlock 35 = true := by decide +kernel
private theorem rows_36 : rowsBlock 36 = true := by decide +kernel
private theorem rows_37 : rowsBlock 37 = true := by decide +kernel
private theorem rows_38 : rowsBlock 38 = true := by decide +kernel
private theorem rows_39 : rowsBlock 39 = true := by decide +kernel
private theorem rows_40 : rowsBlock 40 = true := by decide +kernel
private theorem rows_41 : rowsBlock 41 = true := by decide +kernel
private theorem rows_42 : rowsBlock 42 = true := by decide +kernel
private theorem rows_43 : rowsBlock 43 = true := by decide +kernel
private theorem rows_44 : rowsBlock 44 = true := by decide +kernel
private theorem rows_45 : rowsBlock 45 = true := by decide +kernel
private theorem rows_46 : rowsBlock 46 = true := by decide +kernel
private theorem rows_47 : rowsBlock 47 = true := by decide +kernel
private theorem rows_48 : rowsBlock 48 = true := by decide +kernel
private theorem rows_49 : rowsBlock 49 = true := by decide +kernel
private theorem rows_50 : rowsBlock 50 = true := by decide +kernel
private theorem rows_51 : rowsBlock 51 = true := by decide +kernel
private theorem rows_52 : rowsBlock 52 = true := by decide +kernel
private theorem rows_53 : rowsBlock 53 = true := by decide +kernel
private theorem rows_54 : rowsBlock 54 = true := by decide +kernel
private theorem rows_55 : rowsBlock 55 = true := by decide +kernel
private theorem rows_56 : rowsBlock 56 = true := by decide +kernel
private theorem rows_57 : rowsBlock 57 = true := by decide +kernel
private theorem rows_58 : rowsBlock 58 = true := by decide +kernel
private theorem rows_59 : rowsBlock 59 = true := by decide +kernel
private theorem rows_60 : rowsBlock 60 = true := by decide +kernel

private theorem rowsBlocks (j : Fin 61) : rowsBlock j.val = true := by
  fin_cases j
  · exact rows_0
  · exact rows_1
  · exact rows_2
  · exact rows_3
  · exact rows_4
  · exact rows_5
  · exact rows_6
  · exact rows_7
  · exact rows_8
  · exact rows_9
  · exact rows_10
  · exact rows_11
  · exact rows_12
  · exact rows_13
  · exact rows_14
  · exact rows_15
  · exact rows_16
  · exact rows_17
  · exact rows_18
  · exact rows_19
  · exact rows_20
  · exact rows_21
  · exact rows_22
  · exact rows_23
  · exact rows_24
  · exact rows_25
  · exact rows_26
  · exact rows_27
  · exact rows_28
  · exact rows_29
  · exact rows_30
  · exact rows_31
  · exact rows_32
  · exact rows_33
  · exact rows_34
  · exact rows_35
  · exact rows_36
  · exact rows_37
  · exact rows_38
  · exact rows_39
  · exact rows_40
  · exact rows_41
  · exact rows_42
  · exact rows_43
  · exact rows_44
  · exact rows_45
  · exact rows_46
  · exact rows_47
  · exact rows_48
  · exact rows_49
  · exact rows_50
  · exact rows_51
  · exact rows_52
  · exact rows_53
  · exact rows_54
  · exact rows_55
  · exact rows_56
  · exact rows_57
  · exact rows_58
  · exact rows_59
  · exact rows_60

private theorem rowsAt (i : ℕ) (hi : i < 3050) : valid i = true := by
  have h := List.all_eq_true.mp (rowsBlocks ⟨i/50, by omega⟩) (i%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change valid (50*(i/50)+i%50) = true at h
  rwa [show 50*(i/50)+i%50=i by omega] at h

private theorem isPrac {m : ℕ} (h : Practical m) : IsPractical m := by
  refine ⟨h.1, fun k hk => ?_⟩
  obtain ⟨s, hs, he⟩ := h.2 k (hk.trans (Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self m h.1.ne')))
  exact ⟨s, hs, he⟩

theorem OMA.solution : OMA.R_oeis_a209320_R1.H1 := by
  intro n h1 h2
  have hv := of_decide_eq_true (rowsAt n (by omega))
  rcases hv with h | h | ⟨ha, hb, h1', he, hp, hq⟩
  · omega
  · omega
  refine ⟨practicalValue (ia n) - 1, practicalValue (ib n) + 1, he, smallSound hp, smallSound hq, ?_, ?_⟩
  · rw [show practicalValue (ia n) - 1 + 1 = practicalValue (ia n) by omega]
    exact isPrac (practicalAt ⟨ia n, ha⟩)
  · rw [Nat.add_sub_cancel]
    exact isPrac (practicalAt ⟨ib n, hb⟩)
