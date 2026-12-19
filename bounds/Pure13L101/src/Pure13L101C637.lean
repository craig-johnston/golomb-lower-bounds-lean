import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30421 : Forces 13 101 9 [1,0,4,7,0,0,0,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step30422 : Forces 13 101 9 [1,8,4,7,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x65325282279a2948),(2222,p 0x174c94a089a314a),(1111,p 0x174c94a079a294a),(1112,p 0x94a479a294a)] ?_
  decide +kernel

theorem step30423 : Forces 13 101 9 [1,0,4,7,8,0,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(392,p 0x32c9894194c8314418820c31a3082),(294,p 0x32c989413447314318818c3162882),(294,p 0xcae4a504cf18c5122082),(393,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step64422 : Forces 13 101 10 [1,0,4,7,0,8,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step64423 : Forces 13 101 10 [1,9,4,7,0,8,0,6,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x1964c4a0992730f18a40c51852882942),(666,p 0x32992941320e61a2948),(667,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step64424 : Forces 13 101 10 [1,0,4,7,9,8,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step118704 : Forces 13 101 11 [1,0,4,7,0,8,9,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118705 : Forces 13 101 11 [1,10,4,7,0,8,9,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118706 : Forces 13 101 11 [1,0,4,7,10,8,9,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step118707 : Forces 13 101 11 [1,0,4,7,0,8,9,6,10,0,2,3] [] Required := by
  refine priced 10002 [(556,p 0x3262922d481e314818a3122082),(555,p 0x32629229481e314818a3122082),(556,p 0x314a1a294814a3122082)] ?_
  decide +kernel

theorem step118708 : Forces 13 101 11 [1,0,4,7,0,8,9,6,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64425 : Forces 13 101 10 [1,0,4,7,0,8,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step118704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118705⟩, True.intro⟩, True.intro⟩, step118706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118707⟩, step118708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64426 : Forces 13 101 10 [1,0,4,7,0,8,0,6,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x19314914a41324e61e314818a3122082),(834,p 0xc96a49320e61a314814a3122082)] ?_
  decide +kernel

theorem step64427 : Forces 13 101 10 [1,0,4,7,0,8,0,6,0,9,2,3] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step30424 : Forces 13 101 9 [1,0,4,7,0,8,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64423⟩, True.intro⟩, True.intro⟩, step64424⟩, True.intro⟩, step64425⟩, True.intro⟩, step64426⟩, step64427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64428 : Forces 13 101 10 [1,0,4,7,0,0,8,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step64429 : Forces 13 101 10 [1,9,4,7,0,0,8,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step64430 : Forces 13 101 10 [1,0,4,7,9,0,8,6,0,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0624e44831439881cc3162882),(454,p 0x1964a4a04a4e448314398818c3162882),(455,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step118709 : Forces 13 101 11 [1,0,4,7,0,9,8,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118710 : Forces 13 101 11 [1,10,4,7,0,9,8,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step118711 : Forces 13 101 11 [1,0,4,7,10,9,8,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step118712 : Forces 13 101 11 [1,0,4,7,0,9,8,6,10,0,2,3] [] Required := by
  refine priced 10002 [(556,p 0x3262922d481e314818a3122082),(555,p 0x32629229481e314818a3122082),(556,p 0x314a1a294814a3122082)] ?_
  decide +kernel

theorem step118713 : Forces 13 101 11 [1,0,4,7,0,9,8,6,0,10,2,3] [] Required := by
  refine priced 5001 [(341,p 0x64c4a0624e25262241481ca3162882),(568,p 0x4a5214a50e1882)] ?_
  decide +kernel

theorem step64431 : Forces 13 101 10 [1,0,4,7,0,9,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step118709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118710⟩, True.intro⟩, True.intro⟩, step118711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118712⟩, step118713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64432 : Forces 13 101 10 [1,0,4,7,0,0,8,6,9,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c9a239481ca3162882),(3,p 0x64b52489a294814a3122082),(1,p 0xc52889a294814a3122082),(2,p 0x318c)] ?_
  decide +kernel

theorem step64433 : Forces 13 101 10 [1,0,4,7,0,0,8,6,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30425 : Forces 13 101 9 [1,0,4,7,0,0,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64429⟩, True.intro⟩, True.intro⟩, step64430⟩, step64431⟩, True.intro⟩, True.intro⟩, step64432⟩, step64433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30426 : Forces 13 101 9 [1,0,4,7,0,0,0,6,8,0,2,3] [] Required := by
  refine priced 10001 [(213,p 0x32629231482699e314818a3162882),(638,p 0x3262922d482699e314818a3162882),(213,p 0x3262922d482699a314814a3122082),(319,p 0x1929492689a294814a3122082),(638,p 0x1e318c)] ?_
  decide +kernel

theorem step30427 : Forces 13 101 9 [1,0,4,7,0,0,0,6,0,8,2,3] [] Required := by
  refine priced 8 [(1,p 0x192d282689e314818a3122082),(1,p 0x44d14a50a1082)] ?_
  decide +kernel

theorem step13975 : Forces 13 101 8 [1,0,4,7,0,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step30421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30422⟩, True.intro⟩, True.intro⟩, step30423⟩, step30424⟩, step30425⟩, True.intro⟩, step30426⟩, step30427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30428 : Forces 13 101 9 [1,0,4,0,7,0,0,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step118714 : Forces 13 101 11 [1,8,4,0,7,0,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step118715 : Forces 13 101 11 [1,8,4,10,7,0,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step188830 : Forces 13 101 12 [1,8,4,0,7,10,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188831 : Forces 13 101 12 [1,8,4,11,7,10,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step188832 : Forces 13 101 12 [1,8,4,0,7,10,11,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step188833 : Forces 13 101 12 [1,8,4,0,7,10,0,6,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step188834 : Forces 13 101 12 [1,8,4,0,7,10,0,6,0,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118716 : Forces 13 101 11 [1,8,4,0,7,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step188830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188831⟩, True.intro⟩, True.intro⟩, step188832⟩, True.intro⟩, step188833⟩, step188834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188835 : Forces 13 101 12 [1,8,4,0,7,0,10,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step188836 : Forces 13 101 12 [1,8,4,11,7,0,10,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step410314 : Forces 13 101 15 [1,8,4,0,7,11,10,6,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step410315 : Forces 13 101 15 [1,8,4,14,7,11,10,6,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step434932 : Forces 13 101 16 [1,8,4,0,7,11,10,6,14,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434933 : Forces 13 101 16 [1,8,4,15,7,11,10,6,14,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step434934 : Forces 13 101 16 [1,8,4,0,7,11,10,6,14,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410316 : Forces 13 101 15 [1,8,4,0,7,11,10,6,14,0,2,3] [] Required := by
  refine splitGap ?_ step434932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410317 : Forces 13 101 15 [1,8,4,0,7,11,10,6,0,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step361599 : Forces 13 101 14 [1,8,4,0,7,11,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step410314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410316⟩, step410317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276344 : Forces 13 101 13 [1,8,4,0,7,11,10,6,0,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361599
  decide +kernel

theorem step188837 : Forces 13 101 12 [1,8,4,0,7,11,10,6,0,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276344
  decide +kernel

theorem step410318 : Forces 13 101 15 [1,8,4,0,7,0,10,6,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410319 : Forces 13 101 15 [1,8,4,14,7,0,10,6,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step434935 : Forces 13 101 16 [1,8,4,0,7,14,10,6,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434936 : Forces 13 101 16 [1,8,4,15,7,14,10,6,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step434937 : Forces 13 101 16 [1,8,4,0,7,14,10,6,11,15,2,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step410320 : Forces 13 101 15 [1,8,4,0,7,14,10,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step434935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410321 : Forces 13 101 15 [1,8,4,0,7,0,10,6,11,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step361600 : Forces 13 101 14 [1,8,4,0,7,0,10,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step410318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410319⟩, True.intro⟩, step410320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276345 : Forces 13 101 13 [1,8,4,0,7,0,10,6,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361600
  decide +kernel

theorem step188838 : Forces 13 101 12 [1,8,4,0,7,0,10,6,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276345
  decide +kernel

theorem step188839 : Forces 13 101 12 [1,8,4,0,7,0,10,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step118717 : Forces 13 101 11 [1,8,4,0,7,0,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step188835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188836⟩, True.intro⟩, step188837⟩, True.intro⟩, True.intro⟩, step188838⟩, step188839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188840 : Forces 13 101 12 [1,8,4,0,7,0,0,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step188841 : Forces 13 101 12 [1,8,4,11,7,0,0,6,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step410322 : Forces 13 101 15 [1,8,4,0,7,11,0,6,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step410323 : Forces 13 101 15 [1,8,4,14,7,11,0,6,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step434938 : Forces 13 101 16 [1,8,4,0,7,11,14,6,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434939 : Forces 13 101 16 [1,8,4,15,7,11,14,6,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c5246290)] ?_
  decide +kernel

theorem step434940 : Forces 13 101 16 [1,8,4,0,7,11,14,6,10,15,2,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step410324 : Forces 13 101 15 [1,8,4,0,7,11,14,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step434938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410325 : Forces 13 101 15 [1,8,4,0,7,11,0,6,10,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step361601 : Forces 13 101 14 [1,8,4,0,7,11,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step410322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410323⟩, True.intro⟩, True.intro⟩, step410324⟩, True.intro⟩, True.intro⟩, step410325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276346 : Forces 13 101 13 [1,8,4,0,7,11,0,6,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361601
  decide +kernel

theorem step188842 : Forces 13 101 12 [1,8,4,0,7,11,0,6,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276346
  decide +kernel

theorem step410326 : Forces 13 101 15 [1,8,4,0,7,0,11,6,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410327 : Forces 13 101 15 [1,8,4,14,7,0,11,6,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step434941 : Forces 13 101 16 [1,8,4,0,7,14,11,6,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434942 : Forces 13 101 16 [1,8,4,15,7,14,11,6,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step434943 : Forces 13 101 16 [1,8,4,0,7,14,11,6,10,15,2,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step410328 : Forces 13 101 15 [1,8,4,0,7,14,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step434941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410329 : Forces 13 101 15 [1,8,4,0,7,0,11,6,10,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step361602 : Forces 13 101 14 [1,8,4,0,7,0,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step410326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410327⟩, True.intro⟩, step410328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276347 : Forces 13 101 13 [1,8,4,0,7,0,11,6,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361602
  decide +kernel

theorem step188843 : Forces 13 101 12 [1,8,4,0,7,0,11,6,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276347
  decide +kernel

theorem step188844 : Forces 13 101 12 [1,8,4,0,7,0,0,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step118718 : Forces 13 101 11 [1,8,4,0,7,0,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step188840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188841⟩, True.intro⟩, step188842⟩, step188843⟩, True.intro⟩, True.intro⟩, step188844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118719 : Forces 13 101 11 [1,8,4,0,7,0,0,6,0,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64434 : Forces 13 101 10 [1,8,4,0,7,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step118714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118715⟩, True.intro⟩, step118716⟩, step118717⟩, True.intro⟩, step118718⟩, step118719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30429 : Forces 13 101 9 [1,8,4,0,7,0,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64434
  decide +kernel

theorem step30430 : Forces 13 101 9 [1,0,4,8,7,0,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(392,p 0x32c9894194c8314418820c31a3082),(294,p 0x32c989413447314318818c3162882),(294,p 0xcae4a504cf18c5122082),(393,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step64435 : Forces 13 101 10 [1,0,4,0,7,8,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step188845 : Forces 13 101 12 [1,9,4,0,7,8,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188846 : Forces 13 101 12 [1,9,4,11,7,8,0,6,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step276348 : Forces 13 101 13 [1,9,4,0,7,8,11,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step276349 : Forces 13 101 13 [1,9,4,12,7,8,11,6,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step445500 : Forces 13 101 17 [1,9,4,0,7,8,11,6,12,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445501 : Forces 13 101 17 [1,9,4,16,7,8,11,6,12,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step445502 : Forces 13 101 17 [1,9,4,0,7,8,11,6,12,16,2,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step434944 : Forces 13 101 16 [1,9,4,0,7,8,11,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step445500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410330 : Forces 13 101 15 [1,9,4,0,7,8,11,6,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step434944
  decide +kernel

theorem step361603 : Forces 13 101 14 [1,9,4,0,7,8,11,6,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410330
  decide +kernel

theorem step276350 : Forces 13 101 13 [1,9,4,0,7,8,11,6,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361603
  decide +kernel

theorem step276351 : Forces 13 101 13 [1,9,4,0,7,8,11,6,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step188847 : Forces 13 101 12 [1,9,4,0,7,8,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step276348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276350⟩, step276351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276352 : Forces 13 101 13 [1,9,4,0,7,8,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276353 : Forces 13 101 13 [1,9,4,12,7,8,0,6,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445503 : Forces 13 101 17 [1,9,4,0,7,8,12,6,11,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445504 : Forces 13 101 17 [1,9,4,16,7,8,12,6,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step445505 : Forces 13 101 17 [1,9,4,0,7,8,12,6,11,16,2,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step434945 : Forces 13 101 16 [1,9,4,0,7,8,12,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step445503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410331 : Forces 13 101 15 [1,9,4,0,7,8,12,6,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step434945
  decide +kernel

theorem step361604 : Forces 13 101 14 [1,9,4,0,7,8,12,6,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410331
  decide +kernel

theorem step276354 : Forces 13 101 13 [1,9,4,0,7,8,12,6,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361604
  decide +kernel

theorem step276355 : Forces 13 101 13 [1,9,4,0,7,8,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188848 : Forces 13 101 12 [1,9,4,0,7,8,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step276352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276353⟩, True.intro⟩, True.intro⟩, step276354⟩, True.intro⟩, True.intro⟩, step276355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188849 : Forces 13 101 12 [1,9,4,0,7,8,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118720 : Forces 13 101 11 [1,9,4,0,7,8,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step188845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188846⟩, True.intro⟩, True.intro⟩, step188847⟩, True.intro⟩, step188848⟩, step188849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64436 : Forces 13 101 10 [1,9,4,0,7,8,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118720
  decide +kernel

theorem step64437 : Forces 13 101 10 [1,0,4,9,7,8,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step64438 : Forces 13 101 10 [1,0,4,0,7,8,9,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step64439 : Forces 13 101 10 [1,0,4,0,7,8,0,6,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step118721 : Forces 13 101 11 [1,0,4,0,7,8,0,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step118722 : Forces 13 101 11 [1,10,4,0,7,8,0,6,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step118723 : Forces 13 101 11 [1,0,4,10,7,8,0,6,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step276356 : Forces 13 101 13 [1,0,4,0,7,8,10,6,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step276357 : Forces 13 101 13 [1,12,4,0,7,8,10,6,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step276358 : Forces 13 101 13 [1,0,4,12,7,8,10,6,0,9,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step276359 : Forces 13 101 13 [1,0,4,0,7,8,10,6,12,9,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step188850 : Forces 13 101 12 [1,0,4,0,7,8,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step276356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276357⟩, True.intro⟩, step276358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118724 : Forces 13 101 11 [1,0,4,0,7,8,10,6,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step188850
  decide +kernel

theorem step118725 : Forces 13 101 11 [1,0,4,0,7,8,0,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step64440 : Forces 13 101 10 [1,0,4,0,7,8,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step118721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118722⟩, True.intro⟩, step118723⟩, True.intro⟩, True.intro⟩, step118724⟩, True.intro⟩, step118725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30431 : Forces 13 101 9 [1,0,4,0,7,8,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64436⟩, True.intro⟩, step64437⟩, True.intro⟩, True.intro⟩, step64438⟩, True.intro⟩, step64439⟩, step64440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64441 : Forces 13 101 10 [1,0,4,0,7,0,8,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step64442 : Forces 13 101 10 [1,9,4,0,7,0,8,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step64443 : Forces 13 101 10 [1,0,4,9,7,0,8,6,0,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0624e44831439881cc3162882),(454,p 0x1964a4a04a4e448314398818c3162882),(455,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step118726 : Forces 13 101 11 [1,0,4,0,7,9,8,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step118727 : Forces 13 101 11 [1,10,4,0,7,9,8,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step118728 : Forces 13 101 11 [1,0,4,10,7,9,8,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step118729 : Forces 13 101 11 [1,0,4,0,7,9,8,6,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step118730 : Forces 13 101 11 [1,0,4,0,7,9,8,6,0,10,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c4a0624e25261292911c83162882),(1429,p 0xa92940b10830e1882),(357,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step64444 : Forces 13 101 10 [1,0,4,0,7,9,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step118726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118727⟩, True.intro⟩, step118728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118729⟩, step118730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118731 : Forces 13 101 11 [1,0,4,0,7,0,8,6,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118732 : Forces 13 101 11 [1,10,4,0,7,0,8,6,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step118733 : Forces 13 101 11 [1,0,4,10,7,0,8,6,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step118734 : Forces 13 101 11 [1,0,4,0,7,10,8,6,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118735 : Forces 13 101 11 [1,0,4,0,7,0,8,6,9,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64445 : Forces 13 101 10 [1,0,4,0,7,0,8,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step118731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118732⟩, True.intro⟩, step118733⟩, True.intro⟩, step118734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64446 : Forces 13 101 10 [1,0,4,0,7,0,8,6,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30432 : Forces 13 101 9 [1,0,4,0,7,0,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64442⟩, True.intro⟩, step64443⟩, True.intro⟩, step64444⟩, True.intro⟩, True.intro⟩, step64445⟩, step64446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64447 : Forces 13 101 10 [1,0,4,0,7,0,0,6,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step64448 : Forces 13 101 10 [1,9,4,0,7,0,0,6,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step64449 : Forces 13 101 10 [1,0,4,9,7,0,0,6,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c5209a6418a1cc4162882)] ?_
  decide +kernel

theorem step118736 : Forces 13 101 11 [1,0,4,0,7,9,0,6,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step118737 : Forces 13 101 11 [1,10,4,0,7,9,0,6,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step118738 : Forces 13 101 11 [1,0,4,10,7,9,0,6,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step118739 : Forces 13 101 11 [1,0,4,0,7,9,10,6,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step118740 : Forces 13 101 11 [1,0,4,0,7,9,0,6,8,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step64450 : Forces 13 101 10 [1,0,4,0,7,9,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step118736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118737⟩, True.intro⟩, step118738⟩, True.intro⟩, True.intro⟩, step118739⟩, True.intro⟩, True.intro⟩, step118740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118741 : Forces 13 101 11 [1,0,4,0,7,0,9,6,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118742 : Forces 13 101 11 [1,10,4,0,7,0,9,6,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step118743 : Forces 13 101 11 [1,0,4,10,7,0,9,6,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step118744 : Forces 13 101 11 [1,0,4,0,7,10,9,6,8,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118745 : Forces 13 101 11 [1,0,4,0,7,0,9,6,8,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64451 : Forces 13 101 10 [1,0,4,0,7,0,9,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step118741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118742⟩, True.intro⟩, step118743⟩, True.intro⟩, step118744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64452 : Forces 13 101 10 [1,0,4,0,7,0,0,6,8,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30433 : Forces 13 101 9 [1,0,4,0,7,0,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step64447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64448⟩, True.intro⟩, step64449⟩, True.intro⟩, step64450⟩, step64451⟩, True.intro⟩, True.intro⟩, step64452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64453 : Forces 13 101 10 [1,0,4,0,7,0,0,6,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step64454 : Forces 13 101 10 [1,9,4,0,7,0,0,6,0,8,2,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step64455 : Forces 13 101 10 [1,0,4,9,7,0,0,6,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step188851 : Forces 13 101 12 [1,0,4,0,7,9,0,6,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step188852 : Forces 13 101 12 [1,11,4,0,7,9,0,6,0,8,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step188853 : Forces 13 101 12 [1,0,4,11,7,9,0,6,0,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step276360 : Forces 13 101 13 [1,0,4,0,7,9,11,6,0,8,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step276361 : Forces 13 101 13 [1,12,4,0,7,9,11,6,0,8,2,3] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step276362 : Forces 13 101 13 [1,0,4,12,7,9,11,6,0,8,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step276363 : Forces 13 101 13 [1,0,4,0,7,9,11,6,12,8,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step188854 : Forces 13 101 12 [1,0,4,0,7,9,11,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step276360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276361⟩, True.intro⟩, step276362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188855 : Forces 13 101 12 [1,0,4,0,7,9,0,6,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step118746 : Forces 13 101 11 [1,0,4,0,7,9,0,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step188851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188852⟩, True.intro⟩, step188853⟩, True.intro⟩, True.intro⟩, step188854⟩, True.intro⟩, step188855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64456 : Forces 13 101 10 [1,0,4,0,7,9,0,6,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step118746
  decide +kernel

theorem step188856 : Forces 13 101 12 [1,0,4,0,7,0,9,6,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step188857 : Forces 13 101 12 [1,11,4,0,7,0,9,6,0,8,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step188858 : Forces 13 101 12 [1,0,4,11,7,0,9,6,0,8,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step276364 : Forces 13 101 13 [1,0,4,0,7,11,9,6,0,8,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step276365 : Forces 13 101 13 [1,12,4,0,7,11,9,6,0,8,2,3] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step276366 : Forces 13 101 13 [1,0,4,12,7,11,9,6,0,8,2,3] [] Required := by
  refine priced 10000 [(411,p 0x64c4a0524e2526162882),(222,p 0x64c4a04a4e2526162882),(126,p 0x325a502527162882),(159,p 0x2e52502527162882),(633,p 0x1325280e1882),(31,p 0x25290e1882)] ?_
  decide +kernel

theorem step276367 : Forces 13 101 13 [1,0,4,0,7,11,9,6,12,8,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step188859 : Forces 13 101 12 [1,0,4,0,7,11,9,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step276364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276365⟩, True.intro⟩, step276366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188860 : Forces 13 101 12 [1,0,4,0,7,0,9,6,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step118747 : Forces 13 101 11 [1,0,4,0,7,0,9,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step188856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188857⟩, True.intro⟩, step188858⟩, True.intro⟩, step188859⟩, True.intro⟩, True.intro⟩, step188860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64457 : Forces 13 101 10 [1,0,4,0,7,0,9,6,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step118747
  decide +kernel

theorem step64458 : Forces 13 101 10 [1,0,4,0,7,0,0,6,9,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30434 : Forces 13 101 9 [1,0,4,0,7,0,0,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step64453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64454⟩, True.intro⟩, step64455⟩, True.intro⟩, step64456⟩, step64457⟩, True.intro⟩, step64458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13976 : Forces 13 101 8 [1,0,4,0,7,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step30428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30429⟩, True.intro⟩, step30430⟩, True.intro⟩, step30431⟩, step30432⟩, True.intro⟩, step30433⟩, step30434⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
