import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62922 : Forces 13 101 10 [1,3,0,0,0,0,0,6,8,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step62923 : Forces 13 101 10 [1,3,9,0,0,0,0,6,8,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699e68a41852082902),(370,p 0x32629231482699e58a41842082102),(1111,p 0x1e6962108),(1111,p 0x79a294a)] ?_
  decide +kernel

theorem step116559 : Forces 13 101 11 [1,3,0,9,0,0,0,6,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step116560 : Forces 13 101 11 [1,3,10,9,0,0,0,6,8,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step185956 : Forces 13 101 12 [1,3,0,9,10,0,0,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step185957 : Forces 13 101 12 [1,3,11,9,10,0,0,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274342 : Forces 13 101 13 [1,3,0,9,10,11,0,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274343 : Forces 13 101 13 [1,3,12,9,10,11,0,6,8,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step360702 : Forces 13 101 14 [1,3,0,9,10,11,12,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360703 : Forces 13 101 14 [1,3,13,9,10,11,12,6,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step360704 : Forces 13 101 14 [1,3,0,9,10,11,12,6,8,13,2,5] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step274344 : Forces 13 101 13 [1,3,0,9,10,11,12,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274345 : Forces 13 101 13 [1,3,0,9,10,11,0,6,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185958 : Forces 13 101 12 [1,3,0,9,10,11,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274344⟩, True.intro⟩, True.intro⟩, step274345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274346 : Forces 13 101 13 [1,3,0,9,10,0,11,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274347 : Forces 13 101 13 [1,3,12,9,10,0,11,6,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360705 : Forces 13 101 14 [1,3,0,9,10,12,11,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360706 : Forces 13 101 14 [1,3,13,9,10,12,11,6,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step360707 : Forces 13 101 14 [1,3,0,9,10,12,11,6,8,13,2,5] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step274348 : Forces 13 101 13 [1,3,0,9,10,12,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274349 : Forces 13 101 13 [1,3,0,9,10,0,11,6,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185959 : Forces 13 101 12 [1,3,0,9,10,0,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274347⟩, True.intro⟩, True.intro⟩, step274348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185960 : Forces 13 101 12 [1,3,0,9,10,0,0,6,8,11,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step116561 : Forces 13 101 11 [1,3,0,9,10,0,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step185956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185957⟩, True.intro⟩, True.intro⟩, step185958⟩, step185959⟩, True.intro⟩, True.intro⟩, step185960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185961 : Forces 13 101 12 [1,3,0,9,0,10,0,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step185962 : Forces 13 101 12 [1,3,11,9,0,10,0,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274350 : Forces 13 101 13 [1,3,0,9,11,10,0,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274351 : Forces 13 101 13 [1,3,12,9,11,10,0,6,8,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step360708 : Forces 13 101 14 [1,3,0,9,11,10,12,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360709 : Forces 13 101 14 [1,3,13,9,11,10,12,6,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step360710 : Forces 13 101 14 [1,3,0,9,11,10,12,6,8,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274352 : Forces 13 101 13 [1,3,0,9,11,10,12,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274353 : Forces 13 101 13 [1,3,0,9,11,10,0,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step185963 : Forces 13 101 12 [1,3,0,9,11,10,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274352⟩, True.intro⟩, True.intro⟩, step274353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274354 : Forces 13 101 13 [1,3,0,9,0,10,11,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274355 : Forces 13 101 13 [1,3,12,9,0,10,11,6,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step274356 : Forces 13 101 13 [1,3,0,9,12,10,11,6,8,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274357 : Forces 13 101 13 [1,3,0,9,0,10,11,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step185964 : Forces 13 101 12 [1,3,0,9,0,10,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274355⟩, True.intro⟩, step274356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185965 : Forces 13 101 12 [1,3,0,9,0,10,0,6,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116562 : Forces 13 101 11 [1,3,0,9,0,10,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step185961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185962⟩, True.intro⟩, step185963⟩, True.intro⟩, step185964⟩, True.intro⟩, True.intro⟩, step185965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185966 : Forces 13 101 12 [1,3,0,9,0,0,10,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185967 : Forces 13 101 12 [1,3,11,9,0,0,10,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274358 : Forces 13 101 13 [1,3,0,9,11,0,10,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274359 : Forces 13 101 13 [1,3,12,9,11,0,10,6,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step360711 : Forces 13 101 14 [1,3,0,9,11,12,10,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360712 : Forces 13 101 14 [1,3,13,9,11,12,10,6,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360713 : Forces 13 101 14 [1,3,0,9,11,12,10,6,8,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274360 : Forces 13 101 13 [1,3,0,9,11,12,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274361 : Forces 13 101 13 [1,3,0,9,11,0,10,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step185968 : Forces 13 101 12 [1,3,0,9,11,0,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274359⟩, True.intro⟩, True.intro⟩, step274360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274362 : Forces 13 101 13 [1,3,0,9,0,11,10,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274363 : Forces 13 101 13 [1,3,12,9,0,11,10,6,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step274364 : Forces 13 101 13 [1,3,0,9,12,11,10,6,8,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274365 : Forces 13 101 13 [1,3,0,9,0,11,10,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step185969 : Forces 13 101 12 [1,3,0,9,0,11,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274363⟩, True.intro⟩, step274364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185970 : Forces 13 101 12 [1,3,0,9,0,0,10,6,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116563 : Forces 13 101 11 [1,3,0,9,0,0,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step185966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185967⟩, True.intro⟩, step185968⟩, step185969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116564 : Forces 13 101 11 [1,3,0,9,0,0,0,6,8,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step62924 : Forces 13 101 10 [1,3,0,9,0,0,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step116559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116560⟩, True.intro⟩, step116561⟩, step116562⟩, step116563⟩, True.intro⟩, True.intro⟩, step116564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116565 : Forces 13 101 11 [1,3,0,0,9,0,0,6,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step116566 : Forces 13 101 11 [1,3,10,0,9,0,0,6,8,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step185971 : Forces 13 101 12 [1,3,0,10,9,0,0,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step185972 : Forces 13 101 12 [1,3,11,10,9,0,0,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274366 : Forces 13 101 13 [1,3,0,10,9,11,0,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step360714 : Forces 13 101 14 [1,3,12,10,9,11,0,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step360715 : Forces 13 101 14 [1,3,12,10,9,11,13,6,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step360716 : Forces 13 101 14 [1,3,12,10,9,11,0,6,8,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274367 : Forces 13 101 13 [1,3,12,10,9,11,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360715⟩, True.intro⟩, True.intro⟩, step360716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360717 : Forces 13 101 14 [1,3,0,10,9,11,12,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360718 : Forces 13 101 14 [1,3,13,10,9,11,12,6,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step360719 : Forces 13 101 14 [1,3,0,10,9,11,12,6,8,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274368 : Forces 13 101 13 [1,3,0,10,9,11,12,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274369 : Forces 13 101 13 [1,3,0,10,9,11,0,6,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185973 : Forces 13 101 12 [1,3,0,10,9,11,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274368⟩, True.intro⟩, True.intro⟩, step274369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274370 : Forces 13 101 13 [1,3,0,10,9,0,11,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274371 : Forces 13 101 13 [1,3,12,10,9,0,11,6,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step360720 : Forces 13 101 14 [1,3,0,10,9,12,11,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360721 : Forces 13 101 14 [1,3,13,10,9,12,11,6,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360722 : Forces 13 101 14 [1,3,0,10,9,12,11,6,8,13,2,5] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step274372 : Forces 13 101 13 [1,3,0,10,9,12,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274373 : Forces 13 101 13 [1,3,0,10,9,0,11,6,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185974 : Forces 13 101 12 [1,3,0,10,9,0,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274371⟩, True.intro⟩, True.intro⟩, step274372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185975 : Forces 13 101 12 [1,3,0,10,9,0,0,6,8,11,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step116567 : Forces 13 101 11 [1,3,0,10,9,0,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step185971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185972⟩, True.intro⟩, True.intro⟩, step185973⟩, step185974⟩, True.intro⟩, True.intro⟩, step185975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185976 : Forces 13 101 12 [1,3,0,0,9,10,0,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step185977 : Forces 13 101 12 [1,3,11,0,9,10,0,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274374 : Forces 13 101 13 [1,3,0,11,9,10,0,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step360723 : Forces 13 101 14 [1,3,12,11,9,10,0,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step360724 : Forces 13 101 14 [1,3,12,11,9,10,13,6,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360725 : Forces 13 101 14 [1,3,12,11,9,10,0,6,8,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274375 : Forces 13 101 13 [1,3,12,11,9,10,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360724⟩, True.intro⟩, True.intro⟩, step360725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360726 : Forces 13 101 14 [1,3,0,11,9,10,12,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360727 : Forces 13 101 14 [1,3,13,11,9,10,12,6,8,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360728 : Forces 13 101 14 [1,3,0,11,9,10,12,6,8,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274376 : Forces 13 101 13 [1,3,0,11,9,10,12,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274377 : Forces 13 101 13 [1,3,0,11,9,10,0,6,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185978 : Forces 13 101 12 [1,3,0,11,9,10,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274376⟩, True.intro⟩, True.intro⟩, step274377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274378 : Forces 13 101 13 [1,3,0,0,9,10,11,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360729 : Forces 13 101 14 [1,3,12,0,9,10,11,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360730 : Forces 13 101 14 [1,3,12,13,9,10,11,6,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step360731 : Forces 13 101 14 [1,3,12,0,9,10,11,6,8,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step274379 : Forces 13 101 13 [1,3,12,0,9,10,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274380 : Forces 13 101 13 [1,3,0,12,9,10,11,6,8,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274381 : Forces 13 101 13 [1,3,0,0,9,10,11,6,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185979 : Forces 13 101 12 [1,3,0,0,9,10,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274379⟩, step274380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185980 : Forces 13 101 12 [1,3,0,0,9,10,0,6,8,11,2,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step116568 : Forces 13 101 11 [1,3,0,0,9,10,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step185976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185977⟩, step185978⟩, True.intro⟩, True.intro⟩, step185979⟩, True.intro⟩, True.intro⟩, step185980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185981 : Forces 13 101 12 [1,3,0,0,9,0,10,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step185982 : Forces 13 101 12 [1,3,11,0,9,0,10,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274382 : Forces 13 101 13 [1,3,0,11,9,0,10,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274383 : Forces 13 101 13 [1,3,12,11,9,0,10,6,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360732 : Forces 13 101 14 [1,3,0,11,9,12,10,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360733 : Forces 13 101 14 [1,3,13,11,9,12,10,6,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step360734 : Forces 13 101 14 [1,3,0,11,9,12,10,6,8,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274384 : Forces 13 101 13 [1,3,0,11,9,12,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274385 : Forces 13 101 13 [1,3,0,11,9,0,10,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step185983 : Forces 13 101 12 [1,3,0,11,9,0,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274383⟩, True.intro⟩, True.intro⟩, step274384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274386 : Forces 13 101 13 [1,3,0,0,9,11,10,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274387 : Forces 13 101 13 [1,3,12,0,9,11,10,6,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step274388 : Forces 13 101 13 [1,3,0,12,9,11,10,6,8,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274389 : Forces 13 101 13 [1,3,0,0,9,11,10,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step185984 : Forces 13 101 12 [1,3,0,0,9,11,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274387⟩, step274388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185985 : Forces 13 101 12 [1,3,0,0,9,0,10,6,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116569 : Forces 13 101 11 [1,3,0,0,9,0,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step185981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185982⟩, step185983⟩, True.intro⟩, step185984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116570 : Forces 13 101 11 [1,3,0,0,9,0,0,6,8,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62925 : Forces 13 101 10 [1,3,0,0,9,0,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step116565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116566⟩, step116567⟩, True.intro⟩, step116568⟩, step116569⟩, True.intro⟩, True.intro⟩, step116570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116571 : Forces 13 101 11 [1,3,0,0,0,9,0,6,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step116572 : Forces 13 101 11 [1,3,10,0,0,9,0,6,8,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step185986 : Forces 13 101 12 [1,3,0,10,0,9,0,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step185987 : Forces 13 101 12 [1,3,11,10,0,9,0,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274390 : Forces 13 101 13 [1,3,0,10,11,9,0,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step360735 : Forces 13 101 14 [1,3,12,10,11,9,0,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step360736 : Forces 13 101 14 [1,3,12,10,11,9,13,6,8,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360737 : Forces 13 101 14 [1,3,12,10,11,9,0,6,8,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274391 : Forces 13 101 13 [1,3,12,10,11,9,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360736⟩, True.intro⟩, True.intro⟩, step360737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274392 : Forces 13 101 13 [1,3,0,10,11,9,12,6,8,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274393 : Forces 13 101 13 [1,3,0,10,11,9,0,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step185988 : Forces 13 101 12 [1,3,0,10,11,9,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274392⟩, True.intro⟩, True.intro⟩, step274393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274394 : Forces 13 101 13 [1,3,0,10,0,9,11,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274395 : Forces 13 101 13 [1,3,12,10,0,9,11,6,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step360738 : Forces 13 101 14 [1,3,0,10,12,9,11,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360739 : Forces 13 101 14 [1,3,13,10,12,9,11,6,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360740 : Forces 13 101 14 [1,3,0,10,12,9,11,6,8,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274396 : Forces 13 101 13 [1,3,0,10,12,9,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274397 : Forces 13 101 13 [1,3,0,10,0,9,11,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step185989 : Forces 13 101 12 [1,3,0,10,0,9,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274395⟩, True.intro⟩, step274396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185990 : Forces 13 101 12 [1,3,0,10,0,9,0,6,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116573 : Forces 13 101 11 [1,3,0,10,0,9,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step185986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185987⟩, True.intro⟩, step185988⟩, True.intro⟩, step185989⟩, True.intro⟩, True.intro⟩, step185990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185991 : Forces 13 101 12 [1,3,0,0,10,9,0,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step185992 : Forces 13 101 12 [1,3,11,0,10,9,0,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274398 : Forces 13 101 13 [1,3,0,11,10,9,0,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step360741 : Forces 13 101 14 [1,3,12,11,10,9,0,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step360742 : Forces 13 101 14 [1,3,12,11,10,9,13,6,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360743 : Forces 13 101 14 [1,3,12,11,10,9,0,6,8,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step274399 : Forces 13 101 13 [1,3,12,11,10,9,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360742⟩, True.intro⟩, True.intro⟩, step360743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274400 : Forces 13 101 13 [1,3,0,11,10,9,12,6,8,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274401 : Forces 13 101 13 [1,3,0,11,10,9,0,6,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185993 : Forces 13 101 12 [1,3,0,11,10,9,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274400⟩, True.intro⟩, True.intro⟩, step274401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274402 : Forces 13 101 13 [1,3,0,0,10,9,11,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360744 : Forces 13 101 14 [1,3,12,0,10,9,11,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360745 : Forces 13 101 14 [1,3,12,13,10,9,11,6,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step360746 : Forces 13 101 14 [1,3,12,0,10,9,11,6,8,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274403 : Forces 13 101 13 [1,3,12,0,10,9,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360747 : Forces 13 101 14 [1,3,0,12,10,9,11,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360748 : Forces 13 101 14 [1,3,13,12,10,9,11,6,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step360749 : Forces 13 101 14 [1,3,0,12,10,9,11,6,8,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274404 : Forces 13 101 13 [1,3,0,12,10,9,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274405 : Forces 13 101 13 [1,3,0,0,10,9,11,6,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185994 : Forces 13 101 12 [1,3,0,0,10,9,11,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274403⟩, step274404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185995 : Forces 13 101 12 [1,3,0,0,10,9,0,6,8,11,2,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step116574 : Forces 13 101 11 [1,3,0,0,10,9,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step185991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185992⟩, step185993⟩, True.intro⟩, True.intro⟩, step185994⟩, True.intro⟩, True.intro⟩, step185995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185996 : Forces 13 101 12 [1,3,0,0,0,9,10,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185997 : Forces 13 101 12 [1,3,11,0,0,9,10,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274406 : Forces 13 101 13 [1,3,0,11,0,9,10,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274407 : Forces 13 101 13 [1,3,12,11,0,9,10,6,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360750 : Forces 13 101 14 [1,3,0,11,12,9,10,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360751 : Forces 13 101 14 [1,3,13,11,12,9,10,6,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step360752 : Forces 13 101 14 [1,3,0,11,12,9,10,6,8,13,2,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step274408 : Forces 13 101 13 [1,3,0,11,12,9,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274409 : Forces 13 101 13 [1,3,0,11,0,9,10,6,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185998 : Forces 13 101 12 [1,3,0,11,0,9,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274407⟩, True.intro⟩, step274408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274410 : Forces 13 101 13 [1,3,0,0,11,9,10,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274411 : Forces 13 101 13 [1,3,12,0,11,9,10,6,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360753 : Forces 13 101 14 [1,3,0,12,11,9,10,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360754 : Forces 13 101 14 [1,3,13,12,11,9,10,6,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360755 : Forces 13 101 14 [1,3,0,12,11,9,10,6,8,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274412 : Forces 13 101 13 [1,3,0,12,11,9,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274413 : Forces 13 101 13 [1,3,0,0,11,9,10,6,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185999 : Forces 13 101 12 [1,3,0,0,11,9,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274411⟩, step274412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186000 : Forces 13 101 12 [1,3,0,0,0,9,10,6,8,11,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step116575 : Forces 13 101 11 [1,3,0,0,0,9,10,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step185996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185997⟩, step185998⟩, step185999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116576 : Forces 13 101 11 [1,3,0,0,0,9,0,6,8,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62926 : Forces 13 101 10 [1,3,0,0,0,9,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step116571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116572⟩, step116573⟩, step116574⟩, True.intro⟩, step116575⟩, True.intro⟩, True.intro⟩, step116576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116577 : Forces 13 101 11 [1,3,0,0,0,0,9,6,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step116578 : Forces 13 101 11 [1,3,10,0,0,0,9,6,8,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step186001 : Forces 13 101 12 [1,3,0,10,0,0,9,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186002 : Forces 13 101 12 [1,3,11,10,0,0,9,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274414 : Forces 13 101 13 [1,3,0,10,11,0,9,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274415 : Forces 13 101 13 [1,3,12,10,11,0,9,6,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step274416 : Forces 13 101 13 [1,3,0,10,11,12,9,6,8,0,2,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step274417 : Forces 13 101 13 [1,3,0,10,11,0,9,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186003 : Forces 13 101 12 [1,3,0,10,11,0,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274415⟩, True.intro⟩, True.intro⟩, step274416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274418 : Forces 13 101 13 [1,3,0,10,0,11,9,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274419 : Forces 13 101 13 [1,3,12,10,0,11,9,6,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step274420 : Forces 13 101 13 [1,3,0,10,12,11,9,6,8,0,2,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step274421 : Forces 13 101 13 [1,3,0,10,0,11,9,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186004 : Forces 13 101 12 [1,3,0,10,0,11,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274419⟩, True.intro⟩, step274420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186005 : Forces 13 101 12 [1,3,0,10,0,0,9,6,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116579 : Forces 13 101 11 [1,3,0,10,0,0,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step186001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186002⟩, True.intro⟩, step186003⟩, step186004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186006 : Forces 13 101 12 [1,3,0,0,10,0,9,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step186007 : Forces 13 101 12 [1,3,11,0,10,0,9,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274422 : Forces 13 101 13 [1,3,0,11,10,0,9,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274423 : Forces 13 101 13 [1,3,12,11,10,0,9,6,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step274424 : Forces 13 101 13 [1,3,0,11,10,12,9,6,8,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274425 : Forces 13 101 13 [1,3,0,11,10,0,9,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186008 : Forces 13 101 12 [1,3,0,11,10,0,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274423⟩, True.intro⟩, True.intro⟩, step274424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274426 : Forces 13 101 13 [1,3,0,0,10,11,9,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274427 : Forces 13 101 13 [1,3,12,0,10,11,9,6,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step360756 : Forces 13 101 14 [1,3,0,12,10,11,9,6,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step450557 : Forces 13 101 19 [1,3,13,12,10,11,9,6,8,0,2,5] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450558 : Forces 13 101 19 [1,3,13,12,10,11,9,6,8,18,2,5] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step449468 : Forces 13 101 18 [1,3,13,12,10,11,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step450557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445359 : Forces 13 101 17 [1,3,13,12,10,11,9,6,8,0,2,5] [] Required := by
  refine advance 0 3 ?_ step449468
  decide +kernel

theorem step434685 : Forces 13 101 16 [1,3,13,12,10,11,9,6,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step445359
  decide +kernel

theorem step409749 : Forces 13 101 15 [1,3,13,12,10,11,9,6,8,0,2,5] [] Required := by
  refine advance 6 8 ?_ step434685
  decide +kernel

theorem step360757 : Forces 13 101 14 [1,3,13,12,10,11,9,6,8,0,2,5] [] Required := by
  refine advance 7 9 ?_ step409749
  decide +kernel

theorem step360758 : Forces 13 101 14 [1,3,0,12,10,11,9,6,8,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274428 : Forces 13 101 13 [1,3,0,12,10,11,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step360756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274429 : Forces 13 101 13 [1,3,0,0,10,11,9,6,8,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186009 : Forces 13 101 12 [1,3,0,0,10,11,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274427⟩, step274428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186010 : Forces 13 101 12 [1,3,0,0,10,0,9,6,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116580 : Forces 13 101 11 [1,3,0,0,10,0,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step186006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186007⟩, step186008⟩, True.intro⟩, step186009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186011 : Forces 13 101 12 [1,3,0,0,0,10,9,6,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step186012 : Forces 13 101 12 [1,3,11,0,0,10,9,6,8,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274430 : Forces 13 101 13 [1,3,0,11,0,10,9,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274431 : Forces 13 101 13 [1,3,12,11,0,10,9,6,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step274432 : Forces 13 101 13 [1,3,0,11,12,10,9,6,8,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step274433 : Forces 13 101 13 [1,3,0,11,0,10,9,6,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186013 : Forces 13 101 12 [1,3,0,11,0,10,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274431⟩, True.intro⟩, step274432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274434 : Forces 13 101 13 [1,3,0,0,11,10,9,6,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274435 : Forces 13 101 13 [1,3,12,0,11,10,9,6,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step274436 : Forces 13 101 13 [1,3,0,12,11,10,9,6,8,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step274437 : Forces 13 101 13 [1,3,0,0,11,10,9,6,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186014 : Forces 13 101 12 [1,3,0,0,11,10,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step274434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274435⟩, step274436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186015 : Forces 13 101 12 [1,3,0,0,0,10,9,6,8,11,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step116581 : Forces 13 101 11 [1,3,0,0,0,10,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step186011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186012⟩, step186013⟩, step186014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116582 : Forces 13 101 11 [1,3,0,0,0,0,9,6,8,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step62927 : Forces 13 101 10 [1,3,0,0,0,0,9,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step116577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116578⟩, step116579⟩, step116580⟩, step116581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62928 : Forces 13 101 10 [1,3,0,0,0,0,0,6,8,9,2,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step29530 : Forces 13 101 9 [1,3,0,0,0,0,0,6,8,0,2,5] [] Required := by
  refine splitGap ?_ step62922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62923⟩, step62924⟩, step62925⟩, step62926⟩, step62927⟩, True.intro⟩, True.intro⟩, step62928⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
