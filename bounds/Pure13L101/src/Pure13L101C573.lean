import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62964 : Forces 13 101 10 [1,3,0,0,0,0,0,8,6,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step62965 : Forces 13 101 10 [1,3,9,0,0,0,0,8,6,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699e68a41852082902),(370,p 0x32629231482699e58a41842082102),(1111,p 0x1e6962108),(1111,p 0x79a294a)] ?_
  decide +kernel

theorem step116694 : Forces 13 101 11 [1,3,0,9,0,0,0,8,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step116695 : Forces 13 101 11 [1,3,10,9,0,0,0,8,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step186334 : Forces 13 101 12 [1,3,0,9,10,0,0,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step186335 : Forces 13 101 12 [1,3,11,9,10,0,0,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274856 : Forces 13 101 13 [1,3,0,9,10,11,0,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274857 : Forces 13 101 13 [1,3,12,9,10,11,0,8,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step360933 : Forces 13 101 14 [1,3,0,9,10,11,12,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360934 : Forces 13 101 14 [1,3,13,9,10,11,12,8,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step360935 : Forces 13 101 14 [1,3,0,9,10,11,12,8,6,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step274858 : Forces 13 101 13 [1,3,0,9,10,11,12,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274859 : Forces 13 101 13 [1,3,0,9,10,11,0,8,6,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step186336 : Forces 13 101 12 [1,3,0,9,10,11,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274858⟩, True.intro⟩, True.intro⟩, step274859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186337 : Forces 13 101 12 [1,3,0,9,10,0,11,8,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step186338 : Forces 13 101 12 [1,3,0,9,10,0,0,8,6,11,2,5] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step116696 : Forces 13 101 11 [1,3,0,9,10,0,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186335⟩, True.intro⟩, True.intro⟩, step186336⟩, step186337⟩, True.intro⟩, True.intro⟩, step186338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186339 : Forces 13 101 12 [1,3,0,9,0,10,0,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186340 : Forces 13 101 12 [1,3,11,9,0,10,0,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274860 : Forces 13 101 13 [1,3,0,9,11,10,0,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274861 : Forces 13 101 13 [1,3,12,9,11,10,0,8,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step274862 : Forces 13 101 13 [1,3,0,9,11,10,12,8,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step274863 : Forces 13 101 13 [1,3,0,9,11,10,0,8,6,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186341 : Forces 13 101 12 [1,3,0,9,11,10,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274862⟩, True.intro⟩, True.intro⟩, step274863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274864 : Forces 13 101 13 [1,3,0,9,0,10,11,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274865 : Forces 13 101 13 [1,3,12,9,0,10,11,8,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step274866 : Forces 13 101 13 [1,3,0,9,12,10,11,8,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274867 : Forces 13 101 13 [1,3,0,9,0,10,11,8,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step186342 : Forces 13 101 12 [1,3,0,9,0,10,11,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274865⟩, True.intro⟩, step274866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186343 : Forces 13 101 12 [1,3,0,9,0,10,0,8,6,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116697 : Forces 13 101 11 [1,3,0,9,0,10,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186340⟩, True.intro⟩, step186341⟩, True.intro⟩, step186342⟩, True.intro⟩, True.intro⟩, step186343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186344 : Forces 13 101 12 [1,3,0,9,0,0,10,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186345 : Forces 13 101 12 [1,3,11,9,0,0,10,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274868 : Forces 13 101 13 [1,3,0,9,11,0,10,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274869 : Forces 13 101 13 [1,3,12,9,11,0,10,8,6,0,2,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step360936 : Forces 13 101 14 [1,3,0,9,11,12,10,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360937 : Forces 13 101 14 [1,3,13,9,11,12,10,8,6,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360938 : Forces 13 101 14 [1,3,0,9,11,12,10,8,6,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274870 : Forces 13 101 13 [1,3,0,9,11,12,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274871 : Forces 13 101 13 [1,3,0,9,11,0,10,8,6,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186346 : Forces 13 101 12 [1,3,0,9,11,0,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274869⟩, True.intro⟩, True.intro⟩, step274870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274872 : Forces 13 101 13 [1,3,0,9,0,11,10,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274873 : Forces 13 101 13 [1,3,12,9,0,11,10,8,6,0,2,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step274874 : Forces 13 101 13 [1,3,0,9,12,11,10,8,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274875 : Forces 13 101 13 [1,3,0,9,0,11,10,8,6,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186347 : Forces 13 101 12 [1,3,0,9,0,11,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274873⟩, True.intro⟩, step274874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186348 : Forces 13 101 12 [1,3,0,9,0,0,10,8,6,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116698 : Forces 13 101 11 [1,3,0,9,0,0,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186345⟩, True.intro⟩, step186346⟩, step186347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116699 : Forces 13 101 11 [1,3,0,9,0,0,0,8,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step62966 : Forces 13 101 10 [1,3,0,9,0,0,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step116694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116695⟩, True.intro⟩, step116696⟩, step116697⟩, step116698⟩, True.intro⟩, True.intro⟩, step116699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116700 : Forces 13 101 11 [1,3,0,0,9,0,0,8,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step116701 : Forces 13 101 11 [1,3,10,0,9,0,0,8,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step186349 : Forces 13 101 12 [1,3,0,10,9,0,0,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step186350 : Forces 13 101 12 [1,3,11,10,9,0,0,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274876 : Forces 13 101 13 [1,3,0,10,9,11,0,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274877 : Forces 13 101 13 [1,3,12,10,9,11,0,8,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939839ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step274878 : Forces 13 101 13 [1,3,0,10,9,11,12,8,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274879 : Forces 13 101 13 [1,3,0,10,9,11,0,8,6,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step186351 : Forces 13 101 12 [1,3,0,10,9,11,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274878⟩, True.intro⟩, True.intro⟩, step274879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186352 : Forces 13 101 12 [1,3,0,10,9,0,11,8,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step186353 : Forces 13 101 12 [1,3,0,10,9,0,0,8,6,11,2,5] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step116702 : Forces 13 101 11 [1,3,0,10,9,0,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186350⟩, True.intro⟩, True.intro⟩, step186351⟩, step186352⟩, True.intro⟩, True.intro⟩, step186353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186354 : Forces 13 101 12 [1,3,0,0,9,10,0,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step186355 : Forces 13 101 12 [1,3,11,0,9,10,0,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274880 : Forces 13 101 13 [1,3,0,11,9,10,0,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step360939 : Forces 13 101 14 [1,3,12,11,9,10,0,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step360940 : Forces 13 101 14 [1,3,12,11,9,10,13,8,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360941 : Forces 13 101 14 [1,3,12,11,9,10,0,8,6,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274881 : Forces 13 101 13 [1,3,12,11,9,10,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360940⟩, True.intro⟩, True.intro⟩, step360941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274882 : Forces 13 101 13 [1,3,0,11,9,10,12,8,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step274883 : Forces 13 101 13 [1,3,0,11,9,10,0,8,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186356 : Forces 13 101 12 [1,3,0,11,9,10,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274882⟩, True.intro⟩, True.intro⟩, step274883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186357 : Forces 13 101 12 [1,3,0,0,9,10,11,8,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step186358 : Forces 13 101 12 [1,3,0,0,9,10,0,8,6,11,2,5] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step116703 : Forces 13 101 11 [1,3,0,0,9,10,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186355⟩, step186356⟩, True.intro⟩, True.intro⟩, step186357⟩, True.intro⟩, True.intro⟩, step186358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186359 : Forces 13 101 12 [1,3,0,0,9,0,10,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step186360 : Forces 13 101 12 [1,3,11,0,9,0,10,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274884 : Forces 13 101 13 [1,3,0,11,9,0,10,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step360942 : Forces 13 101 14 [1,3,12,11,9,0,10,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step360943 : Forces 13 101 14 [1,3,12,11,9,13,10,8,6,0,2,5] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step360944 : Forces 13 101 14 [1,3,12,11,9,0,10,8,6,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274885 : Forces 13 101 13 [1,3,12,11,9,0,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360945 : Forces 13 101 14 [1,3,0,11,9,12,10,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360946 : Forces 13 101 14 [1,3,13,11,9,12,10,8,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step360947 : Forces 13 101 14 [1,3,0,11,9,12,10,8,6,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274886 : Forces 13 101 13 [1,3,0,11,9,12,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274887 : Forces 13 101 13 [1,3,0,11,9,0,10,8,6,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186361 : Forces 13 101 12 [1,3,0,11,9,0,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274885⟩, True.intro⟩, True.intro⟩, step274886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274888 : Forces 13 101 13 [1,3,0,0,9,11,10,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360948 : Forces 13 101 14 [1,3,12,0,9,11,10,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360949 : Forces 13 101 14 [1,3,12,13,9,11,10,8,6,0,2,5] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step360950 : Forces 13 101 14 [1,3,12,0,9,11,10,8,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274889 : Forces 13 101 13 [1,3,12,0,9,11,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274890 : Forces 13 101 13 [1,3,0,12,9,11,10,8,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274891 : Forces 13 101 13 [1,3,0,0,9,11,10,8,6,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186362 : Forces 13 101 12 [1,3,0,0,9,11,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274889⟩, step274890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186363 : Forces 13 101 12 [1,3,0,0,9,0,10,8,6,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116704 : Forces 13 101 11 [1,3,0,0,9,0,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186360⟩, step186361⟩, True.intro⟩, step186362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116705 : Forces 13 101 11 [1,3,0,0,9,0,0,8,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62967 : Forces 13 101 10 [1,3,0,0,9,0,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step116700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116701⟩, step116702⟩, True.intro⟩, step116703⟩, step116704⟩, True.intro⟩, True.intro⟩, step116705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116706 : Forces 13 101 11 [1,3,0,0,0,9,0,8,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step116707 : Forces 13 101 11 [1,3,10,0,0,9,0,8,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step186364 : Forces 13 101 12 [1,3,0,10,0,9,0,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186365 : Forces 13 101 12 [1,3,11,10,0,9,0,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274892 : Forces 13 101 13 [1,3,0,10,11,9,0,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step360951 : Forces 13 101 14 [1,3,12,10,11,9,0,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step360952 : Forces 13 101 14 [1,3,12,10,11,9,13,8,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step360953 : Forces 13 101 14 [1,3,12,10,11,9,0,8,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274893 : Forces 13 101 13 [1,3,12,10,11,9,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360952⟩, True.intro⟩, True.intro⟩, step360953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274894 : Forces 13 101 13 [1,3,0,10,11,9,12,8,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274895 : Forces 13 101 13 [1,3,0,10,11,9,0,8,6,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186366 : Forces 13 101 12 [1,3,0,10,11,9,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274894⟩, True.intro⟩, True.intro⟩, step274895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274896 : Forces 13 101 13 [1,3,0,10,0,9,11,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274897 : Forces 13 101 13 [1,3,12,10,0,9,11,8,6,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step360954 : Forces 13 101 14 [1,3,0,10,12,9,11,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step434730 : Forces 13 101 16 [1,3,13,10,12,9,11,8,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step434731 : Forces 13 101 16 [1,3,13,10,12,9,11,8,6,15,2,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step409810 : Forces 13 101 15 [1,3,13,10,12,9,11,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step434730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360955 : Forces 13 101 14 [1,3,13,10,12,9,11,8,6,0,2,5] [] Required := by
  refine advance 7 9 ?_ step409810
  decide +kernel

theorem step360956 : Forces 13 101 14 [1,3,0,10,12,9,11,8,6,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274898 : Forces 13 101 13 [1,3,0,10,12,9,11,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274899 : Forces 13 101 13 [1,3,0,10,0,9,11,8,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step186367 : Forces 13 101 12 [1,3,0,10,0,9,11,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274897⟩, True.intro⟩, step274898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186368 : Forces 13 101 12 [1,3,0,10,0,9,0,8,6,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116708 : Forces 13 101 11 [1,3,0,10,0,9,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186365⟩, True.intro⟩, step186366⟩, True.intro⟩, step186367⟩, True.intro⟩, True.intro⟩, step186368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186369 : Forces 13 101 12 [1,3,0,0,10,9,0,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step186370 : Forces 13 101 12 [1,3,11,0,10,9,0,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274900 : Forces 13 101 13 [1,3,0,11,10,9,0,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step360957 : Forces 13 101 14 [1,3,12,11,10,9,0,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step360958 : Forces 13 101 14 [1,3,12,11,10,9,13,8,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360959 : Forces 13 101 14 [1,3,12,11,10,9,0,8,6,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step274901 : Forces 13 101 13 [1,3,12,11,10,9,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360958⟩, True.intro⟩, True.intro⟩, step360959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274902 : Forces 13 101 13 [1,3,0,11,10,9,12,8,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274903 : Forces 13 101 13 [1,3,0,11,10,9,0,8,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186371 : Forces 13 101 12 [1,3,0,11,10,9,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274902⟩, True.intro⟩, True.intro⟩, step274903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186372 : Forces 13 101 12 [1,3,0,0,10,9,11,8,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step186373 : Forces 13 101 12 [1,3,0,0,10,9,0,8,6,11,2,5] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step116709 : Forces 13 101 11 [1,3,0,0,10,9,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186370⟩, step186371⟩, True.intro⟩, True.intro⟩, step186372⟩, True.intro⟩, True.intro⟩, step186373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186374 : Forces 13 101 12 [1,3,0,0,0,9,10,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step186375 : Forces 13 101 12 [1,3,11,0,0,9,10,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274904 : Forces 13 101 13 [1,3,0,11,0,9,10,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274905 : Forces 13 101 13 [1,3,12,11,0,9,10,8,6,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step360960 : Forces 13 101 14 [1,3,0,11,12,9,10,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360961 : Forces 13 101 14 [1,3,13,11,12,9,10,8,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step360962 : Forces 13 101 14 [1,3,0,11,12,9,10,8,6,13,2,5] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step274906 : Forces 13 101 13 [1,3,0,11,12,9,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274907 : Forces 13 101 13 [1,3,0,11,0,9,10,8,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186376 : Forces 13 101 12 [1,3,0,11,0,9,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274905⟩, True.intro⟩, step274906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274908 : Forces 13 101 13 [1,3,0,0,11,9,10,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360963 : Forces 13 101 14 [1,3,12,0,11,9,10,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360964 : Forces 13 101 14 [1,3,12,13,11,9,10,8,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step360965 : Forces 13 101 14 [1,3,12,0,11,9,10,8,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274909 : Forces 13 101 13 [1,3,12,0,11,9,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360966 : Forces 13 101 14 [1,3,0,12,11,9,10,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step434732 : Forces 13 101 16 [1,3,13,12,11,9,10,8,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step434733 : Forces 13 101 16 [1,3,13,12,11,9,10,8,6,15,2,5] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step409811 : Forces 13 101 15 [1,3,13,12,11,9,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step434732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360967 : Forces 13 101 14 [1,3,13,12,11,9,10,8,6,0,2,5] [] Required := by
  refine advance 7 9 ?_ step409811
  decide +kernel

theorem step360968 : Forces 13 101 14 [1,3,0,12,11,9,10,8,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274910 : Forces 13 101 13 [1,3,0,12,11,9,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274911 : Forces 13 101 13 [1,3,0,0,11,9,10,8,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186377 : Forces 13 101 12 [1,3,0,0,11,9,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274909⟩, step274910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186378 : Forces 13 101 12 [1,3,0,0,0,9,10,8,6,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116710 : Forces 13 101 11 [1,3,0,0,0,9,10,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186375⟩, step186376⟩, step186377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116711 : Forces 13 101 11 [1,3,0,0,0,9,0,8,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62968 : Forces 13 101 10 [1,3,0,0,0,9,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step116706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116707⟩, step116708⟩, step116709⟩, True.intro⟩, step116710⟩, True.intro⟩, True.intro⟩, step116711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116712 : Forces 13 101 11 [1,3,0,0,0,0,9,8,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step116713 : Forces 13 101 11 [1,3,10,0,0,0,9,8,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step186379 : Forces 13 101 12 [1,3,0,10,0,0,9,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186380 : Forces 13 101 12 [1,3,11,10,0,0,9,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274912 : Forces 13 101 13 [1,3,0,10,11,0,9,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step360969 : Forces 13 101 14 [1,3,12,10,11,0,9,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step360970 : Forces 13 101 14 [1,3,12,10,11,13,9,8,6,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360971 : Forces 13 101 14 [1,3,12,10,11,0,9,8,6,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step274913 : Forces 13 101 13 [1,3,12,10,11,0,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274914 : Forces 13 101 13 [1,3,0,10,11,12,9,8,6,0,2,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step274915 : Forces 13 101 13 [1,3,0,10,11,0,9,8,6,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186381 : Forces 13 101 12 [1,3,0,10,11,0,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274913⟩, True.intro⟩, True.intro⟩, step274914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274916 : Forces 13 101 13 [1,3,0,10,0,11,9,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step360972 : Forces 13 101 14 [1,3,12,10,0,11,9,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step360973 : Forces 13 101 14 [1,3,12,10,13,11,9,8,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step360974 : Forces 13 101 14 [1,3,12,10,0,11,9,8,6,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274917 : Forces 13 101 13 [1,3,12,10,0,11,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274918 : Forces 13 101 13 [1,3,0,10,12,11,9,8,6,0,2,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step274919 : Forces 13 101 13 [1,3,0,10,0,11,9,8,6,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186382 : Forces 13 101 12 [1,3,0,10,0,11,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274917⟩, True.intro⟩, step274918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186383 : Forces 13 101 12 [1,3,0,10,0,0,9,8,6,11,2,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step116714 : Forces 13 101 11 [1,3,0,10,0,0,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186380⟩, True.intro⟩, step186381⟩, step186382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186384 : Forces 13 101 12 [1,3,0,0,10,0,9,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step186385 : Forces 13 101 12 [1,3,11,0,10,0,9,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274920 : Forces 13 101 13 [1,3,0,11,10,0,9,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274921 : Forces 13 101 13 [1,3,12,11,10,0,9,8,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step274922 : Forces 13 101 13 [1,3,0,11,10,12,9,8,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step274923 : Forces 13 101 13 [1,3,0,11,10,0,9,8,6,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186386 : Forces 13 101 12 [1,3,0,11,10,0,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274921⟩, True.intro⟩, True.intro⟩, step274922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274924 : Forces 13 101 13 [1,3,0,0,10,11,9,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360975 : Forces 13 101 14 [1,3,12,0,10,11,9,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360976 : Forces 13 101 14 [1,3,12,13,10,11,9,8,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step360977 : Forces 13 101 14 [1,3,12,0,10,11,9,8,6,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274925 : Forces 13 101 13 [1,3,12,0,10,11,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360978 : Forces 13 101 14 [1,3,0,12,10,11,9,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360979 : Forces 13 101 14 [1,3,13,12,10,11,9,8,6,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360980 : Forces 13 101 14 [1,3,0,12,10,11,9,8,6,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274926 : Forces 13 101 13 [1,3,0,12,10,11,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274927 : Forces 13 101 13 [1,3,0,0,10,11,9,8,6,12,2,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186387 : Forces 13 101 12 [1,3,0,0,10,11,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274925⟩, step274926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186388 : Forces 13 101 12 [1,3,0,0,10,0,9,8,6,11,2,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step116715 : Forces 13 101 11 [1,3,0,0,10,0,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186385⟩, step186386⟩, True.intro⟩, step186387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186389 : Forces 13 101 12 [1,3,0,0,0,10,9,8,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step186390 : Forces 13 101 12 [1,3,11,0,0,10,9,8,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step274928 : Forces 13 101 13 [1,3,0,11,0,10,9,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274929 : Forces 13 101 13 [1,3,12,11,0,10,9,8,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step274930 : Forces 13 101 13 [1,3,0,11,12,10,9,8,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step274931 : Forces 13 101 13 [1,3,0,11,0,10,9,8,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186391 : Forces 13 101 12 [1,3,0,11,0,10,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274929⟩, True.intro⟩, step274930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274932 : Forces 13 101 13 [1,3,0,0,11,10,9,8,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360981 : Forces 13 101 14 [1,3,12,0,11,10,9,8,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450559 : Forces 13 101 19 [1,3,12,13,11,10,9,8,6,0,2,5] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450560 : Forces 13 101 19 [1,3,12,13,11,10,9,8,6,18,2,5] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step449471 : Forces 13 101 18 [1,3,12,13,11,10,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step450559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445377 : Forces 13 101 17 [1,3,12,13,11,10,9,8,6,0,2,5] [] Required := by
  refine advance 6 8 ?_ step449471
  decide +kernel

theorem step434734 : Forces 13 101 16 [1,3,12,13,11,10,9,8,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step445377
  decide +kernel

theorem step409812 : Forces 13 101 15 [1,3,12,13,11,10,9,8,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step434734
  decide +kernel

theorem step360982 : Forces 13 101 14 [1,3,12,13,11,10,9,8,6,0,2,5] [] Required := by
  refine advance 7 9 ?_ step409812
  decide +kernel

theorem step360983 : Forces 13 101 14 [1,3,12,0,11,10,9,8,6,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step274933 : Forces 13 101 13 [1,3,12,0,11,10,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step360981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274934 : Forces 13 101 13 [1,3,0,12,11,10,9,8,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step274935 : Forces 13 101 13 [1,3,0,0,11,10,9,8,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186392 : Forces 13 101 12 [1,3,0,0,11,10,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step274932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274933⟩, step274934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186393 : Forces 13 101 12 [1,3,0,0,0,10,9,8,6,11,2,5] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step116716 : Forces 13 101 11 [1,3,0,0,0,10,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step186389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186390⟩, step186391⟩, step186392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116717 : Forces 13 101 11 [1,3,0,0,0,0,9,8,6,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step62969 : Forces 13 101 10 [1,3,0,0,0,0,9,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step116712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116713⟩, step116714⟩, step116715⟩, step116716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62970 : Forces 13 101 10 [1,3,0,0,0,0,0,8,6,9,2,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step29538 : Forces 13 101 9 [1,3,0,0,0,0,0,8,6,0,2,5] [] Required := by
  refine splitGap ?_ step62964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62965⟩, step62966⟩, step62967⟩, step62968⟩, step62969⟩, True.intro⟩, True.intro⟩, step62970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29539 : Forces 13 101 9 [1,3,0,0,0,0,0,0,6,8,2,5] [] Required := by
  refine priced 9999 [(588,p 0x1955144f2c518820c2),(588,p 0x154513cd24418820c2),(589,p 0x1144f34b1c318818c2)] ?_
  decide +kernel

theorem step6425 : Forces 13 101 7 [1,3,0,0,0,0,0,0,0,6,2,5] [] Required := by
  refine priced 10000 [(833,p 0x6554513cd24418820c2),(834,p 0x5d344f34b1c318818c2),(833,p 0x55144d2cb1c318818c2),(1667,p 0x89e6962108)] ?_
  decide +kernel

theorem step828 : Forces 13 101 5 [1,0,3,0,0,0,0,0,0,0,2,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c5996594d344f1483162882),(1,p 0xc98c5996534d13cd1083122082),(1,p 0x3263166534d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step829 : Forces 13 101 5 [1,4,3,0,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 9999 [(96,p 0x64c62ccb2baa9a278c41862083102),(385,p 0x64c62ccb2aa689e68a41852082902),(384,p 0x64c62ccae9a689e58841842082102),(289,p 0x64c62ccaa9a289e58841842082102),(384,p 0x64c62ccaa9a279a58841842082102),(1026,p 0x19318b2a9a679a294a),(353,p 0x318c2a9a279a294a),(96,p 0x6318294a2279a294a),(352,p 0x18c60a52879a294a)] ?_
  decide +kernel

theorem step830 : Forces 13 101 5 [1,0,3,4,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10004 [(198,p 0x64c62ccb2cb2ba2414820a31a3082),(39,p 0x64c62ccb2cae99e39481ca3162882),(237,p 0x64c62ccb2baa89e314818a3162882),(40,p 0x64c62ccb2ba689e314818a3122082),(277,p 0x64c62ccb29a689e314814a3122082),(39,p 0x64c62ccb29a689a314814a3122082),(296,p 0x64c62ccaa9a289a294814a3122082),(317,p 0x3263166554d144d14a4122082)] ?_
  decide +kernel

end Pure13L101
