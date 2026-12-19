import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41285 : Forces 13 101 9 [1,6,0,0,4,0,0,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step85523 : Forces 13 101 10 [1,6,8,0,4,0,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85524 : Forces 13 101 10 [1,6,8,9,4,0,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step146805 : Forces 13 101 11 [1,6,8,0,4,9,0,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146806 : Forces 13 101 11 [1,6,8,10,4,9,0,5,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step146807 : Forces 13 101 11 [1,6,8,0,4,9,10,5,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step146808 : Forces 13 101 11 [1,6,8,0,4,9,0,5,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step146809 : Forces 13 101 11 [1,6,8,0,4,9,0,5,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step85525 : Forces 13 101 10 [1,6,8,0,4,9,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146806⟩, True.intro⟩, True.intro⟩, step146807⟩, True.intro⟩, step146808⟩, True.intro⟩, step146809⟩, True.intro⟩
  decide +kernel

theorem step85526 : Forces 13 101 10 [1,6,8,0,4,0,9,5,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step85527 : Forces 13 101 10 [1,6,8,0,4,0,0,5,9,3,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step85528 : Forces 13 101 10 [1,6,8,0,4,0,0,5,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step41286 : Forces 13 101 9 [1,6,8,0,4,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85524⟩, True.intro⟩, step85525⟩, step85526⟩, True.intro⟩, step85527⟩, True.intro⟩, step85528⟩, True.intro⟩
  decide +kernel

theorem step41287 : Forces 13 101 9 [1,6,0,8,4,0,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c989415448314418834618830c2),(667,p 0x64c5a8c98941544831439882c518828c2),(500,p 0x19316a1e318c)] ?_
  decide +kernel

theorem step85529 : Forces 13 101 10 [1,6,0,0,4,8,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step146810 : Forces 13 101 11 [1,6,9,0,4,8,0,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146811 : Forces 13 101 11 [1,6,9,10,4,8,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146812 : Forces 13 101 11 [1,6,9,0,4,8,10,5,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146813 : Forces 13 101 11 [1,6,9,0,4,8,0,5,10,3,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146814 : Forces 13 101 11 [1,6,9,0,4,8,0,5,0,3,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step85530 : Forces 13 101 10 [1,6,9,0,4,8,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146811⟩, True.intro⟩, True.intro⟩, step146812⟩, True.intro⟩, step146813⟩, True.intro⟩, step146814⟩, True.intro⟩
  decide +kernel

theorem step85531 : Forces 13 101 10 [1,6,0,9,4,8,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(278,p 0x3262d45494a039ce),(556,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step85532 : Forces 13 101 10 [1,6,0,0,4,8,9,5,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85533 : Forces 13 101 10 [1,6,0,0,4,8,0,5,9,3,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step85534 : Forces 13 101 10 [1,6,0,0,4,8,0,5,0,3,9,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step41288 : Forces 13 101 9 [1,6,0,0,4,8,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85530⟩, step85531⟩, True.intro⟩, True.intro⟩, step85532⟩, True.intro⟩, step85533⟩, True.intro⟩, step85534⟩, True.intro⟩
  decide +kernel

theorem step85535 : Forces 13 101 10 [1,6,0,0,4,0,8,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step146815 : Forces 13 101 11 [1,6,9,0,4,0,8,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146816 : Forces 13 101 11 [1,6,9,10,4,0,8,5,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step146817 : Forces 13 101 11 [1,6,9,0,4,10,8,5,0,3,0,2] [] Required := by
  refine priced 9999 [(283,p 0x19316a326250312714930a49488e41872083902),(94,p 0xc98b5152928162106),(1604,p 0xc98b5152528162106),(94,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step146818 : Forces 13 101 11 [1,6,9,0,4,0,8,5,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146819 : Forces 13 101 11 [1,6,9,0,4,0,8,5,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step85536 : Forces 13 101 10 [1,6,9,0,4,0,8,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146816⟩, True.intro⟩, step146817⟩, True.intro⟩, True.intro⟩, step146818⟩, True.intro⟩, step146819⟩, True.intro⟩
  decide +kernel

theorem step85537 : Forces 13 101 10 [1,6,0,9,4,0,8,5,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step85538 : Forces 13 101 10 [1,6,0,0,4,9,8,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step85539 : Forces 13 101 10 [1,6,0,0,4,0,8,5,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step146820 : Forces 13 101 11 [1,6,0,0,4,0,8,5,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step146821 : Forces 13 101 11 [1,6,10,0,4,0,8,5,0,3,9,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0524e44831468a41852082902),(1667,p 0x4a523463142108),(833,p 0x63182108)] ?_
  decide +kernel

theorem step146822 : Forces 13 101 11 [1,6,0,10,4,0,8,5,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step146823 : Forces 13 101 11 [1,6,0,0,4,10,8,5,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step146824 : Forces 13 101 11 [1,6,0,0,4,0,8,5,10,3,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step85540 : Forces 13 101 10 [1,6,0,0,4,0,8,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step146820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146821⟩, step146822⟩, True.intro⟩, step146823⟩, True.intro⟩, True.intro⟩, step146824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41289 : Forces 13 101 9 [1,6,0,0,4,0,8,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85536⟩, step85537⟩, True.intro⟩, step85538⟩, True.intro⟩, True.intro⟩, step85539⟩, True.intro⟩, step85540⟩, True.intro⟩
  decide +kernel

theorem step41290 : Forces 13 101 9 [1,6,0,0,4,0,0,5,8,3,0,2] [] Required := by
  refine priced 10003 [(269,p 0x64c5a862d2316832a94629134618830c2),(215,p 0x64c5a862d231682a990628d34518828c2),(215,p 0x64c5a862d231682a88e628d2c518828c2),(215,p 0x3262d431692278c628d24318818c2),(215,p 0x3262d431692278c628b24318818c2),(323,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step85541 : Forces 13 101 10 [1,6,0,0,4,0,0,5,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step85542 : Forces 13 101 10 [1,6,9,0,4,0,0,5,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x1494913463142908)] ?_
  decide +kernel

theorem step85543 : Forces 13 101 10 [1,6,0,9,4,0,0,5,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step85544 : Forces 13 101 10 [1,6,0,0,4,9,0,5,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step318395 : Forces 13 101 13 [1,6,0,0,4,0,9,5,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step441259 : Forces 13 101 16 [1,6,12,0,4,0,9,5,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step441260 : Forces 13 101 16 [1,6,12,15,4,0,9,5,0,3,8,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step441261 : Forces 13 101 16 [1,6,12,0,4,15,9,5,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step441262 : Forces 13 101 16 [1,6,12,0,4,0,9,5,15,3,8,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step424155 : Forces 13 101 15 [1,6,12,0,4,0,9,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step441259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441260⟩, True.intro⟩, step441261⟩, True.intro⟩, True.intro⟩, step441262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387422 : Forces 13 101 14 [1,6,12,0,4,0,9,5,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step424155
  decide +kernel

theorem step318396 : Forces 13 101 13 [1,6,12,0,4,0,9,5,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387422
  decide +kernel

theorem step318397 : Forces 13 101 13 [1,6,0,12,4,0,9,5,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44831439882c518828c2),(1,p 0x34631418c6)] ?_
  decide +kernel

theorem step441263 : Forces 13 101 16 [1,6,0,0,4,12,9,5,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step441264 : Forces 13 101 16 [1,6,15,0,4,12,9,5,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step450265 : Forces 13 101 18 [1,6,0,15,4,12,9,5,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450796 : Forces 13 101 19 [1,6,17,15,4,12,9,5,0,3,8,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450797 : Forces 13 101 19 [1,6,17,15,4,12,9,5,18,3,8,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step450266 : Forces 13 101 18 [1,6,17,15,4,12,9,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step450796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450267 : Forces 13 101 18 [1,6,0,15,4,12,9,5,17,3,8,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step448242 : Forces 13 101 17 [1,6,0,15,4,12,9,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step450265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441265 : Forces 13 101 16 [1,6,0,15,4,12,9,5,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step448242
  decide +kernel

theorem step441266 : Forces 13 101 16 [1,6,0,0,4,12,9,5,15,3,8,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step424156 : Forces 13 101 15 [1,6,0,0,4,12,9,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step441263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441264⟩, step441265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387423 : Forces 13 101 14 [1,6,0,0,4,12,9,5,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step424156
  decide +kernel

theorem step318398 : Forces 13 101 13 [1,6,0,0,4,12,9,5,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387423
  decide +kernel

theorem step318399 : Forces 13 101 13 [1,6,0,0,4,0,9,5,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step225138 : Forces 13 101 12 [1,6,0,0,4,0,9,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step318395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318396⟩, step318397⟩, True.intro⟩, step318398⟩, True.intro⟩, True.intro⟩, step318399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146825 : Forces 13 101 11 [1,6,0,0,4,0,9,5,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225138
  decide +kernel

theorem step85545 : Forces 13 101 10 [1,6,0,0,4,0,9,5,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146825
  decide +kernel

theorem step85546 : Forces 13 101 10 [1,6,0,0,4,0,0,5,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step41291 : Forces 13 101 9 [1,6,0,0,4,0,0,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step85541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85542⟩, step85543⟩, True.intro⟩, step85544⟩, step85545⟩, True.intro⟩, step85546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18655 : Forces 13 101 8 [1,6,0,0,4,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41286⟩, step41287⟩, True.intro⟩, step41288⟩, step41289⟩, True.intro⟩, step41290⟩, True.intro⟩, step41291⟩, True.intro⟩
  decide +kernel

theorem step8595 : Forces 13 101 7 [1,6,0,0,4,0,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18655
  decide +kernel

theorem step18656 : Forces 13 101 8 [1,0,6,0,4,0,0,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step85547 : Forces 13 101 10 [1,7,6,0,4,0,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85548 : Forces 13 101 10 [1,7,6,9,4,0,0,5,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step85549 : Forces 13 101 10 [1,7,6,0,4,9,0,5,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step85550 : Forces 13 101 10 [1,7,6,0,4,0,9,5,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step85551 : Forces 13 101 10 [1,7,6,0,4,0,0,5,9,3,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step85552 : Forces 13 101 10 [1,7,6,0,4,0,0,5,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41292 : Forces 13 101 9 [1,7,6,0,4,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85548⟩, True.intro⟩, step85549⟩, step85550⟩, True.intro⟩, step85551⟩, True.intro⟩, step85552⟩, True.intro⟩
  decide +kernel

theorem step18657 : Forces 13 101 8 [1,7,6,0,4,0,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41292
  decide +kernel

theorem step18658 : Forces 13 101 8 [1,0,6,7,4,0,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step41293 : Forces 13 101 9 [1,0,6,0,4,7,0,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step146826 : Forces 13 101 11 [1,8,6,0,4,7,0,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146827 : Forces 13 101 11 [1,8,6,10,4,7,0,5,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step146828 : Forces 13 101 11 [1,8,6,0,4,7,10,5,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step146829 : Forces 13 101 11 [1,8,6,0,4,7,0,5,10,3,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step146830 : Forces 13 101 11 [1,8,6,0,4,7,0,5,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step85553 : Forces 13 101 10 [1,8,6,0,4,7,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146827⟩, True.intro⟩, True.intro⟩, step146828⟩, True.intro⟩, step146829⟩, True.intro⟩, step146830⟩, True.intro⟩
  decide +kernel

theorem step41294 : Forces 13 101 9 [1,8,6,0,4,7,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85553
  decide +kernel

theorem step41295 : Forces 13 101 9 [1,0,6,8,4,7,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41296 : Forces 13 101 9 [1,0,6,0,4,7,8,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41297 : Forces 13 101 9 [1,0,6,0,4,7,0,5,8,3,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step41298 : Forces 13 101 9 [1,0,6,0,4,7,0,5,0,3,8,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step18659 : Forces 13 101 8 [1,0,6,0,4,7,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41294⟩, True.intro⟩, step41295⟩, True.intro⟩, True.intro⟩, step41296⟩, True.intro⟩, step41297⟩, True.intro⟩, step41298⟩, True.intro⟩
  decide +kernel

theorem step41299 : Forces 13 101 9 [1,0,6,0,4,0,7,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step146831 : Forces 13 101 11 [1,8,6,0,4,0,7,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146832 : Forces 13 101 11 [1,8,6,10,4,0,7,5,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step146833 : Forces 13 101 11 [1,8,6,0,4,10,7,5,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step146834 : Forces 13 101 11 [1,8,6,0,4,0,7,5,10,3,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step146835 : Forces 13 101 11 [1,8,6,0,4,0,7,5,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step85554 : Forces 13 101 10 [1,8,6,0,4,0,7,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146832⟩, True.intro⟩, step146833⟩, True.intro⟩, True.intro⟩, step146834⟩, True.intro⟩, step146835⟩, True.intro⟩
  decide +kernel

theorem step41300 : Forces 13 101 9 [1,8,6,0,4,0,7,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85554
  decide +kernel

theorem step41301 : Forces 13 101 9 [1,0,6,8,4,0,7,5,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step41302 : Forces 13 101 9 [1,0,6,0,4,8,7,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step41303 : Forces 13 101 9 [1,0,6,0,4,0,7,5,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step85555 : Forces 13 101 10 [1,0,6,0,4,0,7,5,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step85556 : Forces 13 101 10 [1,9,6,0,4,0,7,5,0,3,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step85557 : Forces 13 101 10 [1,0,6,9,4,0,7,5,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step85558 : Forces 13 101 10 [1,0,6,0,4,9,7,5,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step85559 : Forces 13 101 10 [1,0,6,0,4,0,7,5,9,3,8,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step41304 : Forces 13 101 9 [1,0,6,0,4,0,7,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step85555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85556⟩, True.intro⟩, step85557⟩, True.intro⟩, step85558⟩, True.intro⟩, True.intro⟩, step85559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18660 : Forces 13 101 8 [1,0,6,0,4,0,7,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41300⟩, True.intro⟩, step41301⟩, True.intro⟩, step41302⟩, True.intro⟩, True.intro⟩, step41303⟩, True.intro⟩, step41304⟩, True.intro⟩
  decide +kernel

theorem step18661 : Forces 13 101 8 [1,0,6,0,4,0,0,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f1483162882),(1,p 0x3262d431692688e628d1083122082),(1,p 0x64c5a889e318a14840e1882)] ?_
  decide +kernel

theorem step41305 : Forces 13 101 9 [1,0,6,0,4,0,0,5,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step41306 : Forces 13 101 9 [1,8,6,0,4,0,0,5,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41307 : Forces 13 101 9 [1,0,6,8,4,0,0,5,0,3,7,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step41308 : Forces 13 101 9 [1,0,6,0,4,8,0,5,0,3,7,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step41309 : Forces 13 101 9 [1,0,6,0,4,0,8,5,0,3,7,2] [] Required := by
  refine priced 200 [(1,p 0xc98940c49ca9262911c83162882),(5,p 0xc98940c49c990628f1883162882),(12,p 0xc98940a49c890628f1883162882),(28,p 0x18c60a1082)] ?_
  decide +kernel

theorem step41310 : Forces 13 101 9 [1,0,6,0,4,0,0,5,8,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step18662 : Forces 13 101 8 [1,0,6,0,4,0,0,5,0,3,7,2] [] Required := by
  refine splitGap ?_ step41305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41306⟩, True.intro⟩, step41307⟩, True.intro⟩, step41308⟩, step41309⟩, True.intro⟩, step41310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8596 : Forces 13 101 7 [1,0,6,0,4,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18657⟩, True.intro⟩, step18658⟩, True.intro⟩, step18659⟩, step18660⟩, True.intro⟩, step18661⟩, True.intro⟩, step18662⟩, True.intro⟩
  decide +kernel

theorem step8597 : Forces 13 101 7 [1,0,0,6,4,0,0,5,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step18663 : Forces 13 101 8 [1,0,0,0,4,6,0,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step85560 : Forces 13 101 10 [1,7,0,0,4,6,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step225139 : Forces 13 101 12 [1,7,9,0,4,6,0,5,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step225140 : Forces 13 101 12 [1,7,9,11,4,6,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step225141 : Forces 13 101 12 [1,7,9,0,4,6,11,5,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step225142 : Forces 13 101 12 [1,7,9,0,4,6,0,5,11,3,0,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step225143 : Forces 13 101 12 [1,7,9,0,4,6,0,5,0,3,11,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step146836 : Forces 13 101 11 [1,7,9,0,4,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step225139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225140⟩, True.intro⟩, True.intro⟩, step225141⟩, True.intro⟩, step225142⟩, True.intro⟩, step225143⟩, True.intro⟩
  decide +kernel

theorem step85561 : Forces 13 101 10 [1,7,9,0,4,6,0,5,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step146836
  decide +kernel

theorem step85562 : Forces 13 101 10 [1,7,0,9,4,6,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(278,p 0x3262d45494a039ce),(556,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step85563 : Forces 13 101 10 [1,7,0,0,4,6,9,5,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85564 : Forces 13 101 10 [1,7,0,0,4,6,0,5,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step387424 : Forces 13 101 14 [1,7,0,0,4,6,0,5,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step441267 : Forces 13 101 16 [1,7,13,0,4,6,0,5,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step448243 : Forces 13 101 17 [1,7,13,15,4,6,0,5,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448244 : Forces 13 101 17 [1,7,13,15,4,6,16,5,0,3,9,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step448245 : Forces 13 101 17 [1,7,13,15,4,6,0,5,16,3,9,2] [] Required := by
  refine collision 2 4 8 11 28 ?_
  decide +kernel

theorem step441268 : Forces 13 101 16 [1,7,13,15,4,6,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step448243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448244⟩, True.intro⟩, step448245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441269 : Forces 13 101 16 [1,7,13,0,4,6,15,5,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step441270 : Forces 13 101 16 [1,7,13,0,4,6,0,5,15,3,9,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step424157 : Forces 13 101 15 [1,7,13,0,4,6,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step441267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441268⟩, True.intro⟩, True.intro⟩, step441269⟩, True.intro⟩, step441270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387425 : Forces 13 101 14 [1,7,13,0,4,6,0,5,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424157
  decide +kernel

theorem step441271 : Forces 13 101 16 [1,7,0,13,4,6,0,5,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step441272 : Forces 13 101 16 [1,7,15,13,4,6,0,5,0,3,9,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step448246 : Forces 13 101 17 [1,7,0,13,4,6,15,5,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448247 : Forces 13 101 17 [1,7,16,13,4,6,15,5,0,3,9,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step448248 : Forces 13 101 17 [1,7,0,13,4,6,15,5,16,3,9,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step441273 : Forces 13 101 16 [1,7,0,13,4,6,15,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step448246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441274 : Forces 13 101 16 [1,7,0,13,4,6,0,5,15,3,9,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step424158 : Forces 13 101 15 [1,7,0,13,4,6,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step441271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441273⟩, True.intro⟩, step441274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387426 : Forces 13 101 14 [1,7,0,13,4,6,0,5,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424158
  decide +kernel

theorem step387427 : Forces 13 101 14 [1,7,0,0,4,6,13,5,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94940d24318818c2)] ?_
  decide +kernel

theorem step387428 : Forces 13 101 14 [1,7,0,0,4,6,0,5,13,3,9,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d2c318818c2)] ?_
  decide +kernel

theorem step318400 : Forces 13 101 13 [1,7,0,0,4,6,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step387424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387425⟩, step387426⟩, True.intro⟩, True.intro⟩, step387427⟩, True.intro⟩, step387428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225144 : Forces 13 101 12 [1,7,0,0,4,6,0,5,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318400
  decide +kernel

theorem step146837 : Forces 13 101 11 [1,7,0,0,4,6,0,5,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225144
  decide +kernel

theorem step85565 : Forces 13 101 10 [1,7,0,0,4,6,0,5,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step146837
  decide +kernel

theorem step41311 : Forces 13 101 9 [1,7,0,0,4,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85561⟩, step85562⟩, True.intro⟩, True.intro⟩, step85563⟩, True.intro⟩, step85564⟩, True.intro⟩, step85565⟩, True.intro⟩
  decide +kernel

theorem step18664 : Forces 13 101 8 [1,7,0,0,4,6,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41311
  decide +kernel

theorem step41312 : Forces 13 101 9 [1,0,7,0,4,6,0,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step225145 : Forces 13 101 12 [1,8,7,0,4,6,0,5,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step225146 : Forces 13 101 12 [1,8,7,11,4,6,0,5,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step225147 : Forces 13 101 12 [1,8,7,0,4,6,11,5,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step225148 : Forces 13 101 12 [1,8,7,0,4,6,0,5,11,3,0,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step225149 : Forces 13 101 12 [1,8,7,0,4,6,0,5,0,3,11,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step146838 : Forces 13 101 11 [1,8,7,0,4,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step225145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225146⟩, True.intro⟩, True.intro⟩, step225147⟩, True.intro⟩, step225148⟩, True.intro⟩, step225149⟩, True.intro⟩
  decide +kernel

theorem step85566 : Forces 13 101 10 [1,8,7,0,4,6,0,5,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step146838
  decide +kernel

theorem step41313 : Forces 13 101 9 [1,8,7,0,4,6,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85566
  decide +kernel

theorem step41314 : Forces 13 101 9 [1,0,7,8,4,6,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41315 : Forces 13 101 9 [1,0,7,0,4,6,8,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41316 : Forces 13 101 9 [1,0,7,0,4,6,0,5,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step41317 : Forces 13 101 9 [1,0,7,0,4,6,0,5,0,3,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step18665 : Forces 13 101 8 [1,0,7,0,4,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41313⟩, True.intro⟩, step41314⟩, True.intro⟩, True.intro⟩, step41315⟩, True.intro⟩, step41316⟩, True.intro⟩, step41317⟩, True.intro⟩
  decide +kernel

theorem step18666 : Forces 13 101 8 [1,0,0,7,4,6,0,5,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18667 : Forces 13 101 8 [1,0,0,0,4,6,7,5,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x64c5a8c98940c49c624c31252a89e3882),(1334,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step18668 : Forces 13 101 8 [1,0,0,0,4,6,0,5,7,3,0,2] [] Required := by
  refine collision 4 6 8 10 10 ?_
  decide +kernel

theorem step18669 : Forces 13 101 8 [1,0,0,0,4,6,0,5,0,3,7,2] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step8598 : Forces 13 101 7 [1,0,0,0,4,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18664⟩, step18665⟩, step18666⟩, True.intro⟩, True.intro⟩, step18667⟩, True.intro⟩, step18668⟩, True.intro⟩, step18669⟩, True.intro⟩
  decide +kernel

theorem step18670 : Forces 13 101 8 [1,0,0,0,4,0,6,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step85567 : Forces 13 101 10 [1,7,0,0,4,0,6,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step146839 : Forces 13 101 11 [1,7,9,0,4,0,6,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146840 : Forces 13 101 11 [1,7,9,10,4,0,6,5,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step146841 : Forces 13 101 11 [1,7,9,0,4,10,6,5,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step146842 : Forces 13 101 11 [1,7,9,0,4,0,6,5,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step424159 : Forces 13 101 15 [1,7,9,0,4,0,6,5,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step424160 : Forces 13 101 15 [1,7,9,14,4,0,6,5,0,3,10,2] [] Required := by
  refine priced 20 [(2,p 0xc98940a49c89062873103186),(1,p 0x1a318a)] ?_
  decide +kernel

theorem step424161 : Forces 13 101 15 [1,7,9,0,4,14,6,5,0,3,10,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step424162 : Forces 13 101 15 [1,7,9,0,4,0,6,5,14,3,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step387429 : Forces 13 101 14 [1,7,9,0,4,0,6,5,0,3,10,2] [] Required := by
  refine splitGap ?_ step424159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424160⟩, True.intro⟩, step424161⟩, True.intro⟩, True.intro⟩, step424162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318401 : Forces 13 101 13 [1,7,9,0,4,0,6,5,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387429
  decide +kernel

theorem step225150 : Forces 13 101 12 [1,7,9,0,4,0,6,5,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318401
  decide +kernel

theorem step146843 : Forces 13 101 11 [1,7,9,0,4,0,6,5,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step225150
  decide +kernel

theorem step85568 : Forces 13 101 10 [1,7,9,0,4,0,6,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146840⟩, True.intro⟩, step146841⟩, True.intro⟩, True.intro⟩, step146842⟩, True.intro⟩, step146843⟩, True.intro⟩
  decide +kernel

theorem step85569 : Forces 13 101 10 [1,7,0,9,4,0,6,5,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85570 : Forces 13 101 10 [1,7,0,0,4,9,6,5,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85571 : Forces 13 101 10 [1,7,0,0,4,0,6,5,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step85572 : Forces 13 101 10 [1,7,0,0,4,0,6,5,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41318 : Forces 13 101 9 [1,7,0,0,4,0,6,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85568⟩, step85569⟩, True.intro⟩, step85570⟩, True.intro⟩, True.intro⟩, step85571⟩, True.intro⟩, step85572⟩, True.intro⟩
  decide +kernel

theorem step18671 : Forces 13 101 8 [1,7,0,0,4,0,6,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41318
  decide +kernel

theorem step41319 : Forces 13 101 9 [1,0,7,0,4,0,6,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step146844 : Forces 13 101 11 [1,8,7,0,4,0,6,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146845 : Forces 13 101 11 [1,8,7,10,4,0,6,5,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step146846 : Forces 13 101 11 [1,8,7,0,4,10,6,5,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step146847 : Forces 13 101 11 [1,8,7,0,4,0,6,5,10,3,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146848 : Forces 13 101 11 [1,8,7,0,4,0,6,5,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step85573 : Forces 13 101 10 [1,8,7,0,4,0,6,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146845⟩, True.intro⟩, step146846⟩, True.intro⟩, True.intro⟩, step146847⟩, True.intro⟩, step146848⟩, True.intro⟩
  decide +kernel

theorem step41320 : Forces 13 101 9 [1,8,7,0,4,0,6,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85573
  decide +kernel

theorem step41321 : Forces 13 101 9 [1,0,7,8,4,0,6,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41322 : Forces 13 101 9 [1,0,7,0,4,8,6,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41323 : Forces 13 101 9 [1,0,7,0,4,0,6,5,8,3,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step41324 : Forces 13 101 9 [1,0,7,0,4,0,6,5,0,3,8,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step18672 : Forces 13 101 8 [1,0,7,0,4,0,6,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41320⟩, True.intro⟩, step41321⟩, True.intro⟩, step41322⟩, True.intro⟩, True.intro⟩, step41323⟩, True.intro⟩, step41324⟩, True.intro⟩
  decide +kernel

theorem step18673 : Forces 13 101 8 [1,0,0,7,4,0,6,5,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step18674 : Forces 13 101 8 [1,0,0,0,4,7,6,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step18675 : Forces 13 101 8 [1,0,0,0,4,0,6,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step18676 : Forces 13 101 8 [1,0,0,0,4,0,6,5,0,3,7,2] [] Required := by
  refine priced 10002 [(575,p 0x19312818939320c5226962882),(201,p 0x19312818939120c51658e1882),(57,p 0x1494911cc51638e1882),(2184,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step8599 : Forces 13 101 7 [1,0,0,0,4,0,6,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18671⟩, step18672⟩, step18673⟩, True.intro⟩, step18674⟩, True.intro⟩, True.intro⟩, step18675⟩, True.intro⟩, step18676⟩, True.intro⟩
  decide +kernel

theorem step8600 : Forces 13 101 7 [1,0,0,0,4,0,0,5,6,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
