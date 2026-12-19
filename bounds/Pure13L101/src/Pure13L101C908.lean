import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32839 : Forces 13 101 9 [1,3,7,0,6,0,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step32840 : Forces 13 101 9 [1,3,7,8,6,0,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step70398 : Forces 13 101 10 [1,3,7,0,6,8,0,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step70399 : Forces 13 101 10 [1,3,7,9,6,8,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step70400 : Forces 13 101 10 [1,3,7,0,6,8,9,5,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step70401 : Forces 13 101 10 [1,3,7,0,6,8,0,5,9,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step293082 : Forces 13 101 13 [1,3,7,0,6,8,0,5,0,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step293083 : Forces 13 101 13 [1,3,7,12,6,8,0,5,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step371553 : Forces 13 101 14 [1,3,7,0,6,8,12,5,0,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371554 : Forces 13 101 14 [1,3,7,13,6,8,12,5,0,9,0,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step371555 : Forces 13 101 14 [1,3,7,0,6,8,12,5,13,9,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b48c5a078c41862083102),(2777,p 0xc5ac2108)] ?_
  decide +kernel

theorem step446057 : Forces 13 101 17 [1,3,7,0,6,8,12,5,0,9,13,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446058 : Forces 13 101 17 [1,3,7,16,6,8,12,5,0,9,13,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step446059 : Forces 13 101 17 [1,3,7,0,6,8,12,5,16,9,13,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step436900 : Forces 13 101 16 [1,3,7,0,6,8,12,5,0,9,13,2] [] Required := by
  refine splitGap ?_ step446057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415353 : Forces 13 101 15 [1,3,7,0,6,8,12,5,0,9,13,2] [] Required := by
  refine advance 10 12 ?_ step436900
  decide +kernel

theorem step371556 : Forces 13 101 14 [1,3,7,0,6,8,12,5,0,9,13,2] [] Required := by
  refine advance 4 6 ?_ step415353
  decide +kernel

theorem step293084 : Forces 13 101 13 [1,3,7,0,6,8,12,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step371553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371555⟩, True.intro⟩, step371556⟩, True.intro⟩
  decide +kernel

theorem step293085 : Forces 13 101 13 [1,3,7,0,6,8,0,5,12,9,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a92730939478c41862083102),(1539,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step293086 : Forces 13 101 13 [1,3,7,0,6,8,0,5,0,9,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step202543 : Forces 13 101 12 [1,3,7,0,6,8,0,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step293082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293083⟩, True.intro⟩, True.intro⟩, step293084⟩, True.intro⟩, step293085⟩, True.intro⟩, step293086⟩, True.intro⟩
  decide +kernel

theorem step128052 : Forces 13 101 11 [1,3,7,0,6,8,0,5,0,9,0,2] [] Required := by
  refine advance 0 3 ?_ step202543
  decide +kernel

theorem step70402 : Forces 13 101 10 [1,3,7,0,6,8,0,5,0,9,0,2] [] Required := by
  refine advance 1 3 ?_ step128052
  decide +kernel

theorem step70403 : Forces 13 101 10 [1,3,7,0,6,8,0,5,0,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32841 : Forces 13 101 9 [1,3,7,0,6,8,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70399⟩, True.intro⟩, True.intro⟩, step70400⟩, True.intro⟩, step70401⟩, step70402⟩, step70403⟩, True.intro⟩
  decide +kernel

theorem step32842 : Forces 13 101 9 [1,3,7,0,6,0,8,5,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x65964a4a0524e44831468a41852082902),(313,p 0x65954a4a04a4e44831458a41852082902),(312,p 0x65954a4a04a4e44831458a41842082102),(1875,p 0x195494a4318c)] ?_
  decide +kernel

theorem step32843 : Forces 13 101 9 [1,3,7,0,6,0,0,5,8,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a4154c831468c41852082902),(834,p 0xc94a5113463142108),(833,p 0x3252943c63182108)] ?_
  decide +kernel

theorem step70404 : Forces 13 101 10 [1,3,7,0,6,0,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step70405 : Forces 13 101 10 [1,3,7,9,6,0,0,5,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step293087 : Forces 13 101 13 [1,3,7,0,6,9,0,5,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step293088 : Forces 13 101 13 [1,3,7,12,6,9,0,5,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step371557 : Forces 13 101 14 [1,3,7,0,6,9,12,5,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371558 : Forces 13 101 14 [1,3,7,13,6,9,12,5,0,8,0,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step371559 : Forces 13 101 14 [1,3,7,0,6,9,12,5,13,8,0,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step371560 : Forces 13 101 14 [1,3,7,0,6,9,12,5,0,8,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step293089 : Forces 13 101 13 [1,3,7,0,6,9,12,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step371557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371559⟩, True.intro⟩, step371560⟩, True.intro⟩
  decide +kernel

theorem step371561 : Forces 13 101 14 [1,3,7,0,6,9,0,5,12,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step371562 : Forces 13 101 14 [1,3,7,13,6,9,0,5,12,8,0,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step415354 : Forces 13 101 15 [1,3,7,0,6,9,13,5,12,8,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step415355 : Forces 13 101 15 [1,3,7,14,6,9,13,5,12,8,0,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step415356 : Forces 13 101 15 [1,3,7,0,6,9,13,5,12,8,14,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step371563 : Forces 13 101 14 [1,3,7,0,6,9,13,5,12,8,0,2] [] Required := by
  refine splitGap ?_ step415354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415356⟩, True.intro⟩
  decide +kernel

theorem step371564 : Forces 13 101 14 [1,3,7,0,6,9,0,5,12,8,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step293090 : Forces 13 101 13 [1,3,7,0,6,9,0,5,12,8,0,2] [] Required := by
  refine splitGap ?_ step371561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371562⟩, True.intro⟩, True.intro⟩, step371563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371564⟩, True.intro⟩
  decide +kernel

theorem step371565 : Forces 13 101 14 [1,3,7,0,6,9,0,5,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step371566 : Forces 13 101 14 [1,3,7,13,6,9,0,5,0,8,12,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step371567 : Forces 13 101 14 [1,3,7,0,6,9,13,5,0,8,12,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step446060 : Forces 13 101 17 [1,3,7,0,6,9,0,5,13,8,12,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446061 : Forces 13 101 17 [1,3,7,16,6,9,0,5,13,8,12,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step446062 : Forces 13 101 17 [1,3,7,0,6,9,16,5,13,8,12,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step436901 : Forces 13 101 16 [1,3,7,0,6,9,0,5,13,8,12,2] [] Required := by
  refine splitGap ?_ step446060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446061⟩, True.intro⟩, True.intro⟩, step446062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415357 : Forces 13 101 15 [1,3,7,0,6,9,0,5,13,8,12,2] [] Required := by
  refine advance 4 6 ?_ step436901
  decide +kernel

theorem step371568 : Forces 13 101 14 [1,3,7,0,6,9,0,5,13,8,12,2] [] Required := by
  refine advance 10 12 ?_ step415357
  decide +kernel

theorem step293091 : Forces 13 101 13 [1,3,7,0,6,9,0,5,0,8,12,2] [] Required := by
  refine splitGap ?_ step371565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371566⟩, True.intro⟩, True.intro⟩, step371567⟩, True.intro⟩, step371568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202544 : Forces 13 101 12 [1,3,7,0,6,9,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step293087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293088⟩, True.intro⟩, True.intro⟩, step293089⟩, True.intro⟩, step293090⟩, True.intro⟩, step293091⟩, True.intro⟩
  decide +kernel

theorem step128053 : Forces 13 101 11 [1,3,7,0,6,9,0,5,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step202544
  decide +kernel

theorem step70406 : Forces 13 101 10 [1,3,7,0,6,9,0,5,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step128053
  decide +kernel

theorem step293092 : Forces 13 101 13 [1,3,7,0,6,0,9,5,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step293093 : Forces 13 101 13 [1,3,7,12,6,0,9,5,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step371569 : Forces 13 101 14 [1,3,7,0,6,12,9,5,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371570 : Forces 13 101 14 [1,3,7,13,6,12,9,5,0,8,0,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step371571 : Forces 13 101 14 [1,3,7,0,6,12,9,5,13,8,0,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step371572 : Forces 13 101 14 [1,3,7,0,6,12,9,5,0,8,13,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step293094 : Forces 13 101 13 [1,3,7,0,6,12,9,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step371569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371571⟩, True.intro⟩, step371572⟩, True.intro⟩
  decide +kernel

theorem step293095 : Forces 13 101 13 [1,3,7,0,6,0,9,5,12,8,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a862d24c831468a41852082902),(385,p 0x64c5a862d244831458a41852082902),(1538,p 0xc5ac318c)] ?_
  decide +kernel

theorem step293096 : Forces 13 101 13 [1,3,7,0,6,0,9,5,0,8,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step202545 : Forces 13 101 12 [1,3,7,0,6,0,9,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step293092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293093⟩, True.intro⟩, step293094⟩, True.intro⟩, True.intro⟩, step293095⟩, True.intro⟩, step293096⟩, True.intro⟩
  decide +kernel

theorem step128054 : Forces 13 101 11 [1,3,7,0,6,0,9,5,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step202545
  decide +kernel

theorem step70407 : Forces 13 101 10 [1,3,7,0,6,0,9,5,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step128054
  decide +kernel

theorem step70408 : Forces 13 101 10 [1,3,7,0,6,0,0,5,9,8,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step70409 : Forces 13 101 10 [1,3,7,0,6,0,0,5,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32844 : Forces 13 101 9 [1,3,7,0,6,0,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70405⟩, True.intro⟩, step70406⟩, step70407⟩, True.intro⟩, step70408⟩, True.intro⟩, step70409⟩, True.intro⟩
  decide +kernel

theorem step32845 : Forces 13 101 9 [1,3,7,0,6,0,0,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14588 : Forces 13 101 8 [1,3,7,0,6,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32840⟩, True.intro⟩, step32841⟩, step32842⟩, True.intro⟩, step32843⟩, step32844⟩, step32845⟩, True.intro⟩
  decide +kernel

theorem step32846 : Forces 13 101 9 [1,3,0,7,6,0,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831439882c518828c2),(1,p 0xcb2c929413447314318824418820c2),(1,p 0x6594c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step32847 : Forces 13 101 9 [1,3,8,7,6,0,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step32848 : Forces 13 101 9 [1,3,0,7,6,8,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step32849 : Forces 13 101 9 [1,3,0,7,6,0,8,5,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step32850 : Forces 13 101 9 [1,3,0,7,6,0,0,5,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step70410 : Forces 13 101 10 [1,3,0,7,6,0,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step70411 : Forces 13 101 10 [1,3,9,7,6,0,0,5,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step70412 : Forces 13 101 10 [1,3,0,7,6,9,0,5,0,8,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step128055 : Forces 13 101 11 [1,3,0,7,6,0,9,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128056 : Forces 13 101 11 [1,3,10,7,6,0,9,5,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step128057 : Forces 13 101 11 [1,3,0,7,6,10,9,5,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step128058 : Forces 13 101 11 [1,3,0,7,6,0,9,5,10,8,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step202546 : Forces 13 101 12 [1,3,0,7,6,0,9,5,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202547 : Forces 13 101 12 [1,3,11,7,6,0,9,5,0,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step202548 : Forces 13 101 12 [1,3,0,7,6,11,9,5,0,8,10,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step202549 : Forces 13 101 12 [1,3,0,7,6,0,9,5,11,8,10,2] [] Required := by
  refine priced 9999 [(476,p 0x4c931439882c518828c2),(476,p 0x4c831431882c518828c2),(477,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step128059 : Forces 13 101 11 [1,3,0,7,6,0,9,5,0,8,10,2] [] Required := by
  refine splitGap ?_ step202546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202547⟩, True.intro⟩, True.intro⟩, step202548⟩, True.intro⟩, True.intro⟩, step202549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70413 : Forces 13 101 10 [1,3,0,7,6,0,9,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128056⟩, True.intro⟩, True.intro⟩, step128057⟩, True.intro⟩, True.intro⟩, step128058⟩, True.intro⟩, step128059⟩, True.intro⟩
  decide +kernel

theorem step70414 : Forces 13 101 10 [1,3,0,7,6,0,0,5,9,8,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step128060 : Forces 13 101 11 [1,3,0,7,6,0,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step128061 : Forces 13 101 11 [1,3,10,7,6,0,0,5,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step293097 : Forces 13 101 13 [1,3,0,7,6,10,0,5,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293098 : Forces 13 101 13 [1,3,12,7,6,10,0,5,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step293099 : Forces 13 101 13 [1,3,0,7,6,10,12,5,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step293100 : Forces 13 101 13 [1,3,0,7,6,10,0,5,12,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202550 : Forces 13 101 12 [1,3,0,7,6,10,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step293097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293099⟩, True.intro⟩, step293100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128062 : Forces 13 101 11 [1,3,0,7,6,10,0,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202550
  decide +kernel

theorem step293101 : Forces 13 101 13 [1,3,0,7,6,0,10,5,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293102 : Forces 13 101 13 [1,3,12,7,6,0,10,5,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step415358 : Forces 13 101 15 [1,3,0,7,6,12,10,5,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415359 : Forces 13 101 15 [1,3,14,7,6,12,10,5,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415360 : Forces 13 101 15 [1,3,0,7,6,12,10,5,14,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371573 : Forces 13 101 14 [1,3,0,7,6,12,10,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step415358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293103 : Forces 13 101 13 [1,3,0,7,6,12,10,5,0,8,9,2] [] Required := by
  refine advance 3 5 ?_ step371573
  decide +kernel

theorem step293104 : Forces 13 101 13 [1,3,0,7,6,0,10,5,12,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202551 : Forces 13 101 12 [1,3,0,7,6,0,10,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step293101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293102⟩, True.intro⟩, True.intro⟩, step293103⟩, True.intro⟩, True.intro⟩, step293104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128063 : Forces 13 101 11 [1,3,0,7,6,0,10,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202551
  decide +kernel

theorem step128064 : Forces 13 101 11 [1,3,0,7,6,0,0,5,10,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step70415 : Forces 13 101 10 [1,3,0,7,6,0,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step128060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128061⟩, True.intro⟩, True.intro⟩, step128062⟩, step128063⟩, True.intro⟩, step128064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32851 : Forces 13 101 9 [1,3,0,7,6,0,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70411⟩, True.intro⟩, True.intro⟩, step70412⟩, step70413⟩, True.intro⟩, step70414⟩, True.intro⟩, step70415⟩, True.intro⟩
  decide +kernel

theorem step70416 : Forces 13 101 10 [1,3,0,7,6,0,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step70417 : Forces 13 101 10 [1,3,9,7,6,0,0,5,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step70418 : Forces 13 101 10 [1,3,0,7,6,9,0,5,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step202552 : Forces 13 101 12 [1,3,0,7,6,0,9,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202553 : Forces 13 101 12 [1,3,11,7,6,0,9,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step293105 : Forces 13 101 13 [1,3,0,7,6,11,9,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293106 : Forces 13 101 13 [1,3,12,7,6,11,9,5,0,0,8,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step293107 : Forces 13 101 13 [1,3,0,7,6,11,9,5,12,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step293108 : Forces 13 101 13 [1,3,0,7,6,11,9,5,0,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step202554 : Forces 13 101 12 [1,3,0,7,6,11,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step293105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293107⟩, step293108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293109 : Forces 13 101 13 [1,3,0,7,6,0,9,5,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293110 : Forces 13 101 13 [1,3,12,7,6,0,9,5,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293111 : Forces 13 101 13 [1,3,0,7,6,12,9,5,11,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step293112 : Forces 13 101 13 [1,3,0,7,6,0,9,5,11,12,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202555 : Forces 13 101 12 [1,3,0,7,6,0,9,5,11,0,8,2] [] Required := by
  refine splitGap ?_ step293109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293110⟩, True.intro⟩, True.intro⟩, step293111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293113 : Forces 13 101 13 [1,3,0,7,6,0,9,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293114 : Forces 13 101 13 [1,3,12,7,6,0,9,5,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step293115 : Forces 13 101 13 [1,3,0,7,6,12,9,5,0,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step293116 : Forces 13 101 13 [1,3,0,7,6,0,9,5,12,11,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202556 : Forces 13 101 12 [1,3,0,7,6,0,9,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step293113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293114⟩, True.intro⟩, True.intro⟩, step293115⟩, True.intro⟩, True.intro⟩, step293116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128065 : Forces 13 101 11 [1,3,0,7,6,0,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202553⟩, True.intro⟩, True.intro⟩, step202554⟩, True.intro⟩, True.intro⟩, step202555⟩, step202556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70419 : Forces 13 101 10 [1,3,0,7,6,0,9,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128065
  decide +kernel

theorem step202557 : Forces 13 101 12 [1,3,0,7,6,0,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step202558 : Forces 13 101 12 [1,3,11,7,6,0,0,5,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step293117 : Forces 13 101 13 [1,3,0,7,6,11,0,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293118 : Forces 13 101 13 [1,3,12,7,6,11,0,5,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step293119 : Forces 13 101 13 [1,3,0,7,6,11,12,5,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step436902 : Forces 13 101 16 [1,3,0,7,6,11,0,5,9,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436903 : Forces 13 101 16 [1,3,15,7,6,11,0,5,9,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step436904 : Forces 13 101 16 [1,3,0,7,6,11,15,5,9,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step415361 : Forces 13 101 15 [1,3,0,7,6,11,0,5,9,12,8,2] [] Required := by
  refine splitGap ?_ step436902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371574 : Forces 13 101 14 [1,3,0,7,6,11,0,5,9,12,8,2] [] Required := by
  refine advance 7 9 ?_ step415361
  decide +kernel

theorem step293120 : Forces 13 101 13 [1,3,0,7,6,11,0,5,9,12,8,2] [] Required := by
  refine advance 3 5 ?_ step371574
  decide +kernel

theorem step202559 : Forces 13 101 12 [1,3,0,7,6,11,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step293117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293119⟩, True.intro⟩, True.intro⟩, step293120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293121 : Forces 13 101 13 [1,3,0,7,6,0,11,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293122 : Forces 13 101 13 [1,3,12,7,6,0,11,5,9,0,8,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step293123 : Forces 13 101 13 [1,3,0,7,6,12,11,5,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step293124 : Forces 13 101 13 [1,3,0,7,6,0,11,5,9,12,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202560 : Forces 13 101 12 [1,3,0,7,6,0,11,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step293121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293122⟩, True.intro⟩, True.intro⟩, step293123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202561 : Forces 13 101 12 [1,3,0,7,6,0,0,5,9,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step128066 : Forces 13 101 11 [1,3,0,7,6,0,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step202557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202558⟩, True.intro⟩, True.intro⟩, step202559⟩, step202560⟩, True.intro⟩, True.intro⟩, step202561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70420 : Forces 13 101 10 [1,3,0,7,6,0,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128066
  decide +kernel

theorem step202562 : Forces 13 101 12 [1,3,0,7,6,0,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step202563 : Forces 13 101 12 [1,3,11,7,6,0,0,5,0,9,8,2] [] Required := by
  refine priced 18 [(1,p 0xc9894134c83143988),(1,p 0xc9294134473143188),(1,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step202564 : Forces 13 101 12 [1,3,0,7,6,11,0,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step293125 : Forces 13 101 13 [1,3,0,7,6,0,11,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293126 : Forces 13 101 13 [1,3,12,7,6,0,11,5,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step415362 : Forces 13 101 15 [1,3,0,7,6,12,11,5,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415363 : Forces 13 101 15 [1,3,14,7,6,12,11,5,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415364 : Forces 13 101 15 [1,3,0,7,6,12,11,5,14,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371575 : Forces 13 101 14 [1,3,0,7,6,12,11,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step415362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293127 : Forces 13 101 13 [1,3,0,7,6,12,11,5,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step371575
  decide +kernel

theorem step293128 : Forces 13 101 13 [1,3,0,7,6,0,11,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202565 : Forces 13 101 12 [1,3,0,7,6,0,11,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step293125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293126⟩, True.intro⟩, True.intro⟩, step293127⟩, True.intro⟩, True.intro⟩, step293128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293129 : Forces 13 101 13 [1,3,0,7,6,0,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step293130 : Forces 13 101 13 [1,3,12,7,6,0,0,5,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step293131 : Forces 13 101 13 [1,3,0,7,6,12,0,5,11,9,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step293132 : Forces 13 101 13 [1,3,0,7,6,0,12,5,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202566 : Forces 13 101 12 [1,3,0,7,6,0,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step293129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293130⟩, True.intro⟩, True.intro⟩, step293131⟩, step293132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128067 : Forces 13 101 11 [1,3,0,7,6,0,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step202562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202563⟩, True.intro⟩, True.intro⟩, step202564⟩, step202565⟩, True.intro⟩, step202566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70421 : Forces 13 101 10 [1,3,0,7,6,0,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step128067
  decide +kernel

theorem step32852 : Forces 13 101 9 [1,3,0,7,6,0,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70417⟩, True.intro⟩, True.intro⟩, step70418⟩, step70419⟩, True.intro⟩, step70420⟩, step70421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14589 : Forces 13 101 8 [1,3,0,7,6,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32847⟩, True.intro⟩, True.intro⟩, step32848⟩, step32849⟩, True.intro⟩, step32850⟩, step32851⟩, step32852⟩, True.intro⟩
  decide +kernel

end Pure13L101
