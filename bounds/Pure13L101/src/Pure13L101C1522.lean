import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8725 : Forces 13 101 7 [1,0,0,0,5,0,0,4,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step41710 : Forces 13 101 9 [1,6,0,0,5,0,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step86163 : Forces 13 101 10 [1,6,8,0,5,0,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step86164 : Forces 13 101 10 [1,6,8,9,5,0,0,4,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step86165 : Forces 13 101 10 [1,6,8,0,5,9,0,4,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step147456 : Forces 13 101 11 [1,6,8,0,5,0,9,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147457 : Forces 13 101 11 [1,6,8,10,5,0,9,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step147458 : Forces 13 101 11 [1,6,8,0,5,10,9,4,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step147459 : Forces 13 101 11 [1,6,8,0,5,0,9,4,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147460 : Forces 13 101 11 [1,6,8,0,5,0,9,4,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step86166 : Forces 13 101 10 [1,6,8,0,5,0,9,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147457⟩, True.intro⟩, step147458⟩, True.intro⟩, True.intro⟩, step147459⟩, True.intro⟩, step147460⟩, True.intro⟩
  decide +kernel

theorem step86167 : Forces 13 101 10 [1,6,8,0,5,0,0,4,9,3,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316918b41554a31478c41852082902),(625,p 0x3262d4316918b41544831468c41852082902),(892,p 0xc98b5113c63142908)] ?_
  decide +kernel

theorem step86168 : Forces 13 101 10 [1,6,8,0,5,0,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step41711 : Forces 13 101 9 [1,6,8,0,5,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86164⟩, True.intro⟩, step86165⟩, step86166⟩, True.intro⟩, step86167⟩, True.intro⟩, step86168⟩, True.intro⟩
  decide +kernel

theorem step41712 : Forces 13 101 9 [1,6,0,8,5,0,0,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step86169 : Forces 13 101 10 [1,6,0,0,5,8,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step147461 : Forces 13 101 11 [1,6,9,0,5,8,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147462 : Forces 13 101 11 [1,6,9,10,5,8,0,4,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step147463 : Forces 13 101 11 [1,6,9,0,5,8,10,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147464 : Forces 13 101 11 [1,6,9,0,5,8,0,4,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step147465 : Forces 13 101 11 [1,6,9,0,5,8,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step86170 : Forces 13 101 10 [1,6,9,0,5,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147462⟩, True.intro⟩, True.intro⟩, step147463⟩, True.intro⟩, step147464⟩, True.intro⟩, step147465⟩, True.intro⟩
  decide +kernel

theorem step86171 : Forces 13 101 10 [1,6,0,9,5,8,0,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step86172 : Forces 13 101 10 [1,6,0,0,5,8,9,4,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step86173 : Forces 13 101 10 [1,6,0,0,5,8,0,4,9,3,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step147466 : Forces 13 101 11 [1,6,0,0,5,8,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step441392 : Forces 13 101 16 [1,6,10,0,5,8,0,4,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step441393 : Forces 13 101 16 [1,6,10,15,5,8,0,4,0,3,9,2] [] Required := by
  refine priced 9 [(1,p 0x3262504c839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step441394 : Forces 13 101 16 [1,6,10,0,5,8,15,4,0,3,9,2] [] Required := by
  refine priced 10000 [(3333,p 0xa4a42908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step441395 : Forces 13 101 16 [1,6,10,0,5,8,0,4,15,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x990730839468c41852082902),(2308,p 0x839c2108)] ?_
  decide +kernel

theorem step424374 : Forces 13 101 15 [1,6,10,0,5,8,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step441392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441393⟩, True.intro⟩, True.intro⟩, step441394⟩, True.intro⟩, step441395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387555 : Forces 13 101 14 [1,6,10,0,5,8,0,4,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424374
  decide +kernel

theorem step318576 : Forces 13 101 13 [1,6,10,0,5,8,0,4,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step387555
  decide +kernel

theorem step225410 : Forces 13 101 12 [1,6,10,0,5,8,0,4,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318576
  decide +kernel

theorem step147467 : Forces 13 101 11 [1,6,10,0,5,8,0,4,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225410
  decide +kernel

theorem step147468 : Forces 13 101 11 [1,6,0,10,5,8,0,4,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step147469 : Forces 13 101 11 [1,6,0,0,5,8,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147470 : Forces 13 101 11 [1,6,0,0,5,8,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86174 : Forces 13 101 10 [1,6,0,0,5,8,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147467⟩, step147468⟩, True.intro⟩, True.intro⟩, step147469⟩, True.intro⟩, step147470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41713 : Forces 13 101 9 [1,6,0,0,5,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86170⟩, step86171⟩, True.intro⟩, True.intro⟩, step86172⟩, True.intro⟩, step86173⟩, True.intro⟩, step86174⟩, True.intro⟩
  decide +kernel

theorem step86175 : Forces 13 101 10 [1,6,0,0,5,0,8,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step147471 : Forces 13 101 11 [1,6,9,0,5,0,8,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147472 : Forces 13 101 11 [1,6,9,10,5,0,8,4,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step147473 : Forces 13 101 11 [1,6,9,0,5,10,8,4,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step147474 : Forces 13 101 11 [1,6,9,0,5,0,8,4,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step147475 : Forces 13 101 11 [1,6,9,0,5,0,8,4,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step86176 : Forces 13 101 10 [1,6,9,0,5,0,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147472⟩, True.intro⟩, step147473⟩, True.intro⟩, True.intro⟩, step147474⟩, True.intro⟩, step147475⟩, True.intro⟩
  decide +kernel

theorem step86177 : Forces 13 101 10 [1,6,0,9,5,0,8,4,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step86178 : Forces 13 101 10 [1,6,0,0,5,9,8,4,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step86179 : Forces 13 101 10 [1,6,0,0,5,0,8,4,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step86180 : Forces 13 101 10 [1,6,0,0,5,0,8,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step41714 : Forces 13 101 9 [1,6,0,0,5,0,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86176⟩, step86177⟩, True.intro⟩, step86178⟩, True.intro⟩, True.intro⟩, step86179⟩, True.intro⟩, step86180⟩, True.intro⟩
  decide +kernel

theorem step41715 : Forces 13 101 9 [1,6,0,0,5,0,0,4,8,3,0,2] [] Required := by
  refine priced 10003 [(269,p 0x64c5a862d2316832a94629134618830c2),(215,p 0x64c5a862d231682a990628d34518828c2),(215,p 0x64c5a862d231682a88e628d2c518828c2),(215,p 0x3262d431692278c628d24318818c2),(215,p 0x3262d431692278c628b24318818c2),(323,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step86181 : Forces 13 101 10 [1,6,0,0,5,0,0,4,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step86182 : Forces 13 101 10 [1,6,9,0,5,0,0,4,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x1494913463142908)] ?_
  decide +kernel

theorem step86183 : Forces 13 101 10 [1,6,0,9,5,0,0,4,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step318577 : Forces 13 101 13 [1,6,0,0,5,9,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step441396 : Forces 13 101 16 [1,6,12,0,5,9,0,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step448297 : Forces 13 101 17 [1,6,12,15,5,9,0,4,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448298 : Forces 13 101 17 [1,6,12,15,5,9,16,4,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step448299 : Forces 13 101 17 [1,6,12,15,5,9,0,4,16,3,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step441397 : Forces 13 101 16 [1,6,12,15,5,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step448297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448298⟩, True.intro⟩, step448299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441398 : Forces 13 101 16 [1,6,12,0,5,9,15,4,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step441399 : Forces 13 101 16 [1,6,12,0,5,9,0,4,15,3,8,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step424375 : Forces 13 101 15 [1,6,12,0,5,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441397⟩, True.intro⟩, True.intro⟩, step441398⟩, True.intro⟩, step441399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387556 : Forces 13 101 14 [1,6,12,0,5,9,0,4,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step424375
  decide +kernel

theorem step318578 : Forces 13 101 13 [1,6,12,0,5,9,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387556
  decide +kernel

theorem step441400 : Forces 13 101 16 [1,6,0,12,5,9,0,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step448300 : Forces 13 101 17 [1,6,15,12,5,9,0,4,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448301 : Forces 13 101 17 [1,6,15,12,5,9,16,4,0,3,8,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step448302 : Forces 13 101 17 [1,6,15,12,5,9,0,4,16,3,8,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step441401 : Forces 13 101 16 [1,6,15,12,5,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step448300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448301⟩, True.intro⟩, step448302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448303 : Forces 13 101 17 [1,6,0,12,5,9,15,4,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448304 : Forces 13 101 17 [1,6,16,12,5,9,15,4,0,3,8,2] [] Required := by
  refine collision 2 4 5 8 28 ?_
  decide +kernel

theorem step448305 : Forces 13 101 17 [1,6,0,12,5,9,15,4,16,3,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step441402 : Forces 13 101 16 [1,6,0,12,5,9,15,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step448303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441403 : Forces 13 101 16 [1,6,0,12,5,9,0,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step424376 : Forces 13 101 15 [1,6,0,12,5,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441402⟩, True.intro⟩, step441403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387557 : Forces 13 101 14 [1,6,0,12,5,9,0,4,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step424376
  decide +kernel

theorem step318579 : Forces 13 101 13 [1,6,0,12,5,9,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387557
  decide +kernel

theorem step441404 : Forces 13 101 16 [1,6,0,0,5,9,12,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step441405 : Forces 13 101 16 [1,6,15,0,5,9,12,4,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step450290 : Forces 13 101 18 [1,6,0,15,5,9,12,4,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450799 : Forces 13 101 19 [1,6,17,15,5,9,12,4,0,3,8,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450800 : Forces 13 101 19 [1,6,17,15,5,9,12,4,18,3,8,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step450291 : Forces 13 101 18 [1,6,17,15,5,9,12,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step450799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450292 : Forces 13 101 18 [1,6,0,15,5,9,12,4,17,3,8,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step448306 : Forces 13 101 17 [1,6,0,15,5,9,12,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step450290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441406 : Forces 13 101 16 [1,6,0,15,5,9,12,4,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step448306
  decide +kernel

theorem step441407 : Forces 13 101 16 [1,6,0,0,5,9,12,4,15,3,8,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step424377 : Forces 13 101 15 [1,6,0,0,5,9,12,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441405⟩, step441406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387558 : Forces 13 101 14 [1,6,0,0,5,9,12,4,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step424377
  decide +kernel

theorem step318580 : Forces 13 101 13 [1,6,0,0,5,9,12,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387558
  decide +kernel

theorem step318581 : Forces 13 101 13 [1,6,0,0,5,9,0,4,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step225411 : Forces 13 101 12 [1,6,0,0,5,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318578⟩, step318579⟩, True.intro⟩, True.intro⟩, step318580⟩, True.intro⟩, step318581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147476 : Forces 13 101 11 [1,6,0,0,5,9,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225411
  decide +kernel

theorem step86184 : Forces 13 101 10 [1,6,0,0,5,9,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147476
  decide +kernel

theorem step86185 : Forces 13 101 10 [1,6,0,0,5,0,9,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step86186 : Forces 13 101 10 [1,6,0,0,5,0,0,4,9,3,8,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step41716 : Forces 13 101 9 [1,6,0,0,5,0,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step86181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86182⟩, step86183⟩, True.intro⟩, step86184⟩, step86185⟩, True.intro⟩, step86186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18936 : Forces 13 101 8 [1,6,0,0,5,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41711⟩, step41712⟩, True.intro⟩, step41713⟩, step41714⟩, True.intro⟩, step41715⟩, True.intro⟩, step41716⟩, True.intro⟩
  decide +kernel

theorem step8726 : Forces 13 101 7 [1,6,0,0,5,0,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18936
  decide +kernel

theorem step18937 : Forces 13 101 8 [1,0,6,0,5,0,0,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step86187 : Forces 13 101 10 [1,7,6,0,5,0,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step86188 : Forces 13 101 10 [1,7,6,9,5,0,0,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step86189 : Forces 13 101 10 [1,7,6,0,5,9,0,4,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step86190 : Forces 13 101 10 [1,7,6,0,5,0,9,4,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86191 : Forces 13 101 10 [1,7,6,0,5,0,0,4,9,3,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86192 : Forces 13 101 10 [1,7,6,0,5,0,0,4,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41717 : Forces 13 101 9 [1,7,6,0,5,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86188⟩, True.intro⟩, step86189⟩, step86190⟩, True.intro⟩, step86191⟩, True.intro⟩, step86192⟩, True.intro⟩
  decide +kernel

theorem step18938 : Forces 13 101 8 [1,7,6,0,5,0,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41717
  decide +kernel

theorem step18939 : Forces 13 101 8 [1,0,6,7,5,0,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step41718 : Forces 13 101 9 [1,0,6,0,5,7,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step147477 : Forces 13 101 11 [1,8,6,0,5,7,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147478 : Forces 13 101 11 [1,8,6,10,5,7,0,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step147479 : Forces 13 101 11 [1,8,6,0,5,7,10,4,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step147480 : Forces 13 101 11 [1,8,6,0,5,7,0,4,10,3,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step147481 : Forces 13 101 11 [1,8,6,0,5,7,0,4,0,3,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step86193 : Forces 13 101 10 [1,8,6,0,5,7,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147478⟩, True.intro⟩, True.intro⟩, step147479⟩, True.intro⟩, step147480⟩, True.intro⟩, step147481⟩, True.intro⟩
  decide +kernel

theorem step41719 : Forces 13 101 9 [1,8,6,0,5,7,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step86193
  decide +kernel

theorem step41720 : Forces 13 101 9 [1,0,6,8,5,7,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41721 : Forces 13 101 9 [1,0,6,0,5,7,8,4,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step41722 : Forces 13 101 9 [1,0,6,0,5,7,0,4,8,3,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step86194 : Forces 13 101 10 [1,0,6,0,5,7,0,4,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step86195 : Forces 13 101 10 [1,9,6,0,5,7,0,4,0,3,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step86196 : Forces 13 101 10 [1,0,6,9,5,7,0,4,0,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step86197 : Forces 13 101 10 [1,0,6,0,5,7,9,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step86198 : Forces 13 101 10 [1,0,6,0,5,7,0,4,9,3,8,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step41723 : Forces 13 101 9 [1,0,6,0,5,7,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step86194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86195⟩, True.intro⟩, step86196⟩, True.intro⟩, True.intro⟩, step86197⟩, True.intro⟩, step86198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18940 : Forces 13 101 8 [1,0,6,0,5,7,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41719⟩, True.intro⟩, step41720⟩, True.intro⟩, True.intro⟩, step41721⟩, True.intro⟩, step41722⟩, True.intro⟩, step41723⟩, True.intro⟩
  decide +kernel

theorem step41724 : Forces 13 101 9 [1,0,6,0,5,0,7,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step147482 : Forces 13 101 11 [1,8,6,0,5,0,7,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147483 : Forces 13 101 11 [1,8,6,10,5,0,7,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step147484 : Forces 13 101 11 [1,8,6,0,5,10,7,4,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step147485 : Forces 13 101 11 [1,8,6,0,5,0,7,4,10,3,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step147486 : Forces 13 101 11 [1,8,6,0,5,0,7,4,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step86199 : Forces 13 101 10 [1,8,6,0,5,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147483⟩, True.intro⟩, step147484⟩, True.intro⟩, True.intro⟩, step147485⟩, True.intro⟩, step147486⟩, True.intro⟩
  decide +kernel

theorem step41725 : Forces 13 101 9 [1,8,6,0,5,0,7,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step86199
  decide +kernel

theorem step41726 : Forces 13 101 9 [1,0,6,8,5,0,7,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41727 : Forces 13 101 9 [1,0,6,0,5,8,7,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41728 : Forces 13 101 9 [1,0,6,0,5,0,7,4,8,3,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step41729 : Forces 13 101 9 [1,0,6,0,5,0,7,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step18941 : Forces 13 101 8 [1,0,6,0,5,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41725⟩, True.intro⟩, step41726⟩, True.intro⟩, step41727⟩, True.intro⟩, True.intro⟩, step41728⟩, True.intro⟩, step41729⟩, True.intro⟩
  decide +kernel

theorem step18942 : Forces 13 101 8 [1,0,6,0,5,0,0,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f1483162882),(1,p 0x3262d431692688e628d1083122082),(1,p 0x64c5a889e318a14840e1882)] ?_
  decide +kernel

theorem step41730 : Forces 13 101 9 [1,0,6,0,5,0,0,4,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step41731 : Forces 13 101 9 [1,8,6,0,5,0,0,4,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41732 : Forces 13 101 9 [1,0,6,8,5,0,0,4,0,3,7,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step41733 : Forces 13 101 9 [1,0,6,0,5,8,0,4,0,3,7,2] [] Required := by
  refine priced 10002 [(429,p 0xc98941520e610728f1883162882),(571,p 0xc98941320e610728d1883122082),(143,p 0xa94941120e610728d14830e1882),(1286,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step41734 : Forces 13 101 9 [1,0,6,0,5,0,8,4,0,3,7,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step41735 : Forces 13 101 9 [1,0,6,0,5,0,0,4,8,3,7,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step18943 : Forces 13 101 8 [1,0,6,0,5,0,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step41730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41731⟩, True.intro⟩, step41732⟩, True.intro⟩, step41733⟩, step41734⟩, True.intro⟩, step41735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8727 : Forces 13 101 7 [1,0,6,0,5,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18938⟩, True.intro⟩, step18939⟩, True.intro⟩, step18940⟩, step18941⟩, True.intro⟩, step18942⟩, True.intro⟩, step18943⟩, True.intro⟩
  decide +kernel

theorem step8728 : Forces 13 101 7 [1,0,0,6,5,0,0,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step18944 : Forces 13 101 8 [1,0,0,0,5,6,0,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step86200 : Forces 13 101 10 [1,7,0,0,5,6,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step147487 : Forces 13 101 11 [1,7,9,0,5,6,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147488 : Forces 13 101 11 [1,7,9,10,5,6,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step147489 : Forces 13 101 11 [1,7,9,0,5,6,10,4,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step147490 : Forces 13 101 11 [1,7,9,0,5,6,0,4,10,3,0,2] [] Required := by
  refine collision 0 3 7 10 17 ?_
  decide +kernel

theorem step424378 : Forces 13 101 15 [1,7,9,0,5,6,0,4,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step424379 : Forces 13 101 15 [1,7,9,14,5,6,0,4,0,3,10,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step424380 : Forces 13 101 15 [1,7,9,0,5,6,14,4,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a02908),(2,p 0x2108)] ?_
  decide +kernel

theorem step424381 : Forces 13 101 15 [1,7,9,0,5,6,0,4,14,3,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step387559 : Forces 13 101 14 [1,7,9,0,5,6,0,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step424378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424379⟩, True.intro⟩, True.intro⟩, step424380⟩, True.intro⟩, step424381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318582 : Forces 13 101 13 [1,7,9,0,5,6,0,4,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387559
  decide +kernel

theorem step225412 : Forces 13 101 12 [1,7,9,0,5,6,0,4,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318582
  decide +kernel

theorem step147491 : Forces 13 101 11 [1,7,9,0,5,6,0,4,0,3,10,2] [] Required := by
  refine advance 4 6 ?_ step225412
  decide +kernel

theorem step86201 : Forces 13 101 10 [1,7,9,0,5,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147488⟩, True.intro⟩, True.intro⟩, step147489⟩, True.intro⟩, step147490⟩, True.intro⟩, step147491⟩, True.intro⟩
  decide +kernel

theorem step86202 : Forces 13 101 10 [1,7,0,9,5,6,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(278,p 0x3262d45494a039ce),(556,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step86203 : Forces 13 101 10 [1,7,0,0,5,6,9,4,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step86204 : Forces 13 101 10 [1,7,0,0,5,6,0,4,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step86205 : Forces 13 101 10 [1,7,0,0,5,6,0,4,0,3,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step41736 : Forces 13 101 9 [1,7,0,0,5,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86201⟩, step86202⟩, True.intro⟩, True.intro⟩, step86203⟩, True.intro⟩, step86204⟩, True.intro⟩, step86205⟩, True.intro⟩
  decide +kernel

theorem step18945 : Forces 13 101 8 [1,7,0,0,5,6,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41736
  decide +kernel

theorem step41737 : Forces 13 101 9 [1,0,7,0,5,6,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step147492 : Forces 13 101 11 [1,8,7,0,5,6,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147493 : Forces 13 101 11 [1,8,7,10,5,6,0,4,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step147494 : Forces 13 101 11 [1,8,7,0,5,6,10,4,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step147495 : Forces 13 101 11 [1,8,7,0,5,6,0,4,10,3,0,2] [] Required := by
  refine priced 10003 [(469,p 0x19316a18b48c5a0a94730a39478c41862083102),(781,p 0x3262d431692241cc1ce51a2106),(391,p 0x64c5a82908)] ?_
  decide +kernel

theorem step147496 : Forces 13 101 11 [1,8,7,0,5,6,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step86206 : Forces 13 101 10 [1,8,7,0,5,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147493⟩, True.intro⟩, True.intro⟩, step147494⟩, True.intro⟩, step147495⟩, True.intro⟩, step147496⟩, True.intro⟩
  decide +kernel

theorem step41738 : Forces 13 101 9 [1,8,7,0,5,6,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step86206
  decide +kernel

theorem step41739 : Forces 13 101 9 [1,0,7,8,5,6,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41740 : Forces 13 101 9 [1,0,7,0,5,6,8,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41741 : Forces 13 101 9 [1,0,7,0,5,6,0,4,8,3,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step41742 : Forces 13 101 9 [1,0,7,0,5,6,0,4,0,3,8,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step18946 : Forces 13 101 8 [1,0,7,0,5,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41738⟩, True.intro⟩, step41739⟩, True.intro⟩, True.intro⟩, step41740⟩, True.intro⟩, step41741⟩, True.intro⟩, step41742⟩, True.intro⟩
  decide +kernel

theorem step18947 : Forces 13 101 8 [1,0,0,7,5,6,0,4,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18948 : Forces 13 101 8 [1,0,0,0,5,6,7,4,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step18949 : Forces 13 101 8 [1,0,0,0,5,6,0,4,7,3,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step18950 : Forces 13 101 8 [1,0,0,0,5,6,0,4,0,3,7,2] [] Required := by
  refine priced 10003 [(556,p 0x1931282241cc20e51a6922082),(1111,p 0x1729282241cc20e51a48e1882),(1111,p 0x1238a1082)] ?_
  decide +kernel

theorem step8729 : Forces 13 101 7 [1,0,0,0,5,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18945⟩, step18946⟩, step18947⟩, True.intro⟩, True.intro⟩, step18948⟩, True.intro⟩, step18949⟩, True.intro⟩, step18950⟩, True.intro⟩
  decide +kernel

theorem step18951 : Forces 13 101 8 [1,0,0,0,5,0,6,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step86207 : Forces 13 101 10 [1,7,0,0,5,0,6,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step225413 : Forces 13 101 12 [1,7,9,0,5,0,6,4,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step225414 : Forces 13 101 12 [1,7,9,11,5,0,6,4,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step225415 : Forces 13 101 12 [1,7,9,0,5,11,6,4,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step225416 : Forces 13 101 12 [1,7,9,0,5,0,6,4,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step225417 : Forces 13 101 12 [1,7,9,0,5,0,6,4,0,3,11,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step147497 : Forces 13 101 11 [1,7,9,0,5,0,6,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step225413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225414⟩, True.intro⟩, step225415⟩, True.intro⟩, True.intro⟩, step225416⟩, True.intro⟩, step225417⟩, True.intro⟩
  decide +kernel

theorem step86208 : Forces 13 101 10 [1,7,9,0,5,0,6,4,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step147497
  decide +kernel

theorem step86209 : Forces 13 101 10 [1,7,0,9,5,0,6,4,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step86210 : Forces 13 101 10 [1,7,0,0,5,9,6,4,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step86211 : Forces 13 101 10 [1,7,0,0,5,0,6,4,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step86212 : Forces 13 101 10 [1,7,0,0,5,0,6,4,0,3,9,2] [] Required := by
  refine priced 9998 [(769,p 0xc98940c49c990628f2c518828c2),(2308,p 0x18c61218c6),(769,p 0x631818c6)] ?_
  decide +kernel

theorem step41743 : Forces 13 101 9 [1,7,0,0,5,0,6,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86208⟩, step86209⟩, True.intro⟩, step86210⟩, True.intro⟩, True.intro⟩, step86211⟩, True.intro⟩, step86212⟩, True.intro⟩
  decide +kernel

theorem step18952 : Forces 13 101 8 [1,7,0,0,5,0,6,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41743
  decide +kernel

theorem step41744 : Forces 13 101 9 [1,0,7,0,5,0,6,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step225418 : Forces 13 101 12 [1,8,7,0,5,0,6,4,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step225419 : Forces 13 101 12 [1,8,7,11,5,0,6,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step225420 : Forces 13 101 12 [1,8,7,0,5,11,6,4,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step225421 : Forces 13 101 12 [1,8,7,0,5,0,6,4,11,3,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step225422 : Forces 13 101 12 [1,8,7,0,5,0,6,4,0,3,11,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step147498 : Forces 13 101 11 [1,8,7,0,5,0,6,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step225418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225419⟩, True.intro⟩, step225420⟩, True.intro⟩, True.intro⟩, step225421⟩, True.intro⟩, step225422⟩, True.intro⟩
  decide +kernel

theorem step86213 : Forces 13 101 10 [1,8,7,0,5,0,6,4,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step147498
  decide +kernel

theorem step41745 : Forces 13 101 9 [1,8,7,0,5,0,6,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step86213
  decide +kernel

theorem step41746 : Forces 13 101 9 [1,0,7,8,5,0,6,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41747 : Forces 13 101 9 [1,0,7,0,5,8,6,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41748 : Forces 13 101 9 [1,0,7,0,5,0,6,4,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step41749 : Forces 13 101 9 [1,0,7,0,5,0,6,4,0,3,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step18953 : Forces 13 101 8 [1,0,7,0,5,0,6,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41745⟩, True.intro⟩, step41746⟩, True.intro⟩, step41747⟩, True.intro⟩, True.intro⟩, step41748⟩, True.intro⟩, step41749⟩, True.intro⟩
  decide +kernel

theorem step18954 : Forces 13 101 8 [1,0,0,7,5,0,6,4,0,3,0,2] [] Required := by
  refine priced 10004 [(264,p 0x64c5a8c98940c49ca9062883107962882),(88,p 0x64c5a8c96940a49c89062883107962882),(264,p 0x64c5a8c96940a49c89062883106962882),(35,p 0x64c5a8c96940a49c88e62863105962882),(353,p 0x64c5a8c94940a49c88e62863105962882),(633,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step18955 : Forces 13 101 8 [1,0,0,0,5,7,6,4,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x64c5a8c98940c49c624c31252a89e3882),(1334,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step18956 : Forces 13 101 8 [1,0,0,0,5,0,6,4,7,3,0,2] [] Required := by
  refine collision 6 8 8 10 10 ?_
  decide +kernel

theorem step18957 : Forces 13 101 8 [1,0,0,0,5,0,6,4,0,3,7,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step8730 : Forces 13 101 7 [1,0,0,0,5,0,6,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18952⟩, step18953⟩, step18954⟩, True.intro⟩, step18955⟩, True.intro⟩, True.intro⟩, step18956⟩, True.intro⟩, step18957⟩, True.intro⟩
  decide +kernel

theorem step8731 : Forces 13 101 7 [1,0,0,0,5,0,0,4,6,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

theorem step18958 : Forces 13 101 8 [1,0,0,0,5,0,0,4,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step18959 : Forces 13 101 8 [1,7,0,0,5,0,0,4,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18960 : Forces 13 101 8 [1,0,7,0,5,0,0,4,0,3,6,2] [] Required := by
  refine priced 10001 [(667,p 0x1931282a890628d1883162882),(333,p 0x1931282a890628d1883122082),(667,p 0x89a318a10840a1082),(666,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step18961 : Forces 13 101 8 [1,0,0,7,5,0,0,4,0,3,6,2] [] Required := by
  refine priced 10 [(1,p 0x1931282a89062883106962882)] ?_
  decide +kernel

theorem step18962 : Forces 13 101 8 [1,0,0,0,5,7,0,4,0,3,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1931282241cc20e51a6922082),(1111,p 0x1729282241cc20e51a48e1882),(1111,p 0x1238a1082)] ?_
  decide +kernel

theorem step18963 : Forces 13 101 8 [1,0,0,0,5,0,7,4,0,3,6,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step18964 : Forces 13 101 8 [1,0,0,0,5,0,0,4,7,3,6,2] [] Required := by
  refine collision 7 9 9 12 11 ?_
  decide +kernel

theorem step8732 : Forces 13 101 7 [1,0,0,0,5,0,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step18958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18959⟩, step18960⟩, step18961⟩, True.intro⟩, step18962⟩, step18963⟩, True.intro⟩, step18964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3294 : Forces 13 101 6 [1,0,0,0,5,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step8725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8726⟩, step8727⟩, step8728⟩, True.intro⟩, step8729⟩, step8730⟩, True.intro⟩, step8731⟩, True.intro⟩, step8732⟩, True.intro⟩
  decide +kernel

theorem step8733 : Forces 13 101 7 [1,0,0,0,0,5,0,4,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

end Pure13L101
