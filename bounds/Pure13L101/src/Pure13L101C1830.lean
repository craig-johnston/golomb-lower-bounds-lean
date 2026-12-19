import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45431 : Forces 13 101 9 [2,1,0,0,6,0,0,0,0,7,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45432 : Forces 13 101 9 [2,1,8,0,6,0,0,0,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step45433 : Forces 13 101 9 [2,1,0,8,6,0,0,0,0,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x195d344831439882c518828c2),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step156805 : Forces 13 101 11 [2,1,0,0,6,8,0,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step156806 : Forces 13 101 11 [2,1,10,0,6,8,0,0,0,7,5,4] [] Required := by
  refine priced 4 [(1,p 0x5534473982908),(1,p 0x1344739c2908)] ?_
  decide +kernel

theorem step156807 : Forces 13 101 11 [2,1,0,10,6,8,0,0,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step156808 : Forces 13 101 11 [2,1,0,0,6,8,10,0,0,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x2e990838d1c318818c2),(1,p 0x2a890838d1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step238744 : Forces 13 101 12 [2,1,0,0,6,8,0,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step238745 : Forces 13 101 12 [2,1,11,0,6,8,0,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396508 : Forces 13 101 14 [2,1,0,11,6,8,0,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396509 : Forces 13 101 14 [2,1,13,11,6,8,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443320 : Forces 13 101 16 [2,1,0,11,6,8,13,10,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443321 : Forces 13 101 16 [2,1,15,11,6,8,13,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443322 : Forces 13 101 16 [2,1,0,11,6,8,13,10,15,7,5,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step429275 : Forces 13 101 15 [2,1,0,11,6,8,13,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step443320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396510 : Forces 13 101 14 [2,1,0,11,6,8,13,10,0,7,5,4] [] Required := by
  refine advance 4 6 ?_ step429275
  decide +kernel

theorem step396511 : Forces 13 101 14 [2,1,0,11,6,8,0,10,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step334122 : Forces 13 101 13 [2,1,0,11,6,8,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396510⟩, True.intro⟩, step396511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238746 : Forces 13 101 12 [2,1,0,11,6,8,0,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334122
  decide +kernel

theorem step238747 : Forces 13 101 12 [2,1,0,0,6,8,11,10,0,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step238748 : Forces 13 101 12 [2,1,0,0,6,8,0,10,11,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step156809 : Forces 13 101 11 [2,1,0,0,6,8,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step238744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238745⟩, step238746⟩, True.intro⟩, True.intro⟩, step238747⟩, True.intro⟩, step238748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156810 : Forces 13 101 11 [2,1,0,0,6,8,0,0,10,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step93650 : Forces 13 101 10 [2,1,0,0,6,8,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step156805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156806⟩, step156807⟩, True.intro⟩, True.intro⟩, step156808⟩, step156809⟩, step156810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45434 : Forces 13 101 9 [2,1,0,0,6,8,0,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93650
  decide +kernel

theorem step156811 : Forces 13 101 11 [2,1,0,0,6,0,8,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step156812 : Forces 13 101 11 [2,1,10,0,6,0,8,0,0,7,5,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d321071e318a2c420c2104),(1666,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step156813 : Forces 13 101 11 [2,1,0,10,6,0,8,0,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step156814 : Forces 13 101 11 [2,1,0,0,6,10,8,0,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step238749 : Forces 13 101 12 [2,1,0,0,6,0,8,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step238750 : Forces 13 101 12 [2,1,11,0,6,0,8,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396512 : Forces 13 101 14 [2,1,0,11,6,0,8,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396513 : Forces 13 101 14 [2,1,13,11,6,0,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429276 : Forces 13 101 15 [2,1,0,11,6,13,8,10,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429277 : Forces 13 101 15 [2,1,14,11,6,13,8,10,0,7,5,4] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step429278 : Forces 13 101 15 [2,1,0,11,6,13,8,10,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step396514 : Forces 13 101 14 [2,1,0,11,6,13,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step429276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429279 : Forces 13 101 15 [2,1,0,11,6,0,8,10,13,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429280 : Forces 13 101 15 [2,1,14,11,6,0,8,10,13,7,5,4] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step429281 : Forces 13 101 15 [2,1,0,11,6,14,8,10,13,7,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step396515 : Forces 13 101 14 [2,1,0,11,6,0,8,10,13,7,5,4] [] Required := by
  refine splitGap ?_ step429279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429280⟩, True.intro⟩, True.intro⟩, step429281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334123 : Forces 13 101 13 [2,1,0,11,6,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396513⟩, True.intro⟩, True.intro⟩, step396514⟩, True.intro⟩, True.intro⟩, step396515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238751 : Forces 13 101 12 [2,1,0,11,6,0,8,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334123
  decide +kernel

theorem step396516 : Forces 13 101 14 [2,1,0,0,6,11,8,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step396517 : Forces 13 101 14 [2,1,13,0,6,11,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396518 : Forces 13 101 14 [2,1,0,13,6,11,8,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396519 : Forces 13 101 14 [2,1,0,0,6,11,8,10,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step334124 : Forces 13 101 13 [2,1,0,0,6,11,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396517⟩, step396518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238752 : Forces 13 101 12 [2,1,0,0,6,11,8,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334124
  decide +kernel

theorem step238753 : Forces 13 101 12 [2,1,0,0,6,0,8,10,11,7,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156815 : Forces 13 101 11 [2,1,0,0,6,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step238749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238750⟩, step238751⟩, True.intro⟩, step238752⟩, True.intro⟩, True.intro⟩, step238753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156816 : Forces 13 101 11 [2,1,0,0,6,0,8,0,10,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93651 : Forces 13 101 10 [2,1,0,0,6,0,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step156811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156812⟩, step156813⟩, True.intro⟩, step156814⟩, True.intro⟩, step156815⟩, step156816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45435 : Forces 13 101 9 [2,1,0,0,6,0,8,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93651
  decide +kernel

theorem step156817 : Forces 13 101 11 [2,1,0,0,6,0,0,8,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step156818 : Forces 13 101 11 [2,1,10,0,6,0,0,8,0,7,5,4] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step156819 : Forces 13 101 11 [2,1,0,10,6,0,0,8,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step156820 : Forces 13 101 11 [2,1,0,0,6,10,0,8,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step238754 : Forces 13 101 12 [2,1,0,0,6,0,10,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step238755 : Forces 13 101 12 [2,1,11,0,6,0,10,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396520 : Forces 13 101 14 [2,1,0,11,6,0,10,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396521 : Forces 13 101 14 [2,1,13,11,6,0,10,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429282 : Forces 13 101 15 [2,1,0,11,6,13,10,8,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429283 : Forces 13 101 15 [2,1,14,11,6,13,10,8,0,7,5,4] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step429284 : Forces 13 101 15 [2,1,0,11,6,13,10,8,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step396522 : Forces 13 101 14 [2,1,0,11,6,13,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step429282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396523 : Forces 13 101 14 [2,1,0,11,6,0,10,8,13,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step334125 : Forces 13 101 13 [2,1,0,11,6,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396521⟩, True.intro⟩, True.intro⟩, step396522⟩, True.intro⟩, True.intro⟩, step396523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238756 : Forces 13 101 12 [2,1,0,11,6,0,10,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334125
  decide +kernel

theorem step396524 : Forces 13 101 14 [2,1,0,0,6,11,10,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step396525 : Forces 13 101 14 [2,1,13,0,6,11,10,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429285 : Forces 13 101 15 [2,1,0,13,6,11,10,8,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429286 : Forces 13 101 15 [2,1,14,13,6,11,10,8,0,7,5,4] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step429287 : Forces 13 101 15 [2,1,0,13,6,11,10,8,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step396526 : Forces 13 101 14 [2,1,0,13,6,11,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step429285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396527 : Forces 13 101 14 [2,1,0,0,6,11,10,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step334126 : Forces 13 101 13 [2,1,0,0,6,11,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396525⟩, step396526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238757 : Forces 13 101 12 [2,1,0,0,6,11,10,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334126
  decide +kernel

theorem step238758 : Forces 13 101 12 [2,1,0,0,6,0,10,8,11,7,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156821 : Forces 13 101 11 [2,1,0,0,6,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step238754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238755⟩, step238756⟩, True.intro⟩, step238757⟩, True.intro⟩, True.intro⟩, step238758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156822 : Forces 13 101 11 [2,1,0,0,6,0,0,8,10,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93652 : Forces 13 101 10 [2,1,0,0,6,0,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step156817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156818⟩, step156819⟩, True.intro⟩, step156820⟩, step156821⟩, True.intro⟩, step156822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45436 : Forces 13 101 9 [2,1,0,0,6,0,0,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93652
  decide +kernel

theorem step45437 : Forces 13 101 9 [2,1,0,0,6,0,0,0,8,7,5,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20047 : Forces 13 101 8 [2,1,0,0,6,0,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step45431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45432⟩, step45433⟩, True.intro⟩, step45434⟩, step45435⟩, step45436⟩, step45437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20048 : Forces 13 101 8 [2,1,0,0,0,6,0,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20049 : Forces 13 101 8 [2,1,7,0,0,6,0,0,0,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x32aa688e730d2c420c2104),(1,p 0x5534cf1ce61a2108)] ?_
  decide +kernel

end Pure13L101
