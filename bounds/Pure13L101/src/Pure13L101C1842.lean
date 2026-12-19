import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45515 : Forces 13 101 9 [2,1,0,0,0,0,6,0,0,7,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45516 : Forces 13 101 9 [2,1,8,0,0,0,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157111 : Forces 13 101 11 [2,1,0,8,0,0,6,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157112 : Forces 13 101 11 [2,1,10,8,0,0,6,0,0,7,5,4] [] Required := by
  refine priced 10 [(1,p 0x3299283913c52902946),(1,p 0x2a99283913c52902946)] ?_
  decide +kernel

theorem step239536 : Forces 13 101 12 [2,1,0,8,10,0,6,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239537 : Forces 13 101 12 [2,1,11,8,10,0,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396770 : Forces 13 101 14 [2,1,0,8,10,11,6,0,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step396771 : Forces 13 101 14 [2,1,13,8,10,11,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429402 : Forces 13 101 15 [2,1,0,8,10,11,6,13,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429403 : Forces 13 101 15 [2,1,14,8,10,11,6,13,0,7,5,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step429404 : Forces 13 101 15 [2,1,0,8,10,11,6,13,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step396772 : Forces 13 101 14 [2,1,0,8,10,11,6,13,0,7,5,4] [] Required := by
  refine splitGap ?_ step429402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396773 : Forces 13 101 14 [2,1,0,8,10,11,6,0,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step334979 : Forces 13 101 13 [2,1,0,8,10,11,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step396770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396772⟩, step396773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239538 : Forces 13 101 12 [2,1,0,8,10,11,6,0,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334979
  decide +kernel

theorem step396774 : Forces 13 101 14 [2,1,0,8,10,0,6,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396775 : Forces 13 101 14 [2,1,13,8,10,0,6,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429405 : Forces 13 101 15 [2,1,0,8,10,13,6,11,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429406 : Forces 13 101 15 [2,1,14,8,10,13,6,11,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step429407 : Forces 13 101 15 [2,1,0,8,10,13,6,11,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step396776 : Forces 13 101 14 [2,1,0,8,10,13,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step429405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429408 : Forces 13 101 15 [2,1,0,8,10,0,6,11,13,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429409 : Forces 13 101 15 [2,1,14,8,10,0,6,11,13,7,5,4] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step429410 : Forces 13 101 15 [2,1,0,8,10,14,6,11,13,7,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step396777 : Forces 13 101 14 [2,1,0,8,10,0,6,11,13,7,5,4] [] Required := by
  refine splitGap ?_ step429408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429409⟩, True.intro⟩, True.intro⟩, step429410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334980 : Forces 13 101 13 [2,1,0,8,10,0,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step396774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396775⟩, True.intro⟩, True.intro⟩, step396776⟩, True.intro⟩, True.intro⟩, step396777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239539 : Forces 13 101 12 [2,1,0,8,10,0,6,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334980
  decide +kernel

theorem step239540 : Forces 13 101 12 [2,1,0,8,10,0,6,0,11,7,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step157113 : Forces 13 101 11 [2,1,0,8,10,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step239536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239537⟩, True.intro⟩, True.intro⟩, step239538⟩, True.intro⟩, step239539⟩, step239540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157114 : Forces 13 101 11 [2,1,0,8,0,10,6,0,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step157115 : Forces 13 101 11 [2,1,0,8,0,0,6,10,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step157116 : Forces 13 101 11 [2,1,0,8,0,0,6,0,10,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step93701 : Forces 13 101 10 [2,1,0,8,0,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step157111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157112⟩, True.intro⟩, step157113⟩, step157114⟩, True.intro⟩, step157115⟩, step157116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45517 : Forces 13 101 9 [2,1,0,8,0,0,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93701
  decide +kernel

theorem step157117 : Forces 13 101 11 [2,1,0,0,8,0,6,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step157118 : Forces 13 101 11 [2,1,10,0,8,0,6,0,0,7,5,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d321071e318a2c420c2104),(1666,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step239541 : Forces 13 101 12 [2,1,0,10,8,0,6,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239542 : Forces 13 101 12 [2,1,11,10,8,0,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396778 : Forces 13 101 14 [2,1,0,10,8,11,6,0,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step396779 : Forces 13 101 14 [2,1,13,10,8,11,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396780 : Forces 13 101 14 [2,1,0,10,8,11,6,13,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step396781 : Forces 13 101 14 [2,1,0,10,8,11,6,0,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step334981 : Forces 13 101 13 [2,1,0,10,8,11,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step396778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396780⟩, step396781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239543 : Forces 13 101 12 [2,1,0,10,8,11,6,0,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334981
  decide +kernel

theorem step396782 : Forces 13 101 14 [2,1,0,10,8,0,6,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396783 : Forces 13 101 14 [2,1,13,10,8,0,6,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429411 : Forces 13 101 15 [2,1,0,10,8,13,6,11,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429412 : Forces 13 101 15 [2,1,14,10,8,13,6,11,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step429413 : Forces 13 101 15 [2,1,0,10,8,13,6,11,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step396784 : Forces 13 101 14 [2,1,0,10,8,13,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step429411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429414 : Forces 13 101 15 [2,1,0,10,8,0,6,11,13,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429415 : Forces 13 101 15 [2,1,14,10,8,0,6,11,13,7,5,4] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step429416 : Forces 13 101 15 [2,1,0,10,8,14,6,11,13,7,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step396785 : Forces 13 101 14 [2,1,0,10,8,0,6,11,13,7,5,4] [] Required := by
  refine splitGap ?_ step429414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429415⟩, True.intro⟩, True.intro⟩, step429416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334982 : Forces 13 101 13 [2,1,0,10,8,0,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step396782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396783⟩, True.intro⟩, True.intro⟩, step396784⟩, True.intro⟩, True.intro⟩, step396785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239544 : Forces 13 101 12 [2,1,0,10,8,0,6,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334982
  decide +kernel

theorem step239545 : Forces 13 101 12 [2,1,0,10,8,0,6,0,11,7,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step157119 : Forces 13 101 11 [2,1,0,10,8,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step239541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239542⟩, True.intro⟩, True.intro⟩, step239543⟩, True.intro⟩, step239544⟩, step239545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157120 : Forces 13 101 11 [2,1,0,0,8,10,6,0,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step157121 : Forces 13 101 11 [2,1,0,0,8,0,6,10,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step157122 : Forces 13 101 11 [2,1,0,0,8,0,6,0,10,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93702 : Forces 13 101 10 [2,1,0,0,8,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step157117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157118⟩, step157119⟩, True.intro⟩, step157120⟩, True.intro⟩, step157121⟩, step157122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45518 : Forces 13 101 9 [2,1,0,0,8,0,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93702
  decide +kernel

theorem step157123 : Forces 13 101 11 [2,1,0,0,0,8,6,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step157124 : Forces 13 101 11 [2,1,10,0,0,8,6,0,0,7,5,4] [] Required := by
  refine priced 2 [(1,p 0x55121071a2108)] ?_
  decide +kernel

theorem step239546 : Forces 13 101 12 [2,1,0,10,0,8,6,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step239547 : Forces 13 101 12 [2,1,11,10,0,8,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step239548 : Forces 13 101 12 [2,1,0,10,11,8,6,0,0,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step396786 : Forces 13 101 14 [2,1,0,10,0,8,6,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396787 : Forces 13 101 14 [2,1,13,10,0,8,6,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443365 : Forces 13 101 16 [2,1,0,10,13,8,6,11,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443366 : Forces 13 101 16 [2,1,15,10,13,8,6,11,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443367 : Forces 13 101 16 [2,1,0,10,13,8,6,11,15,7,5,4] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step429417 : Forces 13 101 15 [2,1,0,10,13,8,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step443365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396788 : Forces 13 101 14 [2,1,0,10,13,8,6,11,0,7,5,4] [] Required := by
  refine advance 5 7 ?_ step429417
  decide +kernel

theorem step396789 : Forces 13 101 14 [2,1,0,10,0,8,6,11,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step334983 : Forces 13 101 13 [2,1,0,10,0,8,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step396786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396787⟩, True.intro⟩, step396788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239549 : Forces 13 101 12 [2,1,0,10,0,8,6,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334983
  decide +kernel

theorem step239550 : Forces 13 101 12 [2,1,0,10,0,8,6,0,11,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step157125 : Forces 13 101 11 [2,1,0,10,0,8,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step239546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239547⟩, True.intro⟩, step239548⟩, True.intro⟩, True.intro⟩, step239549⟩, step239550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157126 : Forces 13 101 11 [2,1,0,0,10,8,6,0,0,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step157127 : Forces 13 101 11 [2,1,0,0,0,8,6,10,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step157128 : Forces 13 101 11 [2,1,0,0,0,8,6,0,10,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step93703 : Forces 13 101 10 [2,1,0,0,0,8,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step157123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157124⟩, step157125⟩, step157126⟩, True.intro⟩, True.intro⟩, step157127⟩, step157128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45519 : Forces 13 101 9 [2,1,0,0,0,8,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93703
  decide +kernel

theorem step157129 : Forces 13 101 11 [2,1,0,0,0,0,6,8,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step157130 : Forces 13 101 11 [2,1,10,0,0,0,6,8,0,7,5,4] [] Required := by
  refine priced 2 [(1,p 0x99294063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step239551 : Forces 13 101 12 [2,1,0,10,0,0,6,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step239552 : Forces 13 101 12 [2,1,11,10,0,0,6,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396790 : Forces 13 101 14 [2,1,0,10,11,0,6,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396791 : Forces 13 101 14 [2,1,13,10,11,0,6,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443368 : Forces 13 101 16 [2,1,0,10,11,13,6,8,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443369 : Forces 13 101 16 [2,1,15,10,11,13,6,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443370 : Forces 13 101 16 [2,1,0,10,11,13,6,8,15,7,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step429418 : Forces 13 101 15 [2,1,0,10,11,13,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step443368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396792 : Forces 13 101 14 [2,1,0,10,11,13,6,8,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step429418
  decide +kernel

theorem step396793 : Forces 13 101 14 [2,1,0,10,11,0,6,8,13,7,5,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step334984 : Forces 13 101 13 [2,1,0,10,11,0,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396791⟩, True.intro⟩, True.intro⟩, step396792⟩, True.intro⟩, True.intro⟩, step396793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239553 : Forces 13 101 12 [2,1,0,10,11,0,6,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334984
  decide +kernel

theorem step396794 : Forces 13 101 14 [2,1,0,10,0,11,6,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396795 : Forces 13 101 14 [2,1,13,10,0,11,6,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443371 : Forces 13 101 16 [2,1,0,10,13,11,6,8,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443372 : Forces 13 101 16 [2,1,15,10,13,11,6,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443373 : Forces 13 101 16 [2,1,0,10,13,11,6,8,15,7,5,4] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step429419 : Forces 13 101 15 [2,1,0,10,13,11,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step443371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396796 : Forces 13 101 14 [2,1,0,10,13,11,6,8,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step429419
  decide +kernel

theorem step396797 : Forces 13 101 14 [2,1,0,10,0,11,6,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step334985 : Forces 13 101 13 [2,1,0,10,0,11,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396795⟩, True.intro⟩, step396796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239554 : Forces 13 101 12 [2,1,0,10,0,11,6,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334985
  decide +kernel

theorem step239555 : Forces 13 101 12 [2,1,0,10,0,0,6,8,11,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157131 : Forces 13 101 11 [2,1,0,10,0,0,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step239551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239552⟩, True.intro⟩, step239553⟩, step239554⟩, True.intro⟩, True.intro⟩, step239555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239556 : Forces 13 101 12 [2,1,0,0,10,0,6,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step239557 : Forces 13 101 12 [2,1,11,0,10,0,6,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396798 : Forces 13 101 14 [2,1,0,11,10,0,6,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396799 : Forces 13 101 14 [2,1,13,11,10,0,6,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443374 : Forces 13 101 16 [2,1,0,11,10,13,6,8,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443375 : Forces 13 101 16 [2,1,15,11,10,13,6,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443376 : Forces 13 101 16 [2,1,0,11,10,13,6,8,15,7,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step429420 : Forces 13 101 15 [2,1,0,11,10,13,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step443374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396800 : Forces 13 101 14 [2,1,0,11,10,13,6,8,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step429420
  decide +kernel

theorem step396801 : Forces 13 101 14 [2,1,0,11,10,0,6,8,13,7,5,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step334986 : Forces 13 101 13 [2,1,0,11,10,0,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396799⟩, True.intro⟩, True.intro⟩, step396800⟩, True.intro⟩, True.intro⟩, step396801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239558 : Forces 13 101 12 [2,1,0,11,10,0,6,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334986
  decide +kernel

theorem step396802 : Forces 13 101 14 [2,1,0,0,10,11,6,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step396803 : Forces 13 101 14 [2,1,13,0,10,11,6,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443377 : Forces 13 101 16 [2,1,0,13,10,11,6,8,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443378 : Forces 13 101 16 [2,1,15,13,10,11,6,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443379 : Forces 13 101 16 [2,1,0,13,10,11,6,8,15,7,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step429421 : Forces 13 101 15 [2,1,0,13,10,11,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step443377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396804 : Forces 13 101 14 [2,1,0,13,10,11,6,8,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step429421
  decide +kernel

theorem step396805 : Forces 13 101 14 [2,1,0,0,10,11,6,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step334987 : Forces 13 101 13 [2,1,0,0,10,11,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396803⟩, step396804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239559 : Forces 13 101 12 [2,1,0,0,10,11,6,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334987
  decide +kernel

theorem step239560 : Forces 13 101 12 [2,1,0,0,10,0,6,8,11,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157132 : Forces 13 101 11 [2,1,0,0,10,0,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step239556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239557⟩, step239558⟩, True.intro⟩, step239559⟩, True.intro⟩, True.intro⟩, step239560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157133 : Forces 13 101 11 [2,1,0,0,0,10,6,8,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step157134 : Forces 13 101 11 [2,1,0,0,0,0,6,8,10,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step93704 : Forces 13 101 10 [2,1,0,0,0,0,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step157129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157130⟩, step157131⟩, step157132⟩, step157133⟩, True.intro⟩, True.intro⟩, step157134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45520 : Forces 13 101 9 [2,1,0,0,0,0,6,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93704
  decide +kernel

theorem step45521 : Forces 13 101 9 [2,1,0,0,0,0,6,0,8,7,5,4] [] Required := by
  refine priced 9 [(1,p 0xa9283913cd24418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20063 : Forces 13 101 8 [2,1,0,0,0,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step45515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45516⟩, step45517⟩, step45518⟩, step45519⟩, True.intro⟩, step45520⟩, step45521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20064 : Forces 13 101 8 [2,1,0,0,0,0,0,6,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20065 : Forces 13 101 8 [2,1,7,0,0,0,0,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x1525291e6962108)] ?_
  decide +kernel

end Pure13L101
