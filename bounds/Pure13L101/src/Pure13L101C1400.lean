import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step143664 : Forces 13 101 11 [1,7,0,5,0,0,0,3,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step221544 : Forces 13 101 12 [1,7,10,5,0,0,0,3,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step221545 : Forces 13 101 12 [1,7,10,5,11,0,0,3,9,0,4,2] [] Required := by
  refine priced 10003 [(769,p 0x32629231482699062873103186),(257,p 0x19314918a4134473143188),(769,p 0x294a22318c)] ?_
  decide +kernel

theorem step385105 : Forces 13 101 14 [1,7,10,5,0,11,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385106 : Forces 13 101 14 [1,7,10,5,13,11,0,3,9,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step422646 : Forces 13 101 15 [1,7,10,5,0,11,13,3,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step422647 : Forces 13 101 15 [1,7,10,5,14,11,13,3,9,0,4,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step422648 : Forces 13 101 15 [1,7,10,5,0,11,13,3,9,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step385107 : Forces 13 101 14 [1,7,10,5,0,11,13,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step422646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385108 : Forces 13 101 14 [1,7,10,5,0,11,0,3,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step314709 : Forces 13 101 13 [1,7,10,5,0,11,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385106⟩, True.intro⟩, step385107⟩, True.intro⟩, True.intro⟩, step385108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221546 : Forces 13 101 12 [1,7,10,5,0,11,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314709
  decide +kernel

theorem step221547 : Forces 13 101 12 [1,7,10,5,0,0,11,3,9,0,4,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step221548 : Forces 13 101 12 [1,7,10,5,0,0,0,3,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143665 : Forces 13 101 11 [1,7,10,5,0,0,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step221544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221545⟩, step221546⟩, step221547⟩, True.intro⟩, True.intro⟩, step221548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221549 : Forces 13 101 12 [1,7,0,5,10,0,0,3,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step221550 : Forces 13 101 12 [1,7,11,5,10,0,0,3,9,0,4,2] [] Required := by
  refine priced 10003 [(769,p 0x32629231482699062873103186),(257,p 0x19314918a4134473143188),(769,p 0x294a22318c)] ?_
  decide +kernel

theorem step385109 : Forces 13 101 14 [1,7,0,5,10,11,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385110 : Forces 13 101 14 [1,7,13,5,10,11,0,3,9,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step385111 : Forces 13 101 14 [1,7,0,5,10,11,13,3,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step385112 : Forces 13 101 14 [1,7,0,5,10,11,0,3,9,13,4,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step314710 : Forces 13 101 13 [1,7,0,5,10,11,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385111⟩, True.intro⟩, True.intro⟩, step385112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221551 : Forces 13 101 12 [1,7,0,5,10,11,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314710
  decide +kernel

theorem step385113 : Forces 13 101 14 [1,7,0,5,10,0,11,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step447804 : Forces 13 101 17 [1,7,13,5,10,0,11,3,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step447805 : Forces 13 101 17 [1,7,13,5,10,16,11,3,9,0,4,2] [] Required := by
  refine collision 0 4 4 6 26 ?_
  decide +kernel

theorem step447806 : Forces 13 101 17 [1,7,13,5,10,0,11,3,9,16,4,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step440451 : Forces 13 101 16 [1,7,13,5,10,0,11,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step447804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422649 : Forces 13 101 15 [1,7,13,5,10,0,11,3,9,0,4,2] [] Required := by
  refine advance 3 5 ?_ step440451
  decide +kernel

theorem step385114 : Forces 13 101 14 [1,7,13,5,10,0,11,3,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step422649
  decide +kernel

theorem step385115 : Forces 13 101 14 [1,7,0,5,10,13,11,3,9,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step385116 : Forces 13 101 14 [1,7,0,5,10,0,11,3,9,13,4,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step314711 : Forces 13 101 13 [1,7,0,5,10,0,11,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385114⟩, True.intro⟩, True.intro⟩, step385115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221552 : Forces 13 101 12 [1,7,0,5,10,0,11,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314711
  decide +kernel

theorem step221553 : Forces 13 101 12 [1,7,0,5,10,0,0,3,9,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step143666 : Forces 13 101 11 [1,7,0,5,10,0,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step221549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221550⟩, True.intro⟩, True.intro⟩, step221551⟩, step221552⟩, True.intro⟩, True.intro⟩, step221553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221554 : Forces 13 101 12 [1,7,0,5,0,10,0,3,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385117 : Forces 13 101 14 [1,7,11,5,0,10,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385118 : Forces 13 101 14 [1,7,11,5,13,10,0,3,9,0,4,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step385119 : Forces 13 101 14 [1,7,11,5,0,10,13,3,9,0,4,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step385120 : Forces 13 101 14 [1,7,11,5,0,10,0,3,9,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step314712 : Forces 13 101 13 [1,7,11,5,0,10,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385118⟩, True.intro⟩, step385119⟩, True.intro⟩, True.intro⟩, step385120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221555 : Forces 13 101 12 [1,7,11,5,0,10,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314712
  decide +kernel

theorem step385121 : Forces 13 101 14 [1,7,0,5,11,10,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385122 : Forces 13 101 14 [1,7,13,5,11,10,0,3,9,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step385123 : Forces 13 101 14 [1,7,0,5,11,10,13,3,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step385124 : Forces 13 101 14 [1,7,0,5,11,10,0,3,9,13,4,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step314713 : Forces 13 101 13 [1,7,0,5,11,10,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385123⟩, True.intro⟩, True.intro⟩, step385124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221556 : Forces 13 101 12 [1,7,0,5,11,10,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314713
  decide +kernel

theorem step385125 : Forces 13 101 14 [1,7,0,5,0,10,11,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385126 : Forces 13 101 14 [1,7,13,5,0,10,11,3,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step385127 : Forces 13 101 14 [1,7,0,5,13,10,11,3,9,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step385128 : Forces 13 101 14 [1,7,0,5,0,10,11,3,9,13,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step314714 : Forces 13 101 13 [1,7,0,5,0,10,11,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385126⟩, True.intro⟩, step385127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221557 : Forces 13 101 12 [1,7,0,5,0,10,11,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314714
  decide +kernel

theorem step221558 : Forces 13 101 12 [1,7,0,5,0,10,0,3,9,11,4,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step143667 : Forces 13 101 11 [1,7,0,5,0,10,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step221554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221555⟩, True.intro⟩, step221556⟩, True.intro⟩, step221557⟩, True.intro⟩, True.intro⟩, step221558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221559 : Forces 13 101 12 [1,7,0,5,0,0,10,3,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step422650 : Forces 13 101 15 [1,7,11,5,0,0,10,3,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step422651 : Forces 13 101 15 [1,7,11,5,14,0,10,3,9,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step422652 : Forces 13 101 15 [1,7,11,5,0,14,10,3,9,0,4,2] [] Required := by
  refine collision 0 4 5 7 24 ?_
  decide +kernel

theorem step422653 : Forces 13 101 15 [1,7,11,5,0,0,10,3,9,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step385129 : Forces 13 101 14 [1,7,11,5,0,0,10,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step422650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422651⟩, step422652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314715 : Forces 13 101 13 [1,7,11,5,0,0,10,3,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step385129
  decide +kernel

theorem step221560 : Forces 13 101 12 [1,7,11,5,0,0,10,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314715
  decide +kernel

theorem step221561 : Forces 13 101 12 [1,7,0,5,11,0,10,3,9,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c9314418834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step422654 : Forces 13 101 15 [1,7,0,5,0,11,10,3,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step422655 : Forces 13 101 15 [1,7,14,5,0,11,10,3,9,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step440452 : Forces 13 101 16 [1,7,0,5,14,11,10,3,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440453 : Forces 13 101 16 [1,7,15,5,14,11,10,3,9,0,4,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step440454 : Forces 13 101 16 [1,7,0,5,14,11,10,3,9,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step422656 : Forces 13 101 15 [1,7,0,5,14,11,10,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step440452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422657 : Forces 13 101 15 [1,7,0,5,0,11,10,3,9,14,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step385130 : Forces 13 101 14 [1,7,0,5,0,11,10,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step422654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422655⟩, True.intro⟩, step422656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314716 : Forces 13 101 13 [1,7,0,5,0,11,10,3,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step385130
  decide +kernel

theorem step221562 : Forces 13 101 12 [1,7,0,5,0,11,10,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314716
  decide +kernel

theorem step221563 : Forces 13 101 12 [1,7,0,5,0,0,10,3,9,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step143668 : Forces 13 101 11 [1,7,0,5,0,0,10,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step221559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221560⟩, True.intro⟩, step221561⟩, step221562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143669 : Forces 13 101 11 [1,7,0,5,0,0,0,3,9,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step82889 : Forces 13 101 10 [1,7,0,5,0,0,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step143664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143665⟩, True.intro⟩, step143666⟩, step143667⟩, step143668⟩, True.intro⟩, True.intro⟩, step143669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143670 : Forces 13 101 11 [1,7,0,5,0,0,0,3,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step143671 : Forces 13 101 11 [1,7,10,5,0,0,0,3,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step143672 : Forces 13 101 11 [1,7,0,5,10,0,0,3,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step221564 : Forces 13 101 12 [1,7,0,5,0,10,0,3,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314717 : Forces 13 101 13 [1,7,11,5,0,10,0,3,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step314718 : Forces 13 101 13 [1,7,11,5,12,10,0,3,0,9,4,2] [] Required := by
  refine priced 8 [(1,p 0x1925282241cc),(1,p 0x1525282241cc)] ?_
  decide +kernel

theorem step314719 : Forces 13 101 13 [1,7,11,5,0,10,12,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step314720 : Forces 13 101 13 [1,7,11,5,0,10,0,3,12,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221565 : Forces 13 101 12 [1,7,11,5,0,10,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step314717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314718⟩, True.intro⟩, step314719⟩, True.intro⟩, step314720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314721 : Forces 13 101 13 [1,7,0,5,11,10,0,3,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422658 : Forces 13 101 15 [1,7,12,5,11,10,0,3,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step422659 : Forces 13 101 15 [1,7,12,5,11,10,14,3,0,9,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step422660 : Forces 13 101 15 [1,7,12,5,11,10,0,3,14,9,4,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step385131 : Forces 13 101 14 [1,7,12,5,11,10,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step422658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422659⟩, True.intro⟩, step422660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314722 : Forces 13 101 13 [1,7,12,5,11,10,0,3,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step385131
  decide +kernel

theorem step314723 : Forces 13 101 13 [1,7,0,5,11,10,12,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step314724 : Forces 13 101 13 [1,7,0,5,11,10,0,3,12,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221566 : Forces 13 101 12 [1,7,0,5,11,10,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step314721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314723⟩, True.intro⟩, step314724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314725 : Forces 13 101 13 [1,7,0,5,0,10,11,3,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314726 : Forces 13 101 13 [1,7,12,5,0,10,11,3,0,9,4,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step447807 : Forces 13 101 17 [1,7,0,5,12,10,11,3,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447808 : Forces 13 101 17 [1,7,16,5,12,10,11,3,0,9,4,2] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step450744 : Forces 13 101 19 [1,7,0,5,12,10,11,3,16,9,4,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450745 : Forces 13 101 19 [1,7,18,5,12,10,11,3,16,9,4,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step450120 : Forces 13 101 18 [1,7,0,5,12,10,11,3,16,9,4,2] [] Required := by
  refine splitGap ?_ step450744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447809 : Forces 13 101 17 [1,7,0,5,12,10,11,3,16,9,4,2] [] Required := by
  refine advance 3 5 ?_ step450120
  decide +kernel

theorem step440455 : Forces 13 101 16 [1,7,0,5,12,10,11,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step447807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422661 : Forces 13 101 15 [1,7,0,5,12,10,11,3,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step440455
  decide +kernel

theorem step385132 : Forces 13 101 14 [1,7,0,5,12,10,11,3,0,9,4,2] [] Required := by
  refine advance 6 8 ?_ step422661
  decide +kernel

theorem step314727 : Forces 13 101 13 [1,7,0,5,12,10,11,3,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step385132
  decide +kernel

theorem step314728 : Forces 13 101 13 [1,7,0,5,0,10,11,3,12,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221567 : Forces 13 101 12 [1,7,0,5,0,10,11,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step314725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314726⟩, True.intro⟩, step314727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221568 : Forces 13 101 12 [1,7,0,5,0,10,0,3,11,9,4,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step143673 : Forces 13 101 11 [1,7,0,5,0,10,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step221564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221565⟩, True.intro⟩, step221566⟩, True.intro⟩, step221567⟩, True.intro⟩, step221568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143674 : Forces 13 101 11 [1,7,0,5,0,0,10,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143675 : Forces 13 101 11 [1,7,0,5,0,0,0,3,10,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82890 : Forces 13 101 10 [1,7,0,5,0,0,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step143670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143671⟩, True.intro⟩, step143672⟩, step143673⟩, step143674⟩, True.intro⟩, step143675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39777 : Forces 13 101 9 [1,0,7,5,0,0,0,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step39778 : Forces 13 101 9 [1,8,7,5,0,0,0,3,0,0,4,2] [] Required := by
  refine priced 8 [(2,p 0x65325282279a2948),(1,p 0x5d32528226962948),(1,p 0x4c94a0318c)] ?_
  decide +kernel

theorem step39779 : Forces 13 101 9 [1,0,7,5,8,0,0,3,0,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x32c9894194c9314418820c31a3082),(371,p 0x32c989413448314318818c3162882),(185,p 0x194c94a089a318a18c4122082),(555,p 0x32992941118c60e1882)] ?_
  decide +kernel

theorem step82891 : Forces 13 101 10 [1,0,7,5,0,8,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step82892 : Forces 13 101 10 [1,9,7,5,0,8,0,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x65729282641cc3462902946),(1,p 0x65525282641cc3462902946)] ?_
  decide +kernel

theorem step82893 : Forces 13 101 10 [1,0,7,5,9,8,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82894 : Forces 13 101 10 [1,0,7,5,0,8,9,3,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step82895 : Forces 13 101 10 [1,0,7,5,0,8,0,3,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step143676 : Forces 13 101 11 [1,0,7,5,0,8,0,3,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143677 : Forces 13 101 11 [1,10,7,5,0,8,0,3,0,9,4,2] [] Required := by
  refine priced 9999 [(294,p 0x64c4a0a90730d18a40a51852882942),(294,p 0xc98941120e61a2948),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step143678 : Forces 13 101 11 [1,0,7,5,10,8,0,3,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step143679 : Forces 13 101 11 [1,0,7,5,0,8,10,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143680 : Forces 13 101 11 [1,0,7,5,0,8,0,3,10,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82896 : Forces 13 101 10 [1,0,7,5,0,8,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step143676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143677⟩, True.intro⟩, True.intro⟩, step143678⟩, True.intro⟩, step143679⟩, True.intro⟩, step143680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39780 : Forces 13 101 9 [1,0,7,5,0,8,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82892⟩, True.intro⟩, True.intro⟩, step82893⟩, True.intro⟩, step82894⟩, True.intro⟩, step82895⟩, step82896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82897 : Forces 13 101 10 [1,0,7,5,0,0,8,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step82898 : Forces 13 101 10 [1,9,7,5,0,0,8,3,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x32992940949c8962948),(3334,p 0x294a)] ?_
  decide +kernel

theorem step82899 : Forces 13 101 10 [1,0,7,5,9,0,8,3,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x1964c4a0524e4c8314418818c3162882),(238,p 0x653252812939118c5122082),(238,p 0x32992940f18c50e1882),(477,p 0xca64a5018c60e1882)] ?_
  decide +kernel

theorem step143681 : Forces 13 101 11 [1,0,7,5,0,9,8,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step143682 : Forces 13 101 11 [1,10,7,5,0,9,8,3,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step143683 : Forces 13 101 11 [1,0,7,5,10,9,8,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step143684 : Forces 13 101 11 [1,0,7,5,0,9,8,3,10,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0xc98a48c520628e314626414820a3162882),(2333,p 0xa1082)] ?_
  decide +kernel

theorem step143685 : Forces 13 101 11 [1,0,7,5,0,9,8,3,0,10,4,2] [] Required := by
  refine priced 2501 [(139,p 0x64c4a0624e25262241481ca3162882),(347,p 0x992940b14a40e1882)] ?_
  decide +kernel

theorem step82900 : Forces 13 101 10 [1,0,7,5,0,9,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143682⟩, True.intro⟩, True.intro⟩, step143683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143684⟩, step143685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82901 : Forces 13 101 10 [1,0,7,5,0,0,8,3,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step82902 : Forces 13 101 10 [1,0,7,5,0,0,8,3,0,9,4,2] [] Required := by
  refine priced 10000 [(625,p 0xc98940c49c9a2414818a3162882),(625,p 0x264a5044b14a40e1882),(312,p 0x264a503cb14a40e1882),(626,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step39781 : Forces 13 101 9 [1,0,7,5,0,0,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82898⟩, True.intro⟩, True.intro⟩, step82899⟩, step82900⟩, True.intro⟩, True.intro⟩, step82901⟩, step82902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39782 : Forces 13 101 9 [1,0,7,5,0,0,0,3,8,0,4,2] [] Required := by
  refine priced 10003 [(625,p 0x32629231482a9a2394818a3162882),(347,p 0x32629231482699a314818a3162882),(70,p 0x32629231482699a314814a3122082),(625,p 0x1118c60a1082),(277,p 0x18c60a1082)] ?_
  decide +kernel

theorem step39783 : Forces 13 101 9 [1,0,7,5,0,0,0,3,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step17958 : Forces 13 101 8 [1,0,7,5,0,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39778⟩, True.intro⟩, True.intro⟩, step39779⟩, step39780⟩, step39781⟩, True.intro⟩, step39782⟩, step39783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17959 : Forces 13 101 8 [1,0,0,5,7,0,0,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

end Pure13L101
