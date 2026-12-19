import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72656 : Forces 13 101 10 [1,3,0,0,0,0,0,6,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step72657 : Forces 13 101 10 [1,3,9,0,0,0,0,6,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1e6962108)] ?_
  decide +kernel

theorem step132136 : Forces 13 101 11 [1,3,0,9,0,0,0,6,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step132137 : Forces 13 101 11 [1,3,10,9,0,0,0,6,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step208298 : Forces 13 101 12 [1,3,0,9,10,0,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step208299 : Forces 13 101 12 [1,3,11,9,10,0,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300534 : Forces 13 101 13 [1,3,0,9,10,11,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300535 : Forces 13 101 13 [1,3,12,9,10,11,0,6,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step375633 : Forces 13 101 14 [1,3,0,9,10,11,12,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375634 : Forces 13 101 14 [1,3,13,9,10,11,12,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step375635 : Forces 13 101 14 [1,3,0,9,10,11,12,6,8,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step300536 : Forces 13 101 13 [1,3,0,9,10,11,12,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300537 : Forces 13 101 13 [1,3,0,9,10,11,0,6,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208300 : Forces 13 101 12 [1,3,0,9,10,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300536⟩, True.intro⟩, True.intro⟩, step300537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300538 : Forces 13 101 13 [1,3,0,9,10,0,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300539 : Forces 13 101 13 [1,3,12,9,10,0,11,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375636 : Forces 13 101 14 [1,3,0,9,10,12,11,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375637 : Forces 13 101 14 [1,3,13,9,10,12,11,6,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step437822 : Forces 13 101 16 [1,3,0,9,10,12,11,6,8,13,5,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step437823 : Forces 13 101 16 [1,3,15,9,10,12,11,6,8,13,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step417158 : Forces 13 101 15 [1,3,0,9,10,12,11,6,8,13,5,2] [] Required := by
  refine splitGap ?_ step437822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375638 : Forces 13 101 14 [1,3,0,9,10,12,11,6,8,13,5,2] [] Required := by
  refine advance 7 9 ?_ step417158
  decide +kernel

theorem step300540 : Forces 13 101 13 [1,3,0,9,10,12,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300541 : Forces 13 101 13 [1,3,0,9,10,0,11,6,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208301 : Forces 13 101 12 [1,3,0,9,10,0,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300539⟩, True.intro⟩, True.intro⟩, step300540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208302 : Forces 13 101 12 [1,3,0,9,10,0,0,6,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step132138 : Forces 13 101 11 [1,3,0,9,10,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208299⟩, True.intro⟩, True.intro⟩, step208300⟩, step208301⟩, True.intro⟩, True.intro⟩, step208302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208303 : Forces 13 101 12 [1,3,0,9,0,10,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208304 : Forces 13 101 12 [1,3,11,9,0,10,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300542 : Forces 13 101 13 [1,3,0,9,11,10,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300543 : Forces 13 101 13 [1,3,12,9,11,10,0,6,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step375639 : Forces 13 101 14 [1,3,0,9,11,10,12,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375640 : Forces 13 101 14 [1,3,13,9,11,10,12,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step375641 : Forces 13 101 14 [1,3,0,9,11,10,12,6,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300544 : Forces 13 101 13 [1,3,0,9,11,10,12,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300545 : Forces 13 101 13 [1,3,0,9,11,10,0,6,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step208305 : Forces 13 101 12 [1,3,0,9,11,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300544⟩, True.intro⟩, True.intro⟩, step300545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300546 : Forces 13 101 13 [1,3,0,9,0,10,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300547 : Forces 13 101 13 [1,3,12,9,0,10,11,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step300548 : Forces 13 101 13 [1,3,0,9,12,10,11,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300549 : Forces 13 101 13 [1,3,0,9,0,10,11,6,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208306 : Forces 13 101 12 [1,3,0,9,0,10,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300547⟩, True.intro⟩, step300548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208307 : Forces 13 101 12 [1,3,0,9,0,10,0,6,8,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step132139 : Forces 13 101 11 [1,3,0,9,0,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208304⟩, True.intro⟩, step208305⟩, True.intro⟩, step208306⟩, True.intro⟩, True.intro⟩, step208307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208308 : Forces 13 101 12 [1,3,0,9,0,0,10,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208309 : Forces 13 101 12 [1,3,11,9,0,0,10,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300550 : Forces 13 101 13 [1,3,0,9,11,0,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300551 : Forces 13 101 13 [1,3,12,9,11,0,10,6,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step375642 : Forces 13 101 14 [1,3,0,9,11,12,10,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375643 : Forces 13 101 14 [1,3,13,9,11,12,10,6,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step375644 : Forces 13 101 14 [1,3,0,9,11,12,10,6,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300552 : Forces 13 101 13 [1,3,0,9,11,12,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300553 : Forces 13 101 13 [1,3,0,9,11,0,10,6,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step208310 : Forces 13 101 12 [1,3,0,9,11,0,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300551⟩, True.intro⟩, True.intro⟩, step300552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300554 : Forces 13 101 13 [1,3,0,9,0,11,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300555 : Forces 13 101 13 [1,3,12,9,0,11,10,6,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step300556 : Forces 13 101 13 [1,3,0,9,12,11,10,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300557 : Forces 13 101 13 [1,3,0,9,0,11,10,6,8,12,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step208311 : Forces 13 101 12 [1,3,0,9,0,11,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300555⟩, True.intro⟩, step300556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208312 : Forces 13 101 12 [1,3,0,9,0,0,10,6,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step132140 : Forces 13 101 11 [1,3,0,9,0,0,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208309⟩, True.intro⟩, step208310⟩, step208311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132141 : Forces 13 101 11 [1,3,0,9,0,0,0,6,8,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step72658 : Forces 13 101 10 [1,3,0,9,0,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step132136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132137⟩, True.intro⟩, step132138⟩, step132139⟩, step132140⟩, True.intro⟩, True.intro⟩, step132141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132142 : Forces 13 101 11 [1,3,0,0,9,0,0,6,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step132143 : Forces 13 101 11 [1,3,10,0,9,0,0,6,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step208313 : Forces 13 101 12 [1,3,0,10,9,0,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step208314 : Forces 13 101 12 [1,3,11,10,9,0,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300558 : Forces 13 101 13 [1,3,0,10,9,11,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375645 : Forces 13 101 14 [1,3,12,10,9,11,0,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375646 : Forces 13 101 14 [1,3,12,10,9,11,13,6,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step375647 : Forces 13 101 14 [1,3,12,10,9,11,0,6,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300559 : Forces 13 101 13 [1,3,12,10,9,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375646⟩, True.intro⟩, True.intro⟩, step375647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375648 : Forces 13 101 14 [1,3,0,10,9,11,12,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375649 : Forces 13 101 14 [1,3,13,10,9,11,12,6,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step375650 : Forces 13 101 14 [1,3,0,10,9,11,12,6,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300560 : Forces 13 101 13 [1,3,0,10,9,11,12,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300561 : Forces 13 101 13 [1,3,0,10,9,11,0,6,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208315 : Forces 13 101 12 [1,3,0,10,9,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300560⟩, True.intro⟩, True.intro⟩, step300561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300562 : Forces 13 101 13 [1,3,0,10,9,0,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300563 : Forces 13 101 13 [1,3,12,10,9,0,11,6,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step375651 : Forces 13 101 14 [1,3,0,10,9,12,11,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375652 : Forces 13 101 14 [1,3,13,10,9,12,11,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375653 : Forces 13 101 14 [1,3,0,10,9,12,11,6,8,13,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step300564 : Forces 13 101 13 [1,3,0,10,9,12,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300565 : Forces 13 101 13 [1,3,0,10,9,0,11,6,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208316 : Forces 13 101 12 [1,3,0,10,9,0,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300563⟩, True.intro⟩, True.intro⟩, step300564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208317 : Forces 13 101 12 [1,3,0,10,9,0,0,6,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step132144 : Forces 13 101 11 [1,3,0,10,9,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208314⟩, True.intro⟩, True.intro⟩, step208315⟩, step208316⟩, True.intro⟩, True.intro⟩, step208317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208318 : Forces 13 101 12 [1,3,0,0,9,10,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step208319 : Forces 13 101 12 [1,3,11,0,9,10,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300566 : Forces 13 101 13 [1,3,0,11,9,10,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375654 : Forces 13 101 14 [1,3,12,11,9,10,0,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375655 : Forces 13 101 14 [1,3,12,11,9,10,13,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step375656 : Forces 13 101 14 [1,3,12,11,9,10,0,6,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300567 : Forces 13 101 13 [1,3,12,11,9,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375655⟩, True.intro⟩, True.intro⟩, step375656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375657 : Forces 13 101 14 [1,3,0,11,9,10,12,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375658 : Forces 13 101 14 [1,3,13,11,9,10,12,6,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step375659 : Forces 13 101 14 [1,3,0,11,9,10,12,6,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300568 : Forces 13 101 13 [1,3,0,11,9,10,12,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300569 : Forces 13 101 13 [1,3,0,11,9,10,0,6,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208320 : Forces 13 101 12 [1,3,0,11,9,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300568⟩, True.intro⟩, True.intro⟩, step300569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300570 : Forces 13 101 13 [1,3,0,0,9,10,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step375660 : Forces 13 101 14 [1,3,12,0,9,10,11,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375661 : Forces 13 101 14 [1,3,12,13,9,10,11,6,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step375662 : Forces 13 101 14 [1,3,12,0,9,10,11,6,8,13,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step300571 : Forces 13 101 13 [1,3,12,0,9,10,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300572 : Forces 13 101 13 [1,3,0,12,9,10,11,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300573 : Forces 13 101 13 [1,3,0,0,9,10,11,6,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208321 : Forces 13 101 12 [1,3,0,0,9,10,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300571⟩, step300572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208322 : Forces 13 101 12 [1,3,0,0,9,10,0,6,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step132145 : Forces 13 101 11 [1,3,0,0,9,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208319⟩, step208320⟩, True.intro⟩, True.intro⟩, step208321⟩, True.intro⟩, True.intro⟩, step208322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208323 : Forces 13 101 12 [1,3,0,0,9,0,10,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step208324 : Forces 13 101 12 [1,3,11,0,9,0,10,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300574 : Forces 13 101 13 [1,3,0,11,9,0,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300575 : Forces 13 101 13 [1,3,12,11,9,0,10,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375663 : Forces 13 101 14 [1,3,0,11,9,12,10,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375664 : Forces 13 101 14 [1,3,13,11,9,12,10,6,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step375665 : Forces 13 101 14 [1,3,0,11,9,12,10,6,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300576 : Forces 13 101 13 [1,3,0,11,9,12,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300577 : Forces 13 101 13 [1,3,0,11,9,0,10,6,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step208325 : Forces 13 101 12 [1,3,0,11,9,0,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300575⟩, True.intro⟩, True.intro⟩, step300576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300578 : Forces 13 101 13 [1,3,0,0,9,11,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300579 : Forces 13 101 13 [1,3,12,0,9,11,10,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step300580 : Forces 13 101 13 [1,3,0,12,9,11,10,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300581 : Forces 13 101 13 [1,3,0,0,9,11,10,6,8,12,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step208326 : Forces 13 101 12 [1,3,0,0,9,11,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300579⟩, step300580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208327 : Forces 13 101 12 [1,3,0,0,9,0,10,6,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step132146 : Forces 13 101 11 [1,3,0,0,9,0,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208324⟩, step208325⟩, True.intro⟩, step208326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132147 : Forces 13 101 11 [1,3,0,0,9,0,0,6,8,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step72659 : Forces 13 101 10 [1,3,0,0,9,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step132142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132143⟩, step132144⟩, True.intro⟩, step132145⟩, step132146⟩, True.intro⟩, True.intro⟩, step132147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132148 : Forces 13 101 11 [1,3,0,0,0,9,0,6,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step132149 : Forces 13 101 11 [1,3,10,0,0,9,0,6,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step208328 : Forces 13 101 12 [1,3,0,10,0,9,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208329 : Forces 13 101 12 [1,3,11,10,0,9,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300582 : Forces 13 101 13 [1,3,0,10,11,9,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375666 : Forces 13 101 14 [1,3,12,10,11,9,0,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375667 : Forces 13 101 14 [1,3,12,10,11,9,13,6,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step375668 : Forces 13 101 14 [1,3,12,10,11,9,0,6,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300583 : Forces 13 101 13 [1,3,12,10,11,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375667⟩, True.intro⟩, True.intro⟩, step375668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300584 : Forces 13 101 13 [1,3,0,10,11,9,12,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300585 : Forces 13 101 13 [1,3,0,10,11,9,0,6,8,12,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step208330 : Forces 13 101 12 [1,3,0,10,11,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300584⟩, True.intro⟩, True.intro⟩, step300585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300586 : Forces 13 101 13 [1,3,0,10,0,9,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300587 : Forces 13 101 13 [1,3,12,10,0,9,11,6,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step375669 : Forces 13 101 14 [1,3,0,10,12,9,11,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375670 : Forces 13 101 14 [1,3,13,10,12,9,11,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375671 : Forces 13 101 14 [1,3,0,10,12,9,11,6,8,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300588 : Forces 13 101 13 [1,3,0,10,12,9,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300589 : Forces 13 101 13 [1,3,0,10,0,9,11,6,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208331 : Forces 13 101 12 [1,3,0,10,0,9,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300587⟩, True.intro⟩, step300588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208332 : Forces 13 101 12 [1,3,0,10,0,9,0,6,8,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step132150 : Forces 13 101 11 [1,3,0,10,0,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208329⟩, True.intro⟩, step208330⟩, True.intro⟩, step208331⟩, True.intro⟩, True.intro⟩, step208332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208333 : Forces 13 101 12 [1,3,0,0,10,9,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step208334 : Forces 13 101 12 [1,3,11,0,10,9,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300590 : Forces 13 101 13 [1,3,0,11,10,9,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375672 : Forces 13 101 14 [1,3,12,11,10,9,0,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375673 : Forces 13 101 14 [1,3,12,11,10,9,13,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step375674 : Forces 13 101 14 [1,3,12,11,10,9,0,6,8,13,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step300591 : Forces 13 101 13 [1,3,12,11,10,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375673⟩, True.intro⟩, True.intro⟩, step375674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300592 : Forces 13 101 13 [1,3,0,11,10,9,12,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300593 : Forces 13 101 13 [1,3,0,11,10,9,0,6,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208335 : Forces 13 101 12 [1,3,0,11,10,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300592⟩, True.intro⟩, True.intro⟩, step300593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300594 : Forces 13 101 13 [1,3,0,0,10,9,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step375675 : Forces 13 101 14 [1,3,12,0,10,9,11,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375676 : Forces 13 101 14 [1,3,12,13,10,9,11,6,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step375677 : Forces 13 101 14 [1,3,12,0,10,9,11,6,8,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300595 : Forces 13 101 13 [1,3,12,0,10,9,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375678 : Forces 13 101 14 [1,3,0,12,10,9,11,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375679 : Forces 13 101 14 [1,3,13,12,10,9,11,6,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step375680 : Forces 13 101 14 [1,3,0,12,10,9,11,6,8,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300596 : Forces 13 101 13 [1,3,0,12,10,9,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300597 : Forces 13 101 13 [1,3,0,0,10,9,11,6,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208336 : Forces 13 101 12 [1,3,0,0,10,9,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300595⟩, step300596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208337 : Forces 13 101 12 [1,3,0,0,10,9,0,6,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step132151 : Forces 13 101 11 [1,3,0,0,10,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208334⟩, step208335⟩, True.intro⟩, True.intro⟩, step208336⟩, True.intro⟩, True.intro⟩, step208337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208338 : Forces 13 101 12 [1,3,0,0,0,9,10,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step208339 : Forces 13 101 12 [1,3,11,0,0,9,10,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300598 : Forces 13 101 13 [1,3,0,11,0,9,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300599 : Forces 13 101 13 [1,3,12,11,0,9,10,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375681 : Forces 13 101 14 [1,3,0,11,12,9,10,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375682 : Forces 13 101 14 [1,3,13,11,12,9,10,6,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step375683 : Forces 13 101 14 [1,3,0,11,12,9,10,6,8,13,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step300600 : Forces 13 101 13 [1,3,0,11,12,9,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300601 : Forces 13 101 13 [1,3,0,11,0,9,10,6,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208340 : Forces 13 101 12 [1,3,0,11,0,9,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300599⟩, True.intro⟩, step300600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300602 : Forces 13 101 13 [1,3,0,0,11,9,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300603 : Forces 13 101 13 [1,3,12,0,11,9,10,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375684 : Forces 13 101 14 [1,3,0,12,11,9,10,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375685 : Forces 13 101 14 [1,3,13,12,11,9,10,6,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step375686 : Forces 13 101 14 [1,3,0,12,11,9,10,6,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300604 : Forces 13 101 13 [1,3,0,12,11,9,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300605 : Forces 13 101 13 [1,3,0,0,11,9,10,6,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208341 : Forces 13 101 12 [1,3,0,0,11,9,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300603⟩, step300604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208342 : Forces 13 101 12 [1,3,0,0,0,9,10,6,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step132152 : Forces 13 101 11 [1,3,0,0,0,9,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208339⟩, step208340⟩, step208341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132153 : Forces 13 101 11 [1,3,0,0,0,9,0,6,8,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step72660 : Forces 13 101 10 [1,3,0,0,0,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step132148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132149⟩, step132150⟩, step132151⟩, True.intro⟩, step132152⟩, True.intro⟩, True.intro⟩, step132153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132154 : Forces 13 101 11 [1,3,0,0,0,0,9,6,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step132155 : Forces 13 101 11 [1,3,10,0,0,0,9,6,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step208343 : Forces 13 101 12 [1,3,0,10,0,0,9,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208344 : Forces 13 101 12 [1,3,11,10,0,0,9,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300606 : Forces 13 101 13 [1,3,0,10,11,0,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300607 : Forces 13 101 13 [1,3,12,10,11,0,9,6,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step300608 : Forces 13 101 13 [1,3,0,10,11,12,9,6,8,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step300609 : Forces 13 101 13 [1,3,0,10,11,0,9,6,8,12,5,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step208345 : Forces 13 101 12 [1,3,0,10,11,0,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300607⟩, True.intro⟩, True.intro⟩, step300608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300610 : Forces 13 101 13 [1,3,0,10,0,11,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300611 : Forces 13 101 13 [1,3,12,10,0,11,9,6,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step300612 : Forces 13 101 13 [1,3,0,10,12,11,9,6,8,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step300613 : Forces 13 101 13 [1,3,0,10,0,11,9,6,8,12,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step208346 : Forces 13 101 12 [1,3,0,10,0,11,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300611⟩, True.intro⟩, step300612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208347 : Forces 13 101 12 [1,3,0,10,0,0,9,6,8,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step132156 : Forces 13 101 11 [1,3,0,10,0,0,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208344⟩, True.intro⟩, step208345⟩, step208346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208348 : Forces 13 101 12 [1,3,0,0,10,0,9,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step208349 : Forces 13 101 12 [1,3,11,0,10,0,9,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300614 : Forces 13 101 13 [1,3,0,11,10,0,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300615 : Forces 13 101 13 [1,3,12,11,10,0,9,6,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step300616 : Forces 13 101 13 [1,3,0,11,10,12,9,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300617 : Forces 13 101 13 [1,3,0,11,10,0,9,6,8,12,5,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step208350 : Forces 13 101 12 [1,3,0,11,10,0,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300615⟩, True.intro⟩, True.intro⟩, step300616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300618 : Forces 13 101 13 [1,3,0,0,10,11,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300619 : Forces 13 101 13 [1,3,12,0,10,11,9,6,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step375687 : Forces 13 101 14 [1,3,0,12,10,11,9,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step450635 : Forces 13 101 19 [1,3,13,12,10,11,9,6,8,0,5,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450636 : Forces 13 101 19 [1,3,13,12,10,11,9,6,8,18,5,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step449762 : Forces 13 101 18 [1,3,13,12,10,11,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step450635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446299 : Forces 13 101 17 [1,3,13,12,10,11,9,6,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step449762
  decide +kernel

theorem step437824 : Forces 13 101 16 [1,3,13,12,10,11,9,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step446299
  decide +kernel

theorem step417159 : Forces 13 101 15 [1,3,13,12,10,11,9,6,8,0,5,2] [] Required := by
  refine advance 6 8 ?_ step437824
  decide +kernel

theorem step375688 : Forces 13 101 14 [1,3,13,12,10,11,9,6,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step417159
  decide +kernel

theorem step375689 : Forces 13 101 14 [1,3,0,12,10,11,9,6,8,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300620 : Forces 13 101 13 [1,3,0,12,10,11,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step375687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300621 : Forces 13 101 13 [1,3,0,0,10,11,9,6,8,12,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step208351 : Forces 13 101 12 [1,3,0,0,10,11,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300619⟩, step300620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208352 : Forces 13 101 12 [1,3,0,0,10,0,9,6,8,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step132157 : Forces 13 101 11 [1,3,0,0,10,0,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208349⟩, step208350⟩, True.intro⟩, step208351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208353 : Forces 13 101 12 [1,3,0,0,0,10,9,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step208354 : Forces 13 101 12 [1,3,11,0,0,10,9,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step300622 : Forces 13 101 13 [1,3,0,11,0,10,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300623 : Forces 13 101 13 [1,3,12,11,0,10,9,6,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step300624 : Forces 13 101 13 [1,3,0,11,12,10,9,6,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step300625 : Forces 13 101 13 [1,3,0,11,0,10,9,6,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208355 : Forces 13 101 12 [1,3,0,11,0,10,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300623⟩, True.intro⟩, step300624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300626 : Forces 13 101 13 [1,3,0,0,11,10,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300627 : Forces 13 101 13 [1,3,12,0,11,10,9,6,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step300628 : Forces 13 101 13 [1,3,0,12,11,10,9,6,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step300629 : Forces 13 101 13 [1,3,0,0,11,10,9,6,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208356 : Forces 13 101 12 [1,3,0,0,11,10,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step300626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300627⟩, step300628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208357 : Forces 13 101 12 [1,3,0,0,0,10,9,6,8,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step132158 : Forces 13 101 11 [1,3,0,0,0,10,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step208353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208354⟩, step208355⟩, step208356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132159 : Forces 13 101 11 [1,3,0,0,0,0,9,6,8,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72661 : Forces 13 101 10 [1,3,0,0,0,0,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step132154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132155⟩, step132156⟩, step132157⟩, step132158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72662 : Forces 13 101 10 [1,3,0,0,0,0,0,6,8,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33670 : Forces 13 101 9 [1,3,0,0,0,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step72656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72657⟩, step72658⟩, step72659⟩, step72660⟩, step72661⟩, True.intro⟩, True.intro⟩, step72662⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
