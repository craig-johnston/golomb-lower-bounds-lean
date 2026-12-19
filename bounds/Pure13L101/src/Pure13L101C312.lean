import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step57683 : Forces 13 101 10 [1,5,0,8,0,2,0,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57684 : Forces 13 101 10 [1,5,9,8,0,2,0,0,0,0,3,4] [] Required := by
  refine priced 10003 [(385,p 0x32cb299273111ca40c51862883142),(384,p 0x6574d120e61a3148),(1154,p 0x6554d120e61a2948)] ?_
  decide +kernel

theorem step109912 : Forces 13 101 11 [1,5,0,8,9,2,0,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step109913 : Forces 13 101 11 [1,5,10,8,9,2,0,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step109914 : Forces 13 101 11 [1,5,0,8,9,2,10,0,0,0,3,4] [] Required := by
  refine priced 10001 [(556,p 0x19659290712830941442083c618830c2),(277,p 0xcb29928388418420a34518828c2),(1111,p 0xba64210),(556,p 0x2a4a52)] ?_
  decide +kernel

theorem step109915 : Forces 13 101 11 [1,5,0,8,9,2,0,10,0,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(417,p 0x1725291e39cc),(417,p 0x5c94a439ce),(416,p 0x5494a439ce),(417,p 0x2a4a52)] ?_
  decide +kernel

theorem step264553 : Forces 13 101 13 [1,5,0,8,9,2,0,0,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step264554 : Forces 13 101 13 [1,5,12,8,9,2,0,0,10,0,3,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step354525 : Forces 13 101 14 [1,5,0,8,9,2,12,0,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354526 : Forces 13 101 14 [1,5,13,8,9,2,12,0,10,0,3,4] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step354527 : Forces 13 101 14 [1,5,0,8,9,2,12,13,10,0,3,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step354528 : Forces 13 101 14 [1,5,0,8,9,2,12,0,10,13,3,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step264555 : Forces 13 101 13 [1,5,0,8,9,2,12,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step354525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354527⟩, True.intro⟩, step354528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354529 : Forces 13 101 14 [1,5,0,8,9,2,0,12,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354530 : Forces 13 101 14 [1,5,13,8,9,2,0,12,10,0,3,4] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step354531 : Forces 13 101 14 [1,5,0,8,9,2,13,12,10,0,3,4] [] Required := by
  refine priced 9996 [(833,p 0x64c524629034618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step406655 : Forces 13 101 15 [1,5,0,8,9,2,0,12,10,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406656 : Forces 13 101 15 [1,5,14,8,9,2,0,12,10,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step406657 : Forces 13 101 15 [1,5,0,8,9,2,14,12,10,13,3,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step354532 : Forces 13 101 14 [1,5,0,8,9,2,0,12,10,13,3,4] [] Required := by
  refine splitGap ?_ step406655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264556 : Forces 13 101 13 [1,5,0,8,9,2,0,12,10,0,3,4] [] Required := by
  refine splitGap ?_ step354529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354531⟩, True.intro⟩, True.intro⟩, step354532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264557 : Forces 13 101 13 [1,5,0,8,9,2,0,0,10,12,3,4] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step176712 : Forces 13 101 12 [1,5,0,8,9,2,0,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step264553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264555⟩, step264556⟩, True.intro⟩, step264557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109916 : Forces 13 101 11 [1,5,0,8,9,2,0,0,10,0,3,4] [] Required := by
  refine advance 4 6 ?_ step176712
  decide +kernel

theorem step109917 : Forces 13 101 11 [1,5,0,8,9,2,0,0,0,10,3,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step57685 : Forces 13 101 10 [1,5,0,8,9,2,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step109912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109914⟩, step109915⟩, step109916⟩, step109917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109918 : Forces 13 101 11 [1,5,0,8,0,2,9,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step109919 : Forces 13 101 11 [1,5,10,8,0,2,9,0,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e21061e3148),(1,p 0x32aa6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step109920 : Forces 13 101 11 [1,5,0,8,10,2,9,0,0,0,3,4] [] Required := by
  refine priced 8 [(1,p 0xcb29928389418420a34418820c2),(1,p 0xba64210)] ?_
  decide +kernel

theorem step264558 : Forces 13 101 13 [1,5,0,8,0,2,9,10,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step264559 : Forces 13 101 13 [1,5,12,8,0,2,9,10,0,0,3,4] [] Required := by
  refine priced 5 [(1,p 0xcae4a5025271e3148)] ?_
  decide +kernel

theorem step354533 : Forces 13 101 14 [1,5,0,8,12,2,9,10,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step354534 : Forces 13 101 14 [1,5,13,8,12,2,9,10,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step354535 : Forces 13 101 14 [1,5,0,8,12,2,9,10,13,0,3,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step354536 : Forces 13 101 14 [1,5,0,8,12,2,9,10,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step264560 : Forces 13 101 13 [1,5,0,8,12,2,9,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step354533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354535⟩, step354536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354537 : Forces 13 101 14 [1,5,0,8,0,2,9,10,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354538 : Forces 13 101 14 [1,5,13,8,0,2,9,10,12,0,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step354539 : Forces 13 101 14 [1,5,0,8,13,2,9,10,12,0,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step406658 : Forces 13 101 15 [1,5,0,8,0,2,9,10,12,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step406659 : Forces 13 101 15 [1,5,14,8,0,2,9,10,12,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step406660 : Forces 13 101 15 [1,5,0,8,14,2,9,10,12,13,3,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step354540 : Forces 13 101 14 [1,5,0,8,0,2,9,10,12,13,3,4] [] Required := by
  refine splitGap ?_ step406658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406659⟩, True.intro⟩, step406660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264561 : Forces 13 101 13 [1,5,0,8,0,2,9,10,12,0,3,4] [] Required := by
  refine splitGap ?_ step354537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354538⟩, True.intro⟩, step354539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264562 : Forces 13 101 13 [1,5,0,8,0,2,9,10,0,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176713 : Forces 13 101 12 [1,5,0,8,0,2,9,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step264558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264559⟩, True.intro⟩, step264560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264561⟩, step264562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109921 : Forces 13 101 11 [1,5,0,8,0,2,9,10,0,0,3,4] [] Required := by
  refine advance 5 7 ?_ step176713
  decide +kernel

theorem step264563 : Forces 13 101 13 [1,5,0,8,0,2,9,0,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step264564 : Forces 13 101 13 [1,5,12,8,0,2,9,0,10,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step354541 : Forces 13 101 14 [1,5,0,8,12,2,9,0,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354542 : Forces 13 101 14 [1,5,13,8,12,2,9,0,10,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step354543 : Forces 13 101 14 [1,5,0,8,12,2,9,13,10,0,3,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step354544 : Forces 13 101 14 [1,5,0,8,12,2,9,0,10,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step264565 : Forces 13 101 13 [1,5,0,8,12,2,9,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step354541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354543⟩, True.intro⟩, step354544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354545 : Forces 13 101 14 [1,5,0,8,0,2,9,12,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354546 : Forces 13 101 14 [1,5,13,8,0,2,9,12,10,0,3,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step354547 : Forces 13 101 14 [1,5,0,8,13,2,9,12,10,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step354548 : Forces 13 101 14 [1,5,0,8,0,2,9,12,10,13,3,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step264566 : Forces 13 101 13 [1,5,0,8,0,2,9,12,10,0,3,4] [] Required := by
  refine splitGap ?_ step354545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354546⟩, True.intro⟩, step354547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354549 : Forces 13 101 14 [1,5,0,8,0,2,9,0,10,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step354550 : Forces 13 101 14 [1,5,13,8,0,2,9,0,10,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step354551 : Forces 13 101 14 [1,5,0,8,13,2,9,0,10,12,3,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step354552 : Forces 13 101 14 [1,5,0,8,0,2,9,13,10,12,3,4] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step264567 : Forces 13 101 13 [1,5,0,8,0,2,9,0,10,12,3,4] [] Required := by
  refine splitGap ?_ step354549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354550⟩, True.intro⟩, step354551⟩, True.intro⟩, True.intro⟩, step354552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176714 : Forces 13 101 12 [1,5,0,8,0,2,9,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step264563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264564⟩, True.intro⟩, step264565⟩, True.intro⟩, True.intro⟩, step264566⟩, True.intro⟩, step264567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109922 : Forces 13 101 11 [1,5,0,8,0,2,9,0,10,0,3,4] [] Required := by
  refine advance 5 7 ?_ step176714
  decide +kernel

theorem step264568 : Forces 13 101 13 [1,5,0,8,0,2,9,0,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step264569 : Forces 13 101 13 [1,5,12,8,0,2,9,0,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step264570 : Forces 13 101 13 [1,5,0,8,12,2,9,0,0,10,3,4] [] Required := by
  refine priced 4 [(1,p 0x174c841c420c24318818c2)] ?_
  decide +kernel

theorem step406661 : Forces 13 101 15 [1,5,0,8,0,2,9,12,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step406662 : Forces 13 101 15 [1,5,14,8,0,2,9,12,0,10,3,4] [] Required := by
  refine priced 5 [(1,p 0x1725281e3148)] ?_
  decide +kernel

theorem step406663 : Forces 13 101 15 [1,5,0,8,14,2,9,12,0,10,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step433275 : Forces 13 101 16 [1,5,0,8,0,2,9,12,14,10,3,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433276 : Forces 13 101 16 [1,5,15,8,0,2,9,12,14,10,3,4] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step433277 : Forces 13 101 16 [1,5,0,8,15,2,9,12,14,10,3,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step406664 : Forces 13 101 15 [1,5,0,8,0,2,9,12,14,10,3,4] [] Required := by
  refine splitGap ?_ step433275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433276⟩, True.intro⟩, step433277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354553 : Forces 13 101 14 [1,5,0,8,0,2,9,12,0,10,3,4] [] Required := by
  refine splitGap ?_ step406661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406662⟩, True.intro⟩, step406663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264571 : Forces 13 101 13 [1,5,0,8,0,2,9,12,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step354553
  decide +kernel

theorem step264572 : Forces 13 101 13 [1,5,0,8,0,2,9,0,12,10,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x26420e21061e314824418820c2),(833,p 0x8420314a),(2500,p 0x4210)] ?_
  decide +kernel

theorem step176715 : Forces 13 101 12 [1,5,0,8,0,2,9,0,0,10,3,4] [] Required := by
  refine splitGap ?_ step264568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264569⟩, True.intro⟩, step264570⟩, True.intro⟩, True.intro⟩, step264571⟩, step264572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109923 : Forces 13 101 11 [1,5,0,8,0,2,9,0,0,10,3,4] [] Required := by
  refine advance 5 7 ?_ step176715
  decide +kernel

theorem step57686 : Forces 13 101 10 [1,5,0,8,0,2,9,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step109918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109919⟩, True.intro⟩, step109920⟩, True.intro⟩, True.intro⟩, step109921⟩, step109922⟩, step109923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109924 : Forces 13 101 11 [1,5,0,8,0,2,0,9,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109925 : Forces 13 101 11 [1,5,10,8,0,2,0,9,0,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step176716 : Forces 13 101 12 [1,5,0,8,10,2,0,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step176717 : Forces 13 101 12 [1,5,11,8,10,2,0,9,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step176718 : Forces 13 101 12 [1,5,0,8,10,2,11,9,0,0,3,4] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step176719 : Forces 13 101 12 [1,5,0,8,10,2,0,9,11,0,3,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step176720 : Forces 13 101 12 [1,5,0,8,10,2,0,9,0,11,3,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step109926 : Forces 13 101 11 [1,5,0,8,10,2,0,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step176716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176718⟩, True.intro⟩, step176719⟩, step176720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176721 : Forces 13 101 12 [1,5,0,8,0,2,10,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step176722 : Forces 13 101 12 [1,5,11,8,0,2,10,9,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step176723 : Forces 13 101 12 [1,5,0,8,11,2,10,9,0,0,3,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step354554 : Forces 13 101 14 [1,5,0,8,0,2,10,9,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354555 : Forces 13 101 14 [1,5,13,8,0,2,10,9,11,0,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step354556 : Forces 13 101 14 [1,5,0,8,13,2,10,9,11,0,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step354557 : Forces 13 101 14 [1,5,0,8,0,2,10,9,11,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264573 : Forces 13 101 13 [1,5,0,8,0,2,10,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step354554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354555⟩, True.intro⟩, step354556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176724 : Forces 13 101 12 [1,5,0,8,0,2,10,9,11,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264573
  decide +kernel

theorem step354558 : Forces 13 101 14 [1,5,0,8,0,2,10,9,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354559 : Forces 13 101 14 [1,5,13,8,0,2,10,9,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354560 : Forces 13 101 14 [1,5,0,8,13,2,10,9,0,11,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step433278 : Forces 13 101 16 [1,5,0,8,0,2,10,9,13,11,3,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433279 : Forces 13 101 16 [1,5,15,8,0,2,10,9,13,11,3,4] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step433280 : Forces 13 101 16 [1,5,0,8,15,2,10,9,13,11,3,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step406665 : Forces 13 101 15 [1,5,0,8,0,2,10,9,13,11,3,4] [] Required := by
  refine splitGap ?_ step433278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433279⟩, True.intro⟩, step433280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354561 : Forces 13 101 14 [1,5,0,8,0,2,10,9,13,11,3,4] [] Required := by
  refine advance 9 11 ?_ step406665
  decide +kernel

theorem step264574 : Forces 13 101 13 [1,5,0,8,0,2,10,9,0,11,3,4] [] Required := by
  refine splitGap ?_ step354558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354559⟩, True.intro⟩, step354560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176725 : Forces 13 101 12 [1,5,0,8,0,2,10,9,0,11,3,4] [] Required := by
  refine advance 5 7 ?_ step264574
  decide +kernel

theorem step109927 : Forces 13 101 11 [1,5,0,8,0,2,10,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step176721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176722⟩, True.intro⟩, step176723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176724⟩, step176725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176726 : Forces 13 101 12 [1,5,0,8,0,2,0,9,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176727 : Forces 13 101 12 [1,5,11,8,0,2,0,9,10,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step176728 : Forces 13 101 12 [1,5,0,8,11,2,0,9,10,0,3,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step264575 : Forces 13 101 13 [1,5,0,8,0,2,11,9,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step264576 : Forces 13 101 13 [1,5,12,8,0,2,11,9,10,0,3,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step264577 : Forces 13 101 13 [1,5,0,8,12,2,11,9,10,0,3,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step264578 : Forces 13 101 13 [1,5,0,8,0,2,11,9,10,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176729 : Forces 13 101 12 [1,5,0,8,0,2,11,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step264575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264576⟩, True.intro⟩, step264577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264579 : Forces 13 101 13 [1,5,0,8,0,2,0,9,10,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264580 : Forces 13 101 13 [1,5,12,8,0,2,0,9,10,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step264581 : Forces 13 101 13 [1,5,0,8,12,2,0,9,10,11,3,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step264582 : Forces 13 101 13 [1,5,0,8,0,2,12,9,10,11,3,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step176730 : Forces 13 101 12 [1,5,0,8,0,2,0,9,10,11,3,4] [] Required := by
  refine splitGap ?_ step264579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264580⟩, True.intro⟩, step264581⟩, True.intro⟩, step264582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109928 : Forces 13 101 11 [1,5,0,8,0,2,0,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step176726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176727⟩, True.intro⟩, step176728⟩, True.intro⟩, step176729⟩, True.intro⟩, True.intro⟩, step176730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176731 : Forces 13 101 12 [1,5,0,8,0,2,0,9,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176732 : Forces 13 101 12 [1,5,11,8,0,2,0,9,0,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step176733 : Forces 13 101 12 [1,5,0,8,11,2,0,9,0,10,3,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176734 : Forces 13 101 12 [1,5,0,8,0,2,11,9,0,10,3,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step264583 : Forces 13 101 13 [1,5,0,8,0,2,0,9,11,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264584 : Forces 13 101 13 [1,5,12,8,0,2,0,9,11,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step264585 : Forces 13 101 13 [1,5,0,8,12,2,0,9,11,10,3,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step264586 : Forces 13 101 13 [1,5,0,8,0,2,12,9,11,10,3,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step176735 : Forces 13 101 12 [1,5,0,8,0,2,0,9,11,10,3,4] [] Required := by
  refine splitGap ?_ step264583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264584⟩, True.intro⟩, step264585⟩, True.intro⟩, step264586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109929 : Forces 13 101 11 [1,5,0,8,0,2,0,9,0,10,3,4] [] Required := by
  refine splitGap ?_ step176731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176732⟩, True.intro⟩, step176733⟩, True.intro⟩, step176734⟩, True.intro⟩, step176735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57687 : Forces 13 101 10 [1,5,0,8,0,2,0,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step109924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109925⟩, True.intro⟩, step109926⟩, True.intro⟩, step109927⟩, True.intro⟩, step109928⟩, step109929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109930 : Forces 13 101 11 [1,5,0,8,0,2,0,0,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176736 : Forces 13 101 12 [1,5,10,8,0,2,0,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step176737 : Forces 13 101 12 [1,5,10,8,11,2,0,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step176738 : Forces 13 101 12 [1,5,10,8,0,2,11,0,9,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step264587 : Forces 13 101 13 [1,5,10,8,0,2,0,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step264588 : Forces 13 101 13 [1,5,10,8,12,2,0,11,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step264589 : Forces 13 101 13 [1,5,10,8,0,2,12,11,9,0,3,4] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step264590 : Forces 13 101 13 [1,5,10,8,0,2,0,11,9,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step176739 : Forces 13 101 12 [1,5,10,8,0,2,0,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step264587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264588⟩, True.intro⟩, step264589⟩, True.intro⟩, True.intro⟩, step264590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176740 : Forces 13 101 12 [1,5,10,8,0,2,0,0,9,11,3,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step109931 : Forces 13 101 11 [1,5,10,8,0,2,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step176736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176737⟩, True.intro⟩, step176738⟩, step176739⟩, True.intro⟩, step176740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176741 : Forces 13 101 12 [1,5,0,8,10,2,0,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step176742 : Forces 13 101 12 [1,5,11,8,10,2,0,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step406666 : Forces 13 101 15 [1,5,0,8,10,2,11,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406667 : Forces 13 101 15 [1,5,14,8,10,2,11,0,9,0,3,4] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step406668 : Forces 13 101 15 [1,5,0,8,10,2,11,14,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step406669 : Forces 13 101 15 [1,5,0,8,10,2,11,0,9,14,3,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step354562 : Forces 13 101 14 [1,5,0,8,10,2,11,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step406666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406668⟩, True.intro⟩, step406669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264591 : Forces 13 101 13 [1,5,0,8,10,2,11,0,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step354562
  decide +kernel

theorem step176743 : Forces 13 101 12 [1,5,0,8,10,2,11,0,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step264591
  decide +kernel

theorem step176744 : Forces 13 101 12 [1,5,0,8,10,2,0,11,9,0,3,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step176745 : Forces 13 101 12 [1,5,0,8,10,2,0,0,9,11,3,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step109932 : Forces 13 101 11 [1,5,0,8,10,2,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step176741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176743⟩, step176744⟩, True.intro⟩, step176745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176746 : Forces 13 101 12 [1,5,0,8,0,2,10,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step176747 : Forces 13 101 12 [1,5,11,8,0,2,10,0,9,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step406670 : Forces 13 101 15 [1,5,0,8,11,2,10,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406671 : Forces 13 101 15 [1,5,14,8,11,2,10,0,9,0,3,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step406672 : Forces 13 101 15 [1,5,0,8,11,2,10,14,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step406673 : Forces 13 101 15 [1,5,0,8,11,2,10,0,9,14,3,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step354563 : Forces 13 101 14 [1,5,0,8,11,2,10,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step406670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406672⟩, True.intro⟩, step406673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264592 : Forces 13 101 13 [1,5,0,8,11,2,10,0,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step354563
  decide +kernel

theorem step176748 : Forces 13 101 12 [1,5,0,8,11,2,10,0,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264592
  decide +kernel

theorem step354564 : Forces 13 101 14 [1,5,0,8,0,2,10,11,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354565 : Forces 13 101 14 [1,5,13,8,0,2,10,11,9,0,3,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step354566 : Forces 13 101 14 [1,5,0,8,13,2,10,11,9,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step354567 : Forces 13 101 14 [1,5,0,8,0,2,10,11,9,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264593 : Forces 13 101 13 [1,5,0,8,0,2,10,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step354564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354565⟩, True.intro⟩, step354566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176749 : Forces 13 101 12 [1,5,0,8,0,2,10,11,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264593
  decide +kernel

theorem step176750 : Forces 13 101 12 [1,5,0,8,0,2,10,0,9,11,3,4] [] Required := by
  refine priced 16 [(1,p 0x2a4a0e25061e394824418820c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x26420e21061e314824318818c2)] ?_
  decide +kernel

theorem step109933 : Forces 13 101 11 [1,5,0,8,0,2,10,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step176746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176747⟩, True.intro⟩, step176748⟩, True.intro⟩, True.intro⟩, step176749⟩, True.intro⟩, step176750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176751 : Forces 13 101 12 [1,5,0,8,0,2,0,10,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176752 : Forces 13 101 12 [1,5,11,8,0,2,0,10,9,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step176753 : Forces 13 101 12 [1,5,0,8,11,2,0,10,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step264594 : Forces 13 101 13 [1,5,0,8,0,2,11,10,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step406674 : Forces 13 101 15 [1,5,12,8,0,2,11,10,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step406675 : Forces 13 101 15 [1,5,12,8,14,2,11,10,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step406676 : Forces 13 101 15 [1,5,12,8,0,2,11,10,9,14,3,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step354568 : Forces 13 101 14 [1,5,12,8,0,2,11,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step406674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264595 : Forces 13 101 13 [1,5,12,8,0,2,11,10,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step354568
  decide +kernel

theorem step264596 : Forces 13 101 13 [1,5,0,8,12,2,11,10,9,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40b51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step264597 : Forces 13 101 13 [1,5,0,8,0,2,11,10,9,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176754 : Forces 13 101 12 [1,5,0,8,0,2,11,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step264594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264595⟩, True.intro⟩, step264596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264598 : Forces 13 101 13 [1,5,0,8,0,2,0,10,9,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264599 : Forces 13 101 13 [1,5,12,8,0,2,0,10,9,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step264600 : Forces 13 101 13 [1,5,0,8,12,2,0,10,9,11,3,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step264601 : Forces 13 101 13 [1,5,0,8,0,2,12,10,9,11,3,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step176755 : Forces 13 101 12 [1,5,0,8,0,2,0,10,9,11,3,4] [] Required := by
  refine splitGap ?_ step264598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264599⟩, True.intro⟩, step264600⟩, True.intro⟩, step264601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109934 : Forces 13 101 11 [1,5,0,8,0,2,0,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step176751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176752⟩, True.intro⟩, step176753⟩, True.intro⟩, step176754⟩, True.intro⟩, True.intro⟩, step176755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176756 : Forces 13 101 12 [1,5,0,8,0,2,0,0,9,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176757 : Forces 13 101 12 [1,5,11,8,0,2,0,0,9,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step176758 : Forces 13 101 12 [1,5,0,8,11,2,0,0,9,10,3,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176759 : Forces 13 101 12 [1,5,0,8,0,2,11,0,9,10,3,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step176760 : Forces 13 101 12 [1,5,0,8,0,2,0,11,9,10,3,4] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step109935 : Forces 13 101 11 [1,5,0,8,0,2,0,0,9,10,3,4] [] Required := by
  refine splitGap ?_ step176756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176757⟩, True.intro⟩, step176758⟩, True.intro⟩, step176759⟩, step176760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57688 : Forces 13 101 10 [1,5,0,8,0,2,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step109930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109931⟩, True.intro⟩, step109932⟩, True.intro⟩, step109933⟩, step109934⟩, True.intro⟩, step109935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109936 : Forces 13 101 11 [1,5,0,8,0,2,0,0,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109937 : Forces 13 101 11 [1,5,10,8,0,2,0,0,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step109938 : Forces 13 101 11 [1,5,0,8,10,2,0,0,0,9,3,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step109939 : Forces 13 101 11 [1,5,0,8,0,2,10,0,0,9,3,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step176761 : Forces 13 101 12 [1,5,0,8,0,2,0,10,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176762 : Forces 13 101 12 [1,5,11,8,0,2,0,10,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step406677 : Forces 13 101 15 [1,5,0,8,11,2,0,10,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step406678 : Forces 13 101 15 [1,5,14,8,11,2,0,10,0,9,3,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step406679 : Forces 13 101 15 [1,5,0,8,11,2,14,10,0,9,3,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step433281 : Forces 13 101 16 [1,5,0,8,11,2,0,10,14,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step433282 : Forces 13 101 16 [1,5,15,8,11,2,0,10,14,9,3,4] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step433283 : Forces 13 101 16 [1,5,0,8,11,2,15,10,14,9,3,4] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step406680 : Forces 13 101 15 [1,5,0,8,11,2,0,10,14,9,3,4] [] Required := by
  refine splitGap ?_ step433281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354569 : Forces 13 101 14 [1,5,0,8,11,2,0,10,0,9,3,4] [] Required := by
  refine splitGap ?_ step406677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406679⟩, True.intro⟩, step406680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264602 : Forces 13 101 13 [1,5,0,8,11,2,0,10,0,9,3,4] [] Required := by
  refine advance 4 6 ?_ step354569
  decide +kernel

theorem step176763 : Forces 13 101 12 [1,5,0,8,11,2,0,10,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step264602
  decide +kernel

theorem step406681 : Forces 13 101 15 [1,5,0,8,0,2,11,10,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step406682 : Forces 13 101 15 [1,5,14,8,0,2,11,10,0,9,3,4] [] Required := by
  refine priced 5 [(1,p 0x1725281e3148)] ?_
  decide +kernel

theorem step406683 : Forces 13 101 15 [1,5,0,8,14,2,11,10,0,9,3,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step406684 : Forces 13 101 15 [1,5,0,8,0,2,11,10,14,9,3,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step354570 : Forces 13 101 14 [1,5,0,8,0,2,11,10,0,9,3,4] [] Required := by
  refine splitGap ?_ step406681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406682⟩, True.intro⟩, step406683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264603 : Forces 13 101 13 [1,5,0,8,0,2,11,10,0,9,3,4] [] Required := by
  refine advance 5 7 ?_ step354570
  decide +kernel

theorem step176764 : Forces 13 101 12 [1,5,0,8,0,2,11,10,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step264603
  decide +kernel

theorem step176765 : Forces 13 101 12 [1,5,0,8,0,2,0,10,11,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step109940 : Forces 13 101 11 [1,5,0,8,0,2,0,10,0,9,3,4] [] Required := by
  refine splitGap ?_ step176761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176762⟩, True.intro⟩, step176763⟩, True.intro⟩, step176764⟩, True.intro⟩, step176765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109941 : Forces 13 101 11 [1,5,0,8,0,2,0,0,10,9,3,4] [] Required := by
  refine priced 10002 [(1250,p 0x5d120e61e314824418820c2),(417,p 0x4d120e61e314824418820c2),(833,p 0x113c7398314a)] ?_
  decide +kernel

theorem step57689 : Forces 13 101 10 [1,5,0,8,0,2,0,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step109936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109937⟩, True.intro⟩, step109938⟩, True.intro⟩, step109939⟩, step109940⟩, step109941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26368 : Forces 13 101 9 [1,5,0,8,0,2,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step57683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57684⟩, True.intro⟩, step57685⟩, True.intro⟩, step57686⟩, step57687⟩, step57688⟩, step57689⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
