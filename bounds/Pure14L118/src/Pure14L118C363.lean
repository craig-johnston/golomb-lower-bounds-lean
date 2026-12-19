import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30658 : Forces 14 118 11 [1,3,0,0,0,9,7,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step56820 : Forces 14 118 12 [1,3,10,0,0,9,7,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step97535 : Forces 14 118 13 [1,3,10,11,0,9,7,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step97536 : Forces 14 118 13 [1,3,10,11,12,9,7,0,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step97537 : Forces 14 118 13 [1,3,10,11,0,9,7,12,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step97538 : Forces 14 118 13 [1,3,10,11,0,9,7,0,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step97539 : Forces 14 118 13 [1,3,10,11,0,9,7,0,0,5,12,6,2] [] Required := by
  refine collision 0 4 9 13 25 ?_
  decide +kernel

theorem step56821 : Forces 14 118 12 [1,3,10,11,0,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97536⟩, True.intro⟩, True.intro⟩, step97537⟩, step97538⟩, True.intro⟩, step97539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97540 : Forces 14 118 13 [1,3,10,0,11,9,7,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97541 : Forces 14 118 13 [1,3,10,12,11,9,7,0,0,5,0,6,2] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step175234 : Forces 14 118 16 [1,3,10,0,11,9,7,12,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175235 : Forces 14 118 16 [1,3,10,15,11,9,7,12,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step175236 : Forces 14 118 16 [1,3,10,0,11,9,7,12,15,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step175237 : Forces 14 118 16 [1,3,10,0,11,9,7,12,0,5,15,6,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step164461 : Forces 14 118 15 [1,3,10,0,11,9,7,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175236⟩, True.intro⟩, step175237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138748 : Forces 14 118 14 [1,3,10,0,11,9,7,12,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164461
  decide +kernel

theorem step97542 : Forces 14 118 13 [1,3,10,0,11,9,7,12,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138748
  decide +kernel

theorem step97543 : Forces 14 118 13 [1,3,10,0,11,9,7,0,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step97544 : Forces 14 118 13 [1,3,10,0,11,9,7,0,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56822 : Forces 14 118 12 [1,3,10,0,11,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97542⟩, step97543⟩, True.intro⟩, step97544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97545 : Forces 14 118 13 [1,3,10,0,0,9,7,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97546 : Forces 14 118 13 [1,3,10,12,0,9,7,11,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step175238 : Forces 14 118 16 [1,3,10,0,12,9,7,11,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175239 : Forces 14 118 16 [1,3,10,15,12,9,7,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step185294 : Forces 14 118 18 [1,3,10,0,12,9,7,11,15,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185295 : Forces 14 118 18 [1,3,10,17,12,9,7,11,15,5,0,6,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step185296 : Forces 14 118 18 [1,3,10,0,12,9,7,11,15,5,17,6,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step181737 : Forces 14 118 17 [1,3,10,0,12,9,7,11,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step185294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175240 : Forces 14 118 16 [1,3,10,0,12,9,7,11,15,5,0,6,2] [] Required := by
  refine advance 5 7 ?_ step181737
  decide +kernel

theorem step175241 : Forces 14 118 16 [1,3,10,0,12,9,7,11,0,5,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step164462 : Forces 14 118 15 [1,3,10,0,12,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175240⟩, True.intro⟩, step175241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138749 : Forces 14 118 14 [1,3,10,0,12,9,7,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164462
  decide +kernel

theorem step97547 : Forces 14 118 13 [1,3,10,0,12,9,7,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138749
  decide +kernel

theorem step97548 : Forces 14 118 13 [1,3,10,0,0,9,7,11,12,5,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e58841842082102),(1,p 0x2d6b162108),(2,p 0x162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step97549 : Forces 14 118 13 [1,3,10,0,0,9,7,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56823 : Forces 14 118 12 [1,3,10,0,0,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97546⟩, step97547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97548⟩, True.intro⟩, step97549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56824 : Forces 14 118 12 [1,3,10,0,0,9,7,0,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56825 : Forces 14 118 12 [1,3,10,0,0,9,7,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step30659 : Forces 14 118 11 [1,3,10,0,0,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56821⟩, step56822⟩, True.intro⟩, True.intro⟩, step56823⟩, step56824⟩, True.intro⟩, step56825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56826 : Forces 14 118 12 [1,3,0,10,0,9,7,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step97550 : Forces 14 118 13 [1,3,11,10,0,9,7,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step97551 : Forces 14 118 13 [1,3,11,10,12,9,7,0,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step138750 : Forces 14 118 14 [1,3,11,10,0,9,7,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step138751 : Forces 14 118 14 [1,3,11,10,13,9,7,12,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step138752 : Forces 14 118 14 [1,3,11,10,0,9,7,12,13,5,0,6,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step138753 : Forces 14 118 14 [1,3,11,10,0,9,7,12,0,5,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step97552 : Forces 14 118 13 [1,3,11,10,0,9,7,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138752⟩, True.intro⟩, step138753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138754 : Forces 14 118 14 [1,3,11,10,0,9,7,0,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step138755 : Forces 14 118 14 [1,3,11,10,13,9,7,0,12,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step138756 : Forces 14 118 14 [1,3,11,10,0,9,7,13,12,5,0,6,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step138757 : Forces 14 118 14 [1,3,11,10,0,9,7,0,12,5,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step97553 : Forces 14 118 13 [1,3,11,10,0,9,7,0,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138755⟩, True.intro⟩, True.intro⟩, step138756⟩, True.intro⟩, True.intro⟩, step138757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97554 : Forces 14 118 13 [1,3,11,10,0,9,7,0,0,5,12,6,2] [] Required := by
  refine collision 0 4 9 13 25 ?_
  decide +kernel

theorem step56827 : Forces 14 118 12 [1,3,11,10,0,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97551⟩, True.intro⟩, True.intro⟩, step97552⟩, step97553⟩, True.intro⟩, step97554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97555 : Forces 14 118 13 [1,3,0,10,11,9,7,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step97556 : Forces 14 118 13 [1,3,12,10,11,9,7,0,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step138758 : Forces 14 118 14 [1,3,0,10,11,9,7,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138759 : Forces 14 118 14 [1,3,13,10,11,9,7,12,0,5,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step138760 : Forces 14 118 14 [1,3,0,10,11,9,7,12,13,5,0,6,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step138761 : Forces 14 118 14 [1,3,0,10,11,9,7,12,0,5,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step97557 : Forces 14 118 13 [1,3,0,10,11,9,7,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138760⟩, True.intro⟩, step138761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97558 : Forces 14 118 13 [1,3,0,10,11,9,7,0,12,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97559 : Forces 14 118 13 [1,3,0,10,11,9,7,0,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56828 : Forces 14 118 12 [1,3,0,10,11,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97557⟩, step97558⟩, True.intro⟩, step97559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97560 : Forces 14 118 13 [1,3,0,10,0,9,7,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97561 : Forces 14 118 13 [1,3,12,10,0,9,7,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step138762 : Forces 14 118 14 [1,3,0,10,12,9,7,11,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138763 : Forces 14 118 14 [1,3,13,10,12,9,7,11,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step138764 : Forces 14 118 14 [1,3,0,10,12,9,7,11,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138765 : Forces 14 118 14 [1,3,0,10,12,9,7,11,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97562 : Forces 14 118 13 [1,3,0,10,12,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138764⟩, True.intro⟩, step138765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97563 : Forces 14 118 13 [1,3,0,10,0,9,7,11,12,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step97564 : Forces 14 118 13 [1,3,0,10,0,9,7,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56829 : Forces 14 118 12 [1,3,0,10,0,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97561⟩, True.intro⟩, step97562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97563⟩, True.intro⟩, step97564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56830 : Forces 14 118 12 [1,3,0,10,0,9,7,0,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56831 : Forces 14 118 12 [1,3,0,10,0,9,7,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step30660 : Forces 14 118 11 [1,3,0,10,0,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56827⟩, True.intro⟩, step56828⟩, True.intro⟩, True.intro⟩, step56829⟩, step56830⟩, True.intro⟩, step56831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56832 : Forces 14 118 12 [1,3,0,0,10,9,7,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step97565 : Forces 14 118 13 [1,3,11,0,10,9,7,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97566 : Forces 14 118 13 [1,3,11,12,10,9,7,0,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step97567 : Forces 14 118 13 [1,3,11,0,10,9,7,12,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step138766 : Forces 14 118 14 [1,3,11,0,10,9,7,0,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138767 : Forces 14 118 14 [1,3,11,13,10,9,7,0,12,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step138768 : Forces 14 118 14 [1,3,11,0,10,9,7,13,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step138769 : Forces 14 118 14 [1,3,11,0,10,9,7,0,12,5,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step97568 : Forces 14 118 13 [1,3,11,0,10,9,7,0,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138768⟩, True.intro⟩, True.intro⟩, step138769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97569 : Forces 14 118 13 [1,3,11,0,10,9,7,0,0,5,12,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x5532107162106),(1428,p 0x5512107162106),(1429,p 0x1344841c2108)] ?_
  decide +kernel

theorem step56833 : Forces 14 118 12 [1,3,11,0,10,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97567⟩, step97568⟩, True.intro⟩, step97569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97570 : Forces 14 118 13 [1,3,0,11,10,9,7,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step97571 : Forces 14 118 13 [1,3,12,11,10,9,7,0,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step97572 : Forces 14 118 13 [1,3,0,11,10,9,7,12,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97573 : Forces 14 118 13 [1,3,0,11,10,9,7,0,12,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97574 : Forces 14 118 13 [1,3,0,11,10,9,7,0,0,5,12,6,2] [] Required := by
  refine priced 16 [(1,p 0x36a948388418420a2c418820c2),(1,p 0x154c841c420c1c318818c2),(2,p 0xaa2420e1c318818c2)] ?_
  decide +kernel

theorem step56834 : Forces 14 118 12 [1,3,0,11,10,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97572⟩, step97573⟩, True.intro⟩, step97574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97575 : Forces 14 118 13 [1,3,0,0,10,9,7,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97576 : Forces 14 118 13 [1,3,12,0,10,9,7,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step138770 : Forces 14 118 14 [1,3,0,12,10,9,7,11,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138771 : Forces 14 118 14 [1,3,13,12,10,9,7,11,0,5,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step138772 : Forces 14 118 14 [1,3,0,12,10,9,7,11,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138773 : Forces 14 118 14 [1,3,0,12,10,9,7,11,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step97577 : Forces 14 118 13 [1,3,0,12,10,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138772⟩, True.intro⟩, step138773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138774 : Forces 14 118 14 [1,3,0,0,10,9,7,11,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step138775 : Forces 14 118 14 [1,3,13,0,10,9,7,11,12,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step138776 : Forces 14 118 14 [1,3,0,13,10,9,7,11,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step138777 : Forces 14 118 14 [1,3,0,0,10,9,7,11,12,5,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step97578 : Forces 14 118 13 [1,3,0,0,10,9,7,11,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138775⟩, step138776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97579 : Forces 14 118 13 [1,3,0,0,10,9,7,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56835 : Forces 14 118 12 [1,3,0,0,10,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97576⟩, step97577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97578⟩, True.intro⟩, step97579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56836 : Forces 14 118 12 [1,3,0,0,10,9,7,0,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56837 : Forces 14 118 12 [1,3,0,0,10,9,7,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step30661 : Forces 14 118 11 [1,3,0,0,10,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56833⟩, step56834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56835⟩, step56836⟩, True.intro⟩, step56837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56838 : Forces 14 118 12 [1,3,0,0,0,9,7,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step97580 : Forces 14 118 13 [1,3,11,0,0,9,7,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97581 : Forces 14 118 13 [1,3,11,12,0,9,7,10,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step138778 : Forces 14 118 14 [1,3,11,0,12,9,7,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138779 : Forces 14 118 14 [1,3,11,13,12,9,7,10,0,5,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step138780 : Forces 14 118 14 [1,3,11,0,12,9,7,10,13,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step138781 : Forces 14 118 14 [1,3,11,0,12,9,7,10,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97582 : Forces 14 118 13 [1,3,11,0,12,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138780⟩, True.intro⟩, step138781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97583 : Forces 14 118 13 [1,3,11,0,0,9,7,10,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97584 : Forces 14 118 13 [1,3,11,0,0,9,7,10,0,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56839 : Forces 14 118 12 [1,3,11,0,0,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97581⟩, step97582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97583⟩, True.intro⟩, step97584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97585 : Forces 14 118 13 [1,3,0,11,0,9,7,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97586 : Forces 14 118 13 [1,3,12,11,0,9,7,10,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step138782 : Forces 14 118 14 [1,3,0,11,12,9,7,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138783 : Forces 14 118 14 [1,3,13,11,12,9,7,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138784 : Forces 14 118 14 [1,3,0,11,12,9,7,10,13,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step138785 : Forces 14 118 14 [1,3,0,11,12,9,7,10,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97587 : Forces 14 118 13 [1,3,0,11,12,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138784⟩, True.intro⟩, step138785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97588 : Forces 14 118 13 [1,3,0,11,0,9,7,10,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97589 : Forces 14 118 13 [1,3,0,11,0,9,7,10,0,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56840 : Forces 14 118 12 [1,3,0,11,0,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97586⟩, True.intro⟩, step97587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97588⟩, True.intro⟩, step97589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97590 : Forces 14 118 13 [1,3,0,0,11,9,7,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97591 : Forces 14 118 13 [1,3,12,0,11,9,7,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step138786 : Forces 14 118 14 [1,3,0,12,11,9,7,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138787 : Forces 14 118 14 [1,3,13,12,11,9,7,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138788 : Forces 14 118 14 [1,3,0,12,11,9,7,10,13,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step138789 : Forces 14 118 14 [1,3,0,12,11,9,7,10,0,5,13,6,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step97592 : Forces 14 118 13 [1,3,0,12,11,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138788⟩, True.intro⟩, step138789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97593 : Forces 14 118 13 [1,3,0,0,11,9,7,10,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97594 : Forces 14 118 13 [1,3,0,0,11,9,7,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56841 : Forces 14 118 12 [1,3,0,0,11,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97591⟩, step97592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97593⟩, True.intro⟩, step97594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56842 : Forces 14 118 12 [1,3,0,0,0,9,7,10,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56843 : Forces 14 118 12 [1,3,0,0,0,9,7,10,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step30662 : Forces 14 118 11 [1,3,0,0,0,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56839⟩, step56840⟩, step56841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56842⟩, True.intro⟩, step56843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56844 : Forces 14 118 12 [1,3,0,0,0,9,7,0,10,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step56845 : Forces 14 118 12 [1,3,11,0,0,9,7,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56846 : Forces 14 118 12 [1,3,0,11,0,9,7,0,10,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step97595 : Forces 14 118 13 [1,3,0,0,11,9,7,0,10,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step97596 : Forces 14 118 13 [1,3,12,0,11,9,7,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step97597 : Forces 14 118 13 [1,3,0,12,11,9,7,0,10,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97598 : Forces 14 118 13 [1,3,0,0,11,9,7,12,10,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step97599 : Forces 14 118 13 [1,3,0,0,11,9,7,0,10,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56847 : Forces 14 118 12 [1,3,0,0,11,9,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step97595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97596⟩, step97597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97598⟩, True.intro⟩, True.intro⟩, step97599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56848 : Forces 14 118 12 [1,3,0,0,0,9,7,11,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad044f2c518828c2)] ?_
  decide +kernel

theorem step56849 : Forces 14 118 12 [1,3,0,0,0,9,7,0,10,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step30663 : Forces 14 118 11 [1,3,0,0,0,9,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step56844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56845⟩, step56846⟩, step56847⟩, True.intro⟩, True.intro⟩, step56848⟩, True.intro⟩, True.intro⟩, step56849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30664 : Forces 14 118 11 [1,3,0,0,0,9,7,0,0,5,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step16597 : Forces 14 118 10 [1,3,0,0,0,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30659⟩, step30660⟩, step30661⟩, True.intro⟩, True.intro⟩, step30662⟩, step30663⟩, True.intro⟩, step30664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30665 : Forces 14 118 11 [1,3,0,0,0,0,7,9,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step56850 : Forces 14 118 12 [1,3,10,0,0,0,7,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a278c41852082902),(2,p 0x6cd5a8a94940949c89e68841842082102),(2,p 0x6ad64c94a079a2108)] ?_
  decide +kernel

theorem step56851 : Forces 14 118 12 [1,3,10,11,0,0,7,9,0,5,0,6,2] [] Required := by
  refine priced 9998 [(1111,p 0x366ad45ca4a0524e44f18a40a51852882942),(370,p 0x6cd5a8a94940a49c89a2948)] ?_
  decide +kernel

theorem step97600 : Forces 14 118 13 [1,3,10,0,11,0,7,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97601 : Forces 14 118 13 [1,3,10,12,11,0,7,9,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step175242 : Forces 14 118 16 [1,3,10,0,11,12,7,9,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175243 : Forces 14 118 16 [1,3,10,15,11,12,7,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step185297 : Forces 14 118 18 [1,3,10,0,11,12,7,9,15,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185298 : Forces 14 118 18 [1,3,10,17,11,12,7,9,15,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step185299 : Forces 14 118 18 [1,3,10,0,11,12,7,9,15,5,17,6,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step181738 : Forces 14 118 17 [1,3,10,0,11,12,7,9,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step185297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175244 : Forces 14 118 16 [1,3,10,0,11,12,7,9,15,5,0,6,2] [] Required := by
  refine advance 6 8 ?_ step181738
  decide +kernel

theorem step175245 : Forces 14 118 16 [1,3,10,0,11,12,7,9,0,5,15,6,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step164463 : Forces 14 118 15 [1,3,10,0,11,12,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175244⟩, True.intro⟩, step175245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138790 : Forces 14 118 14 [1,3,10,0,11,12,7,9,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164463
  decide +kernel

theorem step97602 : Forces 14 118 13 [1,3,10,0,11,12,7,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138790
  decide +kernel

theorem step97603 : Forces 14 118 13 [1,3,10,0,11,0,7,9,12,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831468a41852082902),(555,p 0x6cd5a862d244831468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step97604 : Forces 14 118 13 [1,3,10,0,11,0,7,9,0,5,12,6,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step56852 : Forces 14 118 12 [1,3,10,0,11,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97601⟩, True.intro⟩, step97602⟩, True.intro⟩, True.intro⟩, step97603⟩, True.intro⟩, step97604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56853 : Forces 14 118 12 [1,3,10,0,0,11,7,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58841842082102),(1666,p 0x2529162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step56854 : Forces 14 118 12 [1,3,10,0,0,0,7,9,11,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56855 : Forces 14 118 12 [1,3,10,0,0,0,7,9,0,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30666 : Forces 14 118 11 [1,3,10,0,0,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56851⟩, step56852⟩, step56853⟩, True.intro⟩, True.intro⟩, step56854⟩, True.intro⟩, step56855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56856 : Forces 14 118 12 [1,3,0,10,0,0,7,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step56857 : Forces 14 118 12 [1,3,11,10,0,0,7,9,0,5,0,6,2] [] Required := by
  refine priced 9998 [(1111,p 0x366ad45ca4a0524e44f18a40a51852882942),(370,p 0x6cd5a8a94940a49c89a2948)] ?_
  decide +kernel

theorem step97605 : Forces 14 118 13 [1,3,0,10,11,0,7,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step97606 : Forces 14 118 13 [1,3,12,10,11,0,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138791 : Forces 14 118 14 [1,3,0,10,11,12,7,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138792 : Forces 14 118 14 [1,3,13,10,11,12,7,9,0,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138793 : Forces 14 118 14 [1,3,0,10,11,12,7,9,13,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step138794 : Forces 14 118 14 [1,3,0,10,11,12,7,9,0,5,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step97607 : Forces 14 118 13 [1,3,0,10,11,12,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138793⟩, True.intro⟩, step138794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97608 : Forces 14 118 13 [1,3,0,10,11,0,7,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step97609 : Forces 14 118 13 [1,3,0,10,11,0,7,9,0,5,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step56858 : Forces 14 118 12 [1,3,0,10,11,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97606⟩, True.intro⟩, True.intro⟩, step97607⟩, True.intro⟩, True.intro⟩, step97608⟩, True.intro⟩, step97609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97610 : Forces 14 118 13 [1,3,0,10,0,11,7,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97611 : Forces 14 118 13 [1,3,12,10,0,11,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138795 : Forces 14 118 14 [1,3,0,10,12,11,7,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138796 : Forces 14 118 14 [1,3,13,10,12,11,7,9,0,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138797 : Forces 14 118 14 [1,3,0,10,12,11,7,9,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138798 : Forces 14 118 14 [1,3,0,10,12,11,7,9,0,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step97612 : Forces 14 118 13 [1,3,0,10,12,11,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138797⟩, True.intro⟩, step138798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97613 : Forces 14 118 13 [1,3,0,10,0,11,7,9,12,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step97614 : Forces 14 118 13 [1,3,0,10,0,11,7,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56859 : Forces 14 118 12 [1,3,0,10,0,11,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97611⟩, True.intro⟩, step97612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97613⟩, True.intro⟩, step97614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56860 : Forces 14 118 12 [1,3,0,10,0,0,7,9,11,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56861 : Forces 14 118 12 [1,3,0,10,0,0,7,9,0,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30667 : Forces 14 118 11 [1,3,0,10,0,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56857⟩, True.intro⟩, step56858⟩, step56859⟩, True.intro⟩, True.intro⟩, step56860⟩, True.intro⟩, step56861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56862 : Forces 14 118 12 [1,3,0,0,10,0,7,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step97615 : Forces 14 118 13 [1,3,11,0,10,0,7,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97616 : Forces 14 118 13 [1,3,11,12,10,0,7,9,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step138799 : Forces 14 118 14 [1,3,11,0,10,12,7,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138800 : Forces 14 118 14 [1,3,11,13,10,12,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step138801 : Forces 14 118 14 [1,3,11,0,10,12,7,9,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step138802 : Forces 14 118 14 [1,3,11,0,10,12,7,9,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97617 : Forces 14 118 13 [1,3,11,0,10,12,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138801⟩, True.intro⟩, step138802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138803 : Forces 14 118 14 [1,3,11,0,10,0,7,9,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step138804 : Forces 14 118 14 [1,3,11,13,10,0,7,9,12,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step186515 : Forces 14 118 19 [1,3,11,0,10,13,7,9,12,5,0,6,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186516 : Forces 14 118 19 [1,3,11,18,10,13,7,9,12,5,0,6,2] [] Required := by
  refine collision 0 4 6 10 33 ?_
  decide +kernel

theorem step186517 : Forces 14 118 19 [1,3,11,0,10,13,7,9,12,5,18,6,2] [] Required := by
  refine collision 7 10 10 13 26 ?_
  decide +kernel

theorem step185300 : Forces 14 118 18 [1,3,11,0,10,13,7,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step186515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181739 : Forces 14 118 17 [1,3,11,0,10,13,7,9,12,5,0,6,2] [] Required := by
  refine advance 8 10 ?_ step185300
  decide +kernel

theorem step175246 : Forces 14 118 16 [1,3,11,0,10,13,7,9,12,5,0,6,2] [] Required := by
  refine advance 6 8 ?_ step181739
  decide +kernel

theorem step164464 : Forces 14 118 15 [1,3,11,0,10,13,7,9,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175246
  decide +kernel

theorem step138805 : Forces 14 118 14 [1,3,11,0,10,13,7,9,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164464
  decide +kernel

theorem step138806 : Forces 14 118 14 [1,3,11,0,10,0,7,9,12,5,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step97618 : Forces 14 118 13 [1,3,11,0,10,0,7,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138804⟩, True.intro⟩, step138805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97619 : Forces 14 118 13 [1,3,11,0,10,0,7,9,0,5,12,6,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step56863 : Forces 14 118 12 [1,3,11,0,10,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97616⟩, True.intro⟩, step97617⟩, True.intro⟩, True.intro⟩, step97618⟩, True.intro⟩, step97619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97620 : Forces 14 118 13 [1,3,0,11,10,0,7,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step97621 : Forces 14 118 13 [1,3,12,11,10,0,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138807 : Forces 14 118 14 [1,3,0,11,10,12,7,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138808 : Forces 14 118 14 [1,3,13,11,10,12,7,9,0,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138809 : Forces 14 118 14 [1,3,0,11,10,12,7,9,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step138810 : Forces 14 118 14 [1,3,0,11,10,12,7,9,0,5,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step97622 : Forces 14 118 13 [1,3,0,11,10,12,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138809⟩, True.intro⟩, step138810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97623 : Forces 14 118 13 [1,3,0,11,10,0,7,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step138811 : Forces 14 118 14 [1,3,0,11,10,0,7,9,0,5,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step138812 : Forces 14 118 14 [1,3,13,11,10,0,7,9,0,5,12,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step138813 : Forces 14 118 14 [1,3,0,11,10,13,7,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step138814 : Forces 14 118 14 [1,3,0,11,10,0,7,9,13,5,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step97624 : Forces 14 118 13 [1,3,0,11,10,0,7,9,0,5,12,6,2] [] Required := by
  refine splitGap ?_ step138811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138812⟩, True.intro⟩, True.intro⟩, step138813⟩, True.intro⟩, True.intro⟩, step138814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56864 : Forces 14 118 12 [1,3,0,11,10,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97621⟩, True.intro⟩, True.intro⟩, step97622⟩, True.intro⟩, True.intro⟩, step97623⟩, True.intro⟩, step97624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97625 : Forces 14 118 13 [1,3,0,0,10,11,7,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97626 : Forces 14 118 13 [1,3,12,0,10,11,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138815 : Forces 14 118 14 [1,3,0,12,10,11,7,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138816 : Forces 14 118 14 [1,3,13,12,10,11,7,9,0,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138817 : Forces 14 118 14 [1,3,0,12,10,11,7,9,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138818 : Forces 14 118 14 [1,3,0,12,10,11,7,9,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97627 : Forces 14 118 13 [1,3,0,12,10,11,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138817⟩, True.intro⟩, step138818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97628 : Forces 14 118 13 [1,3,0,0,10,11,7,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step97629 : Forces 14 118 13 [1,3,0,0,10,11,7,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56865 : Forces 14 118 12 [1,3,0,0,10,11,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97626⟩, step97627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97628⟩, True.intro⟩, step97629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56866 : Forces 14 118 12 [1,3,0,0,10,0,7,9,11,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56867 : Forces 14 118 12 [1,3,0,0,10,0,7,9,0,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30668 : Forces 14 118 11 [1,3,0,0,10,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56863⟩, step56864⟩, True.intro⟩, step56865⟩, True.intro⟩, True.intro⟩, step56866⟩, True.intro⟩, step56867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56868 : Forces 14 118 12 [1,3,0,0,0,10,7,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step97630 : Forces 14 118 13 [1,3,11,0,0,10,7,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97631 : Forces 14 118 13 [1,3,11,12,0,10,7,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step138819 : Forces 14 118 14 [1,3,11,0,12,10,7,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138820 : Forces 14 118 14 [1,3,11,13,12,10,7,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step138821 : Forces 14 118 14 [1,3,11,0,12,10,7,9,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step138822 : Forces 14 118 14 [1,3,11,0,12,10,7,9,0,5,13,6,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step97632 : Forces 14 118 13 [1,3,11,0,12,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138821⟩, True.intro⟩, step138822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97633 : Forces 14 118 13 [1,3,11,0,0,10,7,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97634 : Forces 14 118 13 [1,3,11,0,0,10,7,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56869 : Forces 14 118 12 [1,3,11,0,0,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97631⟩, step97632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97633⟩, True.intro⟩, step97634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97635 : Forces 14 118 13 [1,3,0,11,0,10,7,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97636 : Forces 14 118 13 [1,3,12,11,0,10,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138823 : Forces 14 118 14 [1,3,0,11,12,10,7,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138824 : Forces 14 118 14 [1,3,13,11,12,10,7,9,0,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138825 : Forces 14 118 14 [1,3,0,11,12,10,7,9,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step138826 : Forces 14 118 14 [1,3,0,11,12,10,7,9,0,5,13,6,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step97637 : Forces 14 118 13 [1,3,0,11,12,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138825⟩, True.intro⟩, step138826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97638 : Forces 14 118 13 [1,3,0,11,0,10,7,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97639 : Forces 14 118 13 [1,3,0,11,0,10,7,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56870 : Forces 14 118 12 [1,3,0,11,0,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97636⟩, True.intro⟩, step97637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97638⟩, True.intro⟩, step97639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97640 : Forces 14 118 13 [1,3,0,0,11,10,7,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97641 : Forces 14 118 13 [1,3,12,0,11,10,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138827 : Forces 14 118 14 [1,3,0,12,11,10,7,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138828 : Forces 14 118 14 [1,3,13,12,11,10,7,9,0,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138829 : Forces 14 118 14 [1,3,0,12,11,10,7,9,13,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step138830 : Forces 14 118 14 [1,3,0,12,11,10,7,9,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97642 : Forces 14 118 13 [1,3,0,12,11,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138829⟩, True.intro⟩, step138830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97643 : Forces 14 118 13 [1,3,0,0,11,10,7,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97644 : Forces 14 118 13 [1,3,0,0,11,10,7,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56871 : Forces 14 118 12 [1,3,0,0,11,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97641⟩, step97642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97643⟩, True.intro⟩, step97644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56872 : Forces 14 118 12 [1,3,0,0,0,10,7,9,11,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56873 : Forces 14 118 12 [1,3,0,0,0,10,7,9,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30669 : Forces 14 118 11 [1,3,0,0,0,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56869⟩, step56870⟩, step56871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56872⟩, True.intro⟩, step56873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30670 : Forces 14 118 11 [1,3,0,0,0,0,7,9,10,5,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step30671 : Forces 14 118 11 [1,3,0,0,0,0,7,9,0,5,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step16598 : Forces 14 118 10 [1,3,0,0,0,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30666⟩, step30667⟩, step30668⟩, step30669⟩, True.intro⟩, True.intro⟩, step30670⟩, True.intro⟩, step30671⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
