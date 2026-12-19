import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38639 : Forces 14 118 11 [1,6,0,0,0,4,9,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step73485 : Forces 14 118 12 [1,6,10,0,0,4,9,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step120707 : Forces 14 118 13 [1,6,10,11,0,4,9,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step120708 : Forces 14 118 13 [1,6,10,11,12,4,9,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120709 : Forces 14 118 13 [1,6,10,11,0,4,9,12,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step170535 : Forces 14 118 15 [1,6,10,11,0,4,9,0,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170536 : Forces 14 118 15 [1,6,10,11,14,4,9,0,12,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step170537 : Forces 14 118 15 [1,6,10,11,0,4,9,14,12,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step170538 : Forces 14 118 15 [1,6,10,11,0,4,9,0,12,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154469 : Forces 14 118 14 [1,6,10,11,0,4,9,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step170535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170536⟩, True.intro⟩, True.intro⟩, step170537⟩, True.intro⟩, True.intro⟩, step170538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120710 : Forces 14 118 13 [1,6,10,11,0,4,9,0,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154469
  decide +kernel

theorem step120711 : Forces 14 118 13 [1,6,10,11,0,4,9,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73486 : Forces 14 118 12 [1,6,10,11,0,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120708⟩, True.intro⟩, True.intro⟩, step120709⟩, step120710⟩, True.intro⟩, step120711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120712 : Forces 14 118 13 [1,6,10,0,11,4,9,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step120713 : Forces 14 118 13 [1,6,10,12,11,4,9,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step170539 : Forces 14 118 15 [1,6,10,0,11,4,9,12,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170540 : Forces 14 118 15 [1,6,10,14,11,4,9,12,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step186657 : Forces 14 118 19 [1,6,10,0,11,4,9,12,14,8,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186658 : Forces 14 118 19 [1,6,10,18,11,4,9,12,14,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step186659 : Forces 14 118 19 [1,6,10,0,11,4,9,12,14,8,18,3,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step186046 : Forces 14 118 18 [1,6,10,0,11,4,9,12,14,8,0,3,2] [] Required := by
  refine splitGap ?_ step186657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184060 : Forces 14 118 17 [1,6,10,0,11,4,9,12,14,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step186046
  decide +kernel

theorem step179099 : Forces 14 118 16 [1,6,10,0,11,4,9,12,14,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step184060
  decide +kernel

theorem step170541 : Forces 14 118 15 [1,6,10,0,11,4,9,12,14,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179099
  decide +kernel

theorem step170542 : Forces 14 118 15 [1,6,10,0,11,4,9,12,0,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154470 : Forces 14 118 14 [1,6,10,0,11,4,9,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step170539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170541⟩, True.intro⟩, step170542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120714 : Forces 14 118 13 [1,6,10,0,11,4,9,12,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154470
  decide +kernel

theorem step170543 : Forces 14 118 15 [1,6,10,0,11,4,9,0,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170544 : Forces 14 118 15 [1,6,10,14,11,4,9,0,12,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step186660 : Forces 14 118 19 [1,6,10,0,11,4,9,14,12,8,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186661 : Forces 14 118 19 [1,6,10,18,11,4,9,14,12,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step186662 : Forces 14 118 19 [1,6,10,0,11,4,9,14,12,8,18,3,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step186047 : Forces 14 118 18 [1,6,10,0,11,4,9,14,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step186660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184061 : Forces 14 118 17 [1,6,10,0,11,4,9,14,12,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step186047
  decide +kernel

theorem step179100 : Forces 14 118 16 [1,6,10,0,11,4,9,14,12,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step184061
  decide +kernel

theorem step170545 : Forces 14 118 15 [1,6,10,0,11,4,9,14,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179100
  decide +kernel

theorem step170546 : Forces 14 118 15 [1,6,10,0,11,4,9,0,12,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154471 : Forces 14 118 14 [1,6,10,0,11,4,9,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step170543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170545⟩, True.intro⟩, True.intro⟩, step170546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120715 : Forces 14 118 13 [1,6,10,0,11,4,9,0,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154471
  decide +kernel

theorem step120716 : Forces 14 118 13 [1,6,10,0,11,4,9,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73487 : Forces 14 118 12 [1,6,10,0,11,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120714⟩, step120715⟩, True.intro⟩, step120716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120717 : Forces 14 118 13 [1,6,10,0,0,4,9,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step170547 : Forces 14 118 15 [1,6,10,12,0,4,9,11,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step170548 : Forces 14 118 15 [1,6,10,12,14,4,9,11,0,8,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x6cd5a8d96940a49c524c),(1072,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step170549 : Forces 14 118 15 [1,6,10,12,0,4,9,11,14,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step170550 : Forces 14 118 15 [1,6,10,12,0,4,9,11,0,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154472 : Forces 14 118 14 [1,6,10,12,0,4,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step170547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170549⟩, True.intro⟩, step170550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120718 : Forces 14 118 13 [1,6,10,12,0,4,9,11,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154472
  decide +kernel

theorem step120719 : Forces 14 118 13 [1,6,10,0,12,4,9,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120720 : Forces 14 118 13 [1,6,10,0,0,4,9,11,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120721 : Forces 14 118 13 [1,6,10,0,0,4,9,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73488 : Forces 14 118 12 [1,6,10,0,0,4,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120718⟩, step120719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120720⟩, True.intro⟩, step120721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120722 : Forces 14 118 13 [1,6,10,0,0,4,9,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170551 : Forces 14 118 15 [1,6,10,12,0,4,9,0,11,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170552 : Forces 14 118 15 [1,6,10,12,14,4,9,0,11,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step179101 : Forces 14 118 16 [1,6,10,12,0,4,9,14,11,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step179102 : Forces 14 118 16 [1,6,10,12,15,4,9,14,11,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step179103 : Forces 14 118 16 [1,6,10,12,0,4,9,14,11,8,15,3,2] [] Required := by
  refine collision 1 4 9 13 28 ?_
  decide +kernel

theorem step170553 : Forces 14 118 15 [1,6,10,12,0,4,9,14,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step179101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170554 : Forces 14 118 15 [1,6,10,12,0,4,9,0,11,8,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154473 : Forces 14 118 14 [1,6,10,12,0,4,9,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step170551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170552⟩, True.intro⟩, True.intro⟩, step170553⟩, True.intro⟩, True.intro⟩, step170554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120723 : Forces 14 118 13 [1,6,10,12,0,4,9,0,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154473
  decide +kernel

theorem step120724 : Forces 14 118 13 [1,6,10,0,12,4,9,0,11,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step170555 : Forces 14 118 15 [1,6,10,0,0,4,9,12,11,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step170556 : Forces 14 118 15 [1,6,10,14,0,4,9,12,11,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step179104 : Forces 14 118 16 [1,6,10,0,14,4,9,12,11,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179105 : Forces 14 118 16 [1,6,10,15,14,4,9,12,11,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step179106 : Forces 14 118 16 [1,6,10,0,14,4,9,12,11,8,15,3,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step170557 : Forces 14 118 15 [1,6,10,0,14,4,9,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step179104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170558 : Forces 14 118 15 [1,6,10,0,0,4,9,12,11,8,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154474 : Forces 14 118 14 [1,6,10,0,0,4,9,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step170555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170556⟩, step170557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120725 : Forces 14 118 13 [1,6,10,0,0,4,9,12,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154474
  decide +kernel

theorem step120726 : Forces 14 118 13 [1,6,10,0,0,4,9,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73489 : Forces 14 118 12 [1,6,10,0,0,4,9,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120723⟩, step120724⟩, True.intro⟩, True.intro⟩, step120725⟩, True.intro⟩, True.intro⟩, step120726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73490 : Forces 14 118 12 [1,6,10,0,0,4,9,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38640 : Forces 14 118 11 [1,6,10,0,0,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73486⟩, step73487⟩, True.intro⟩, True.intro⟩, step73488⟩, step73489⟩, True.intro⟩, step73490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73491 : Forces 14 118 12 [1,6,0,10,0,4,9,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120727 : Forces 14 118 13 [1,6,11,10,0,4,9,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step120728 : Forces 14 118 13 [1,6,11,10,12,4,9,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step120729 : Forces 14 118 13 [1,6,11,10,0,4,9,12,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step170559 : Forces 14 118 15 [1,6,11,10,0,4,9,0,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170560 : Forces 14 118 15 [1,6,11,10,14,4,9,0,12,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step170561 : Forces 14 118 15 [1,6,11,10,0,4,9,14,12,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step170562 : Forces 14 118 15 [1,6,11,10,0,4,9,0,12,8,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154475 : Forces 14 118 14 [1,6,11,10,0,4,9,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step170559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170560⟩, True.intro⟩, True.intro⟩, step170561⟩, True.intro⟩, True.intro⟩, step170562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120730 : Forces 14 118 13 [1,6,11,10,0,4,9,0,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154475
  decide +kernel

theorem step120731 : Forces 14 118 13 [1,6,11,10,0,4,9,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73492 : Forces 14 118 12 [1,6,11,10,0,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120728⟩, True.intro⟩, True.intro⟩, step120729⟩, step120730⟩, True.intro⟩, step120731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73493 : Forces 14 118 12 [1,6,0,10,11,4,9,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step120732 : Forces 14 118 13 [1,6,0,10,0,4,9,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step120733 : Forces 14 118 13 [1,6,12,10,0,4,9,11,0,8,0,3,2] [] Required := by
  refine priced 5001 [(111,p 0x1b356a365250292714931120a40e51862883142),(667,p 0x1b356a2a525025271e3148),(444,p 0x4a52)] ?_
  decide +kernel

theorem step120734 : Forces 14 118 13 [1,6,0,10,12,4,9,11,0,8,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0xd9ab51b352814938a4984a4a3c618830c2),(271,p 0x6cd5a8b94940949c4a4c24418820c2),(810,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step120735 : Forces 14 118 13 [1,6,0,10,0,4,9,11,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120736 : Forces 14 118 13 [1,6,0,10,0,4,9,11,0,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step73494 : Forces 14 118 12 [1,6,0,10,0,4,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120733⟩, True.intro⟩, step120734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120735⟩, True.intro⟩, step120736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120737 : Forces 14 118 13 [1,6,0,10,0,4,9,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120738 : Forces 14 118 13 [1,6,12,10,0,4,9,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120739 : Forces 14 118 13 [1,6,0,10,12,4,9,0,11,8,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step170563 : Forces 14 118 15 [1,6,0,10,0,4,9,12,11,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step170564 : Forces 14 118 15 [1,6,14,10,0,4,9,12,11,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step170565 : Forces 14 118 15 [1,6,0,10,14,4,9,12,11,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step170566 : Forces 14 118 15 [1,6,0,10,0,4,9,12,11,8,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154476 : Forces 14 118 14 [1,6,0,10,0,4,9,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step170563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170564⟩, True.intro⟩, step170565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120740 : Forces 14 118 13 [1,6,0,10,0,4,9,12,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154476
  decide +kernel

theorem step120741 : Forces 14 118 13 [1,6,0,10,0,4,9,0,11,8,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step73495 : Forces 14 118 12 [1,6,0,10,0,4,9,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120738⟩, True.intro⟩, step120739⟩, True.intro⟩, True.intro⟩, step120740⟩, True.intro⟩, True.intro⟩, step120741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73496 : Forces 14 118 12 [1,6,0,10,0,4,9,0,0,8,11,3,2] [] Required := by
  refine priced 10002 [(208,p 0xdaa520e250622394824418820c2),(625,p 0xcaa4a0e21061e394824418820c2),(209,p 0xaaa4a0e21061e314824418820c2),(625,p 0xaa6420e21061e314824418820c2),(625,p 0x4c8420294a)] ?_
  decide +kernel

theorem step38641 : Forces 14 118 11 [1,6,0,10,0,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73492⟩, True.intro⟩, step73493⟩, True.intro⟩, True.intro⟩, step73494⟩, step73495⟩, True.intro⟩, step73496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73497 : Forces 14 118 12 [1,6,0,0,10,4,9,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step120742 : Forces 14 118 13 [1,6,11,0,10,4,9,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step120743 : Forces 14 118 13 [1,6,11,12,10,4,9,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step179107 : Forces 14 118 16 [1,6,11,0,10,4,9,12,0,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179108 : Forces 14 118 16 [1,6,11,15,10,4,9,12,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step179109 : Forces 14 118 16 [1,6,11,0,10,4,9,12,15,8,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step179110 : Forces 14 118 16 [1,6,11,0,10,4,9,12,0,8,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step170567 : Forces 14 118 15 [1,6,11,0,10,4,9,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step179107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179109⟩, True.intro⟩, step179110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154477 : Forces 14 118 14 [1,6,11,0,10,4,9,12,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170567
  decide +kernel

theorem step120744 : Forces 14 118 13 [1,6,11,0,10,4,9,12,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154477
  decide +kernel

theorem step179111 : Forces 14 118 16 [1,6,11,0,10,4,9,0,12,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step179112 : Forces 14 118 16 [1,6,11,15,10,4,9,0,12,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step184062 : Forces 14 118 17 [1,6,11,0,10,4,9,15,12,8,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184063 : Forces 14 118 17 [1,6,11,16,10,4,9,15,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 27 ?_
  decide +kernel

theorem step184064 : Forces 14 118 17 [1,6,11,0,10,4,9,15,12,8,16,3,2] [] Required := by
  refine collision 7 9 9 12 27 ?_
  decide +kernel

theorem step179113 : Forces 14 118 16 [1,6,11,0,10,4,9,15,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step184062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179114 : Forces 14 118 16 [1,6,11,0,10,4,9,0,12,8,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170568 : Forces 14 118 15 [1,6,11,0,10,4,9,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step179111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179113⟩, True.intro⟩, True.intro⟩, step179114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154478 : Forces 14 118 14 [1,6,11,0,10,4,9,0,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170568
  decide +kernel

theorem step120745 : Forces 14 118 13 [1,6,11,0,10,4,9,0,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154478
  decide +kernel

theorem step120746 : Forces 14 118 13 [1,6,11,0,10,4,9,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73498 : Forces 14 118 12 [1,6,11,0,10,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120744⟩, step120745⟩, True.intro⟩, step120746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73499 : Forces 14 118 12 [1,6,0,11,10,4,9,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step120747 : Forces 14 118 13 [1,6,0,0,10,4,9,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step179115 : Forces 14 118 16 [1,6,12,0,10,4,9,11,0,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179116 : Forces 14 118 16 [1,6,12,15,10,4,9,11,0,8,0,3,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step179117 : Forces 14 118 16 [1,6,12,0,10,4,9,11,15,8,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step179118 : Forces 14 118 16 [1,6,12,0,10,4,9,11,0,8,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170569 : Forces 14 118 15 [1,6,12,0,10,4,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step179115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179117⟩, True.intro⟩, step179118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154479 : Forces 14 118 14 [1,6,12,0,10,4,9,11,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170569
  decide +kernel

theorem step120748 : Forces 14 118 13 [1,6,12,0,10,4,9,11,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154479
  decide +kernel

theorem step120749 : Forces 14 118 13 [1,6,0,12,10,4,9,11,0,8,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0xd9ab51b352814938a4984a4a3c618830c2),(271,p 0x6cd5a8b94940949c4a4c24418820c2),(810,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step120750 : Forces 14 118 13 [1,6,0,0,10,4,9,11,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120751 : Forces 14 118 13 [1,6,0,0,10,4,9,11,0,8,12,3,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step73500 : Forces 14 118 12 [1,6,0,0,10,4,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120748⟩, step120749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120750⟩, True.intro⟩, step120751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120752 : Forces 14 118 13 [1,6,0,0,10,4,9,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step120753 : Forces 14 118 13 [1,6,12,0,10,4,9,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120754 : Forces 14 118 13 [1,6,0,12,10,4,9,0,11,8,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120755 : Forces 14 118 13 [1,6,0,0,10,4,9,12,11,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step120756 : Forces 14 118 13 [1,6,0,0,10,4,9,0,11,8,12,3,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step73501 : Forces 14 118 12 [1,6,0,0,10,4,9,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120753⟩, step120754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120755⟩, True.intro⟩, True.intro⟩, step120756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73502 : Forces 14 118 12 [1,6,0,0,10,4,9,0,0,8,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38642 : Forces 14 118 11 [1,6,0,0,10,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73498⟩, step73499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73500⟩, step73501⟩, True.intro⟩, step73502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73503 : Forces 14 118 12 [1,6,0,0,0,4,9,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step120757 : Forces 14 118 13 [1,6,11,0,0,4,9,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step120758 : Forces 14 118 13 [1,6,11,12,0,4,9,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step170570 : Forces 14 118 15 [1,6,11,0,12,4,9,10,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170571 : Forces 14 118 15 [1,6,11,14,12,4,9,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step179119 : Forces 14 118 16 [1,6,11,0,12,4,9,10,14,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179120 : Forces 14 118 16 [1,6,11,15,12,4,9,10,14,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step179121 : Forces 14 118 16 [1,6,11,0,12,4,9,10,14,8,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step170572 : Forces 14 118 15 [1,6,11,0,12,4,9,10,14,8,0,3,2] [] Required := by
  refine splitGap ?_ step179119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170573 : Forces 14 118 15 [1,6,11,0,12,4,9,10,0,8,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step154480 : Forces 14 118 14 [1,6,11,0,12,4,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step170570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170572⟩, True.intro⟩, step170573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120759 : Forces 14 118 13 [1,6,11,0,12,4,9,10,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154480
  decide +kernel

theorem step170574 : Forces 14 118 15 [1,6,11,0,0,4,9,10,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step170575 : Forces 14 118 15 [1,6,11,14,0,4,9,10,12,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step170576 : Forces 14 118 15 [1,6,11,0,14,4,9,10,12,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step170577 : Forces 14 118 15 [1,6,11,0,0,4,9,10,12,8,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step154481 : Forces 14 118 14 [1,6,11,0,0,4,9,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step170574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170575⟩, step170576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120760 : Forces 14 118 13 [1,6,11,0,0,4,9,10,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154481
  decide +kernel

theorem step120761 : Forces 14 118 13 [1,6,11,0,0,4,9,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73504 : Forces 14 118 12 [1,6,11,0,0,4,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120758⟩, step120759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120760⟩, True.intro⟩, step120761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120762 : Forces 14 118 13 [1,6,0,11,0,4,9,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step120763 : Forces 14 118 13 [1,6,12,11,0,4,9,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step120764 : Forces 14 118 13 [1,6,0,11,12,4,9,10,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step120765 : Forces 14 118 13 [1,6,0,11,0,4,9,10,12,8,0,3,2] [] Required := by
  refine priced 10001 [(267,p 0x6cd5a86ad235682641483c618830c2),(133,p 0x366ad435692239482c418820c2),(933,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120766 : Forces 14 118 13 [1,6,0,11,0,4,9,10,0,8,12,3,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step73505 : Forces 14 118 12 [1,6,0,11,0,4,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120763⟩, True.intro⟩, step120764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120765⟩, True.intro⟩, step120766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120767 : Forces 14 118 13 [1,6,0,0,11,4,9,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step120768 : Forces 14 118 13 [1,6,12,0,11,4,9,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step120769 : Forces 14 118 13 [1,6,0,12,11,4,9,10,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step120770 : Forces 14 118 13 [1,6,0,0,11,4,9,10,12,8,0,3,2] [] Required := by
  refine priced 10004 [(492,p 0x366ad435691ab4113c618830c2),(656,p 0xd9ab50d24318818c2),(163,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step120771 : Forces 14 118 13 [1,6,0,0,11,4,9,10,0,8,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73506 : Forces 14 118 12 [1,6,0,0,11,4,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120768⟩, step120769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120770⟩, True.intro⟩, step120771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73507 : Forces 14 118 12 [1,6,0,0,0,4,9,10,11,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step73508 : Forces 14 118 12 [1,6,0,0,0,4,9,10,0,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step38643 : Forces 14 118 11 [1,6,0,0,0,4,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73504⟩, step73505⟩, step73506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73507⟩, True.intro⟩, step73508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73509 : Forces 14 118 12 [1,6,0,0,0,4,9,0,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step73510 : Forces 14 118 12 [1,6,11,0,0,4,9,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step120772 : Forces 14 118 13 [1,6,0,11,0,4,9,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120773 : Forces 14 118 13 [1,6,12,11,0,4,9,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120774 : Forces 14 118 13 [1,6,0,11,12,4,9,0,10,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step120775 : Forces 14 118 13 [1,6,0,11,0,4,9,12,10,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step120776 : Forces 14 118 13 [1,6,0,11,0,4,9,0,10,8,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step73511 : Forces 14 118 12 [1,6,0,11,0,4,9,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step120772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120773⟩, True.intro⟩, step120774⟩, True.intro⟩, True.intro⟩, step120775⟩, True.intro⟩, True.intro⟩, step120776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120777 : Forces 14 118 13 [1,6,0,0,11,4,9,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step120778 : Forces 14 118 13 [1,6,12,0,11,4,9,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120779 : Forces 14 118 13 [1,6,0,12,11,4,9,0,10,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step120780 : Forces 14 118 13 [1,6,0,0,11,4,9,12,10,8,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x366ad4356916b40f34518828c2),(217,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step120781 : Forces 14 118 13 [1,6,0,0,11,4,9,0,10,8,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73512 : Forces 14 118 12 [1,6,0,0,11,4,9,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step120777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120778⟩, step120779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120780⟩, True.intro⟩, True.intro⟩, step120781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73513 : Forces 14 118 12 [1,6,0,0,0,4,9,11,10,8,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x6cd5a86ad24cf34518828c2),(833,p 0x6cd5a86ad244f2c418820c2),(278,p 0x1218c6)] ?_
  decide +kernel

theorem step73514 : Forces 14 118 12 [1,6,0,0,0,4,9,0,10,8,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step38644 : Forces 14 118 11 [1,6,0,0,0,4,9,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step73509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73510⟩, step73511⟩, step73512⟩, True.intro⟩, True.intro⟩, step73513⟩, True.intro⟩, True.intro⟩, step73514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38645 : Forces 14 118 11 [1,6,0,0,0,4,9,0,0,8,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step20749 : Forces 14 118 10 [1,6,0,0,0,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step38639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38640⟩, step38641⟩, step38642⟩, True.intro⟩, True.intro⟩, step38643⟩, step38644⟩, True.intro⟩, step38645⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
