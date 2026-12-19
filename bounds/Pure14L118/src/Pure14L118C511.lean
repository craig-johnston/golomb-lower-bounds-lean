import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32890 : Forces 14 118 11 [1,3,0,9,0,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step32891 : Forces 14 118 11 [1,3,10,9,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0xcaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step62514 : Forces 14 118 12 [1,3,0,9,10,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step62515 : Forces 14 118 12 [1,3,11,9,10,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step62516 : Forces 14 118 12 [1,3,0,9,10,8,11,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step108441 : Forces 14 118 13 [1,3,0,9,10,8,0,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108442 : Forces 14 118 13 [1,3,12,9,10,8,0,11,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step147706 : Forces 14 118 14 [1,3,0,9,10,8,12,11,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147707 : Forces 14 118 14 [1,3,13,9,10,8,12,11,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147708 : Forces 14 118 14 [1,3,0,9,10,8,12,11,6,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step147709 : Forces 14 118 14 [1,3,0,9,10,8,12,11,6,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108443 : Forces 14 118 13 [1,3,0,9,10,8,12,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147708⟩, step147709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108444 : Forces 14 118 13 [1,3,0,9,10,8,0,11,6,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step108445 : Forces 14 118 13 [1,3,0,9,10,8,0,11,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62517 : Forces 14 118 12 [1,3,0,9,10,8,0,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108443⟩, True.intro⟩, True.intro⟩, step108444⟩, step108445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62518 : Forces 14 118 12 [1,3,0,9,10,8,0,0,6,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step62519 : Forces 14 118 12 [1,3,0,9,10,8,0,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32892 : Forces 14 118 11 [1,3,0,9,10,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62516⟩, step62517⟩, True.intro⟩, step62518⟩, step62519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62520 : Forces 14 118 12 [1,3,0,9,0,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step62521 : Forces 14 118 12 [1,3,11,9,0,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step108446 : Forces 14 118 13 [1,3,0,9,11,8,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108447 : Forces 14 118 13 [1,3,12,9,11,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step108448 : Forces 14 118 13 [1,3,0,9,11,8,10,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108449 : Forces 14 118 13 [1,3,0,9,11,8,10,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108450 : Forces 14 118 13 [1,3,0,9,11,8,10,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62522 : Forces 14 118 12 [1,3,0,9,11,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108448⟩, True.intro⟩, step108449⟩, step108450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108451 : Forces 14 118 13 [1,3,0,9,0,8,10,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108452 : Forces 14 118 13 [1,3,12,9,0,8,10,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step108453 : Forces 14 118 13 [1,3,0,9,12,8,10,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step108454 : Forces 14 118 13 [1,3,0,9,0,8,10,11,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108455 : Forces 14 118 13 [1,3,0,9,0,8,10,11,6,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62523 : Forces 14 118 12 [1,3,0,9,0,8,10,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108452⟩, True.intro⟩, step108453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108454⟩, step108455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108456 : Forces 14 118 13 [1,3,0,9,0,8,10,0,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step147710 : Forces 14 118 14 [1,3,12,9,0,8,10,0,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step147711 : Forces 14 118 14 [1,3,12,9,13,8,10,0,6,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step167027 : Forces 14 118 15 [1,3,12,9,0,8,10,13,6,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step167028 : Forces 14 118 15 [1,3,12,9,14,8,10,13,6,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step167029 : Forces 14 118 15 [1,3,12,9,0,8,10,13,6,11,14,5,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step147712 : Forces 14 118 14 [1,3,12,9,0,8,10,13,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step167027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147713 : Forces 14 118 14 [1,3,12,9,0,8,10,0,6,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step108457 : Forces 14 118 13 [1,3,12,9,0,8,10,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147711⟩, True.intro⟩, True.intro⟩, step147712⟩, True.intro⟩, True.intro⟩, step147713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147714 : Forces 14 118 14 [1,3,0,9,12,8,10,0,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step147715 : Forces 14 118 14 [1,3,13,9,12,8,10,0,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147716 : Forces 14 118 14 [1,3,0,9,12,8,10,13,6,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step147717 : Forces 14 118 14 [1,3,0,9,12,8,10,0,6,11,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108458 : Forces 14 118 13 [1,3,0,9,12,8,10,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147716⟩, True.intro⟩, True.intro⟩, step147717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108459 : Forces 14 118 13 [1,3,0,9,0,8,10,12,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108460 : Forces 14 118 13 [1,3,0,9,0,8,10,0,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62524 : Forces 14 118 12 [1,3,0,9,0,8,10,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108457⟩, True.intro⟩, step108458⟩, True.intro⟩, True.intro⟩, step108459⟩, True.intro⟩, True.intro⟩, step108460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62525 : Forces 14 118 12 [1,3,0,9,0,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32893 : Forces 14 118 11 [1,3,0,9,0,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62521⟩, True.intro⟩, step62522⟩, True.intro⟩, True.intro⟩, step62523⟩, True.intro⟩, step62524⟩, step62525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62526 : Forces 14 118 12 [1,3,0,9,0,8,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step62527 : Forces 14 118 12 [1,3,11,9,0,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step108461 : Forces 14 118 13 [1,3,0,9,11,8,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108462 : Forces 14 118 13 [1,3,12,9,11,8,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108463 : Forces 14 118 13 [1,3,0,9,11,8,12,10,6,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step108464 : Forces 14 118 13 [1,3,0,9,11,8,0,10,6,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step108465 : Forces 14 118 13 [1,3,0,9,11,8,0,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62528 : Forces 14 118 12 [1,3,0,9,11,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108463⟩, True.intro⟩, True.intro⟩, step108464⟩, step108465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108466 : Forces 14 118 13 [1,3,0,9,0,8,11,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108467 : Forces 14 118 13 [1,3,12,9,0,8,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108468 : Forces 14 118 13 [1,3,0,9,12,8,11,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147718 : Forces 14 118 14 [1,3,0,9,0,8,11,10,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147719 : Forces 14 118 14 [1,3,13,9,0,8,11,10,6,12,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147720 : Forces 14 118 14 [1,3,0,9,13,8,11,10,6,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147721 : Forces 14 118 14 [1,3,0,9,0,8,11,10,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108469 : Forces 14 118 13 [1,3,0,9,0,8,11,10,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147719⟩, True.intro⟩, step147720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108470 : Forces 14 118 13 [1,3,0,9,0,8,11,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62529 : Forces 14 118 12 [1,3,0,9,0,8,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108467⟩, True.intro⟩, step108468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108469⟩, step108470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108471 : Forces 14 118 13 [1,3,0,9,0,8,0,10,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108472 : Forces 14 118 13 [1,3,12,9,0,8,0,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108473 : Forces 14 118 13 [1,3,0,9,12,8,0,10,6,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147722 : Forces 14 118 14 [1,3,0,9,0,8,12,10,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147723 : Forces 14 118 14 [1,3,13,9,0,8,12,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147724 : Forces 14 118 14 [1,3,0,9,13,8,12,10,6,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step147725 : Forces 14 118 14 [1,3,0,9,0,8,12,10,6,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108474 : Forces 14 118 13 [1,3,0,9,0,8,12,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147723⟩, True.intro⟩, step147724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108475 : Forces 14 118 13 [1,3,0,9,0,8,0,10,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62530 : Forces 14 118 12 [1,3,0,9,0,8,0,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108472⟩, True.intro⟩, step108473⟩, True.intro⟩, step108474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62531 : Forces 14 118 12 [1,3,0,9,0,8,0,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32894 : Forces 14 118 11 [1,3,0,9,0,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62527⟩, True.intro⟩, step62528⟩, True.intro⟩, step62529⟩, True.intro⟩, True.intro⟩, step62530⟩, step62531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62532 : Forces 14 118 12 [1,3,0,9,0,8,0,0,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step108476 : Forces 14 118 13 [1,3,11,9,0,8,0,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step108477 : Forces 14 118 13 [1,3,11,9,12,8,0,0,6,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step108478 : Forces 14 118 13 [1,3,11,9,0,8,12,0,6,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step147726 : Forces 14 118 14 [1,3,11,9,0,8,0,12,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step147727 : Forces 14 118 14 [1,3,11,9,13,8,0,12,6,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step185613 : Forces 14 118 18 [1,3,11,9,0,8,13,12,6,10,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step185614 : Forces 14 118 18 [1,3,11,9,17,8,13,12,6,10,0,5,2] [] Required := by
  refine collision 0 5 6 10 41 ?_
  decide +kernel

theorem step185615 : Forces 14 118 18 [1,3,11,9,0,8,13,12,6,10,17,5,2] [] Required := by
  refine collision 0 4 10 13 24 ?_
  decide +kernel

theorem step182836 : Forces 14 118 17 [1,3,11,9,0,8,13,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step185613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177017 : Forces 14 118 16 [1,3,11,9,0,8,13,12,6,10,0,5,2] [] Required := by
  refine advance 8 10 ?_ step182836
  decide +kernel

theorem step167030 : Forces 14 118 15 [1,3,11,9,0,8,13,12,6,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177017
  decide +kernel

theorem step147728 : Forces 14 118 14 [1,3,11,9,0,8,13,12,6,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167030
  decide +kernel

theorem step147729 : Forces 14 118 14 [1,3,11,9,0,8,0,12,6,10,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step108479 : Forces 14 118 13 [1,3,11,9,0,8,0,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147727⟩, True.intro⟩, step147728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108480 : Forces 14 118 13 [1,3,11,9,0,8,0,0,6,10,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2ea9273111ca40c51852882942),(2,p 0x55320e61e3148),(2,p 0x13447398314a)] ?_
  decide +kernel

theorem step62533 : Forces 14 118 12 [1,3,11,9,0,8,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108477⟩, True.intro⟩, step108478⟩, step108479⟩, True.intro⟩, True.intro⟩, step108480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62534 : Forces 14 118 12 [1,3,0,9,11,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step108481 : Forces 14 118 13 [1,3,0,9,0,8,11,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108482 : Forces 14 118 13 [1,3,12,9,0,8,11,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step147730 : Forces 14 118 14 [1,3,0,9,12,8,11,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step147731 : Forces 14 118 14 [1,3,13,9,12,8,11,0,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147732 : Forces 14 118 14 [1,3,0,9,12,8,11,13,6,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step147733 : Forces 14 118 14 [1,3,0,9,12,8,11,0,6,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108483 : Forces 14 118 13 [1,3,0,9,12,8,11,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147732⟩, True.intro⟩, True.intro⟩, step147733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147734 : Forces 14 118 14 [1,3,0,9,0,8,11,12,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147735 : Forces 14 118 14 [1,3,13,9,0,8,11,12,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147736 : Forces 14 118 14 [1,3,0,9,13,8,11,12,6,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147737 : Forces 14 118 14 [1,3,0,9,0,8,11,12,6,10,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step108484 : Forces 14 118 13 [1,3,0,9,0,8,11,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147735⟩, True.intro⟩, step147736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108485 : Forces 14 118 13 [1,3,0,9,0,8,11,0,6,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62535 : Forces 14 118 12 [1,3,0,9,0,8,11,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108482⟩, True.intro⟩, step108483⟩, True.intro⟩, True.intro⟩, step108484⟩, True.intro⟩, True.intro⟩, step108485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108486 : Forces 14 118 13 [1,3,0,9,0,8,0,11,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108487 : Forces 14 118 13 [1,3,12,9,0,8,0,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108488 : Forces 14 118 13 [1,3,0,9,12,8,0,11,6,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147738 : Forces 14 118 14 [1,3,0,9,0,8,12,11,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147739 : Forces 14 118 14 [1,3,13,9,0,8,12,11,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147740 : Forces 14 118 14 [1,3,0,9,13,8,12,11,6,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147741 : Forces 14 118 14 [1,3,0,9,0,8,12,11,6,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108489 : Forces 14 118 13 [1,3,0,9,0,8,12,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147739⟩, True.intro⟩, step147740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108490 : Forces 14 118 13 [1,3,0,9,0,8,0,11,6,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62536 : Forces 14 118 12 [1,3,0,9,0,8,0,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108487⟩, True.intro⟩, step108488⟩, True.intro⟩, step108489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62537 : Forces 14 118 12 [1,3,0,9,0,8,0,0,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32895 : Forces 14 118 11 [1,3,0,9,0,8,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62533⟩, True.intro⟩, step62534⟩, True.intro⟩, step62535⟩, step62536⟩, True.intro⟩, True.intro⟩, step62537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62538 : Forces 14 118 12 [1,3,0,9,0,8,0,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step62539 : Forces 14 118 12 [1,3,11,9,0,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step108491 : Forces 14 118 13 [1,3,0,9,11,8,0,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step108492 : Forces 14 118 13 [1,3,12,9,11,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step108493 : Forces 14 118 13 [1,3,0,9,11,8,12,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step147742 : Forces 14 118 14 [1,3,0,9,11,8,0,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147743 : Forces 14 118 14 [1,3,13,9,11,8,0,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step167031 : Forces 14 118 15 [1,3,0,9,11,8,13,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167032 : Forces 14 118 15 [1,3,14,9,11,8,13,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step167033 : Forces 14 118 15 [1,3,0,9,11,8,13,12,6,14,10,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step147744 : Forces 14 118 14 [1,3,0,9,11,8,13,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step167031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147745 : Forces 14 118 14 [1,3,0,9,11,8,0,12,6,13,10,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step108494 : Forces 14 118 13 [1,3,0,9,11,8,0,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147744⟩, True.intro⟩, True.intro⟩, step147745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108495 : Forces 14 118 13 [1,3,0,9,11,8,0,0,6,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step62540 : Forces 14 118 12 [1,3,0,9,11,8,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108493⟩, step108494⟩, True.intro⟩, step108495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108496 : Forces 14 118 13 [1,3,0,9,0,8,11,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108497 : Forces 14 118 13 [1,3,12,9,0,8,11,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step147746 : Forces 14 118 14 [1,3,0,9,12,8,11,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147747 : Forces 14 118 14 [1,3,13,9,12,8,11,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step147748 : Forces 14 118 14 [1,3,0,9,12,8,11,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147749 : Forces 14 118 14 [1,3,0,9,12,8,11,0,6,13,10,5,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step108498 : Forces 14 118 13 [1,3,0,9,12,8,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147748⟩, True.intro⟩, step147749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147750 : Forces 14 118 14 [1,3,0,9,0,8,11,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147751 : Forces 14 118 14 [1,3,13,9,0,8,11,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step167034 : Forces 14 118 15 [1,3,0,9,13,8,11,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167035 : Forces 14 118 15 [1,3,14,9,13,8,11,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step167036 : Forces 14 118 15 [1,3,0,9,13,8,11,12,6,14,10,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step147752 : Forces 14 118 14 [1,3,0,9,13,8,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step167034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147753 : Forces 14 118 14 [1,3,0,9,0,8,11,12,6,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step108499 : Forces 14 118 13 [1,3,0,9,0,8,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147751⟩, True.intro⟩, step147752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108500 : Forces 14 118 13 [1,3,0,9,0,8,11,0,6,12,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62541 : Forces 14 118 12 [1,3,0,9,0,8,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108497⟩, True.intro⟩, step108498⟩, True.intro⟩, True.intro⟩, step108499⟩, True.intro⟩, step108500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62542 : Forces 14 118 12 [1,3,0,9,0,8,0,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step62543 : Forces 14 118 12 [1,3,0,9,0,8,0,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step32896 : Forces 14 118 11 [1,3,0,9,0,8,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step62538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62539⟩, True.intro⟩, step62540⟩, True.intro⟩, step62541⟩, step62542⟩, True.intro⟩, step62543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17554 : Forces 14 118 10 [1,3,0,9,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32891⟩, True.intro⟩, step32892⟩, True.intro⟩, step32893⟩, step32894⟩, True.intro⟩, step32895⟩, step32896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32897 : Forces 14 118 11 [1,3,0,0,9,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step62544 : Forces 14 118 12 [1,3,10,0,9,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step62545 : Forces 14 118 12 [1,3,10,11,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step108501 : Forces 14 118 13 [1,3,10,0,9,8,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108502 : Forces 14 118 13 [1,3,10,12,9,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step108503 : Forces 14 118 13 [1,3,10,0,9,8,11,12,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step108504 : Forces 14 118 13 [1,3,10,0,9,8,11,0,6,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step108505 : Forces 14 118 13 [1,3,10,0,9,8,11,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62546 : Forces 14 118 12 [1,3,10,0,9,8,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108503⟩, True.intro⟩, step108504⟩, step108505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62547 : Forces 14 118 12 [1,3,10,0,9,8,0,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step62548 : Forces 14 118 12 [1,3,10,0,9,8,0,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step62549 : Forces 14 118 12 [1,3,10,0,9,8,0,0,6,0,11,5,2] [] Required := by
  refine priced 8 [(1,p 0x2e52924cf1ce6162106),(1,p 0x2a52924cf1ce6162106),(1,p 0xa94a4933c73982108),(1,p 0x14a5113c73982108)] ?_
  decide +kernel

theorem step32898 : Forces 14 118 11 [1,3,10,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62545⟩, True.intro⟩, True.intro⟩, step62546⟩, step62547⟩, True.intro⟩, step62548⟩, step62549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62550 : Forces 14 118 12 [1,3,0,10,9,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step62551 : Forces 14 118 12 [1,3,11,10,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step62552 : Forces 14 118 12 [1,3,0,10,9,8,11,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step62553 : Forces 14 118 12 [1,3,0,10,9,8,0,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step62554 : Forces 14 118 12 [1,3,0,10,9,8,0,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step108506 : Forces 14 118 13 [1,3,0,10,9,8,0,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step108507 : Forces 14 118 13 [1,3,12,10,9,8,0,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147754 : Forces 14 118 14 [1,3,0,10,9,8,12,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147755 : Forces 14 118 14 [1,3,13,10,9,8,12,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147756 : Forces 14 118 14 [1,3,0,10,9,8,12,13,6,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147757 : Forces 14 118 14 [1,3,0,10,9,8,12,0,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step108508 : Forces 14 118 13 [1,3,0,10,9,8,12,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147756⟩, True.intro⟩, step147757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108509 : Forces 14 118 13 [1,3,0,10,9,8,0,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step108510 : Forces 14 118 13 [1,3,0,10,9,8,0,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62555 : Forces 14 118 12 [1,3,0,10,9,8,0,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108508⟩, step108509⟩, True.intro⟩, step108510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32899 : Forces 14 118 11 [1,3,0,10,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62552⟩, step62553⟩, True.intro⟩, step62554⟩, step62555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62556 : Forces 14 118 12 [1,3,0,0,9,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step108511 : Forces 14 118 13 [1,3,11,0,9,8,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108512 : Forces 14 118 13 [1,3,11,12,9,8,10,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step108513 : Forces 14 118 13 [1,3,11,0,9,8,10,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108514 : Forces 14 118 13 [1,3,11,0,9,8,10,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108515 : Forces 14 118 13 [1,3,11,0,9,8,10,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62557 : Forces 14 118 12 [1,3,11,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108513⟩, True.intro⟩, step108514⟩, step108515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108516 : Forces 14 118 13 [1,3,0,11,9,8,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108517 : Forces 14 118 13 [1,3,12,11,9,8,10,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step108518 : Forces 14 118 13 [1,3,0,11,9,8,10,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108519 : Forces 14 118 13 [1,3,0,11,9,8,10,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108520 : Forces 14 118 13 [1,3,0,11,9,8,10,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62558 : Forces 14 118 12 [1,3,0,11,9,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108518⟩, True.intro⟩, step108519⟩, step108520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62559 : Forces 14 118 12 [1,3,0,0,9,8,10,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step62560 : Forces 14 118 12 [1,3,0,0,9,8,10,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step62561 : Forces 14 118 12 [1,3,0,0,9,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32900 : Forces 14 118 11 [1,3,0,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62557⟩, step62558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62559⟩, True.intro⟩, step62560⟩, step62561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62562 : Forces 14 118 12 [1,3,0,0,9,8,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step108521 : Forces 14 118 13 [1,3,11,0,9,8,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step108522 : Forces 14 118 13 [1,3,11,12,9,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step147758 : Forces 14 118 14 [1,3,11,0,9,8,12,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step147759 : Forces 14 118 14 [1,3,11,13,9,8,12,10,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step147760 : Forces 14 118 14 [1,3,11,0,9,8,12,10,6,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step147761 : Forces 14 118 14 [1,3,11,0,9,8,12,10,6,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108523 : Forces 14 118 13 [1,3,11,0,9,8,12,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147760⟩, step147761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108524 : Forces 14 118 13 [1,3,11,0,9,8,0,10,6,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step108525 : Forces 14 118 13 [1,3,11,0,9,8,0,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62563 : Forces 14 118 12 [1,3,11,0,9,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108522⟩, True.intro⟩, True.intro⟩, step108523⟩, True.intro⟩, True.intro⟩, step108524⟩, step108525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108526 : Forces 14 118 13 [1,3,0,11,9,8,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108527 : Forces 14 118 13 [1,3,12,11,9,8,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108528 : Forces 14 118 13 [1,3,0,11,9,8,12,10,6,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step108529 : Forces 14 118 13 [1,3,0,11,9,8,0,10,6,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step108530 : Forces 14 118 13 [1,3,0,11,9,8,0,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62564 : Forces 14 118 12 [1,3,0,11,9,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108528⟩, True.intro⟩, True.intro⟩, step108529⟩, step108530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108531 : Forces 14 118 13 [1,3,0,0,9,8,11,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step108532 : Forces 14 118 13 [1,3,12,0,9,8,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108533 : Forces 14 118 13 [1,3,0,12,9,8,11,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step108534 : Forces 14 118 13 [1,3,0,0,9,8,11,10,6,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step108535 : Forces 14 118 13 [1,3,0,0,9,8,11,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62565 : Forces 14 118 12 [1,3,0,0,9,8,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108532⟩, step108533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108534⟩, step108535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62566 : Forces 14 118 12 [1,3,0,0,9,8,0,10,6,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step62567 : Forces 14 118 12 [1,3,0,0,9,8,0,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32901 : Forces 14 118 11 [1,3,0,0,9,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62563⟩, step62564⟩, True.intro⟩, True.intro⟩, step62565⟩, True.intro⟩, True.intro⟩, step62566⟩, step62567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62568 : Forces 14 118 12 [1,3,0,0,9,8,0,0,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step108536 : Forces 14 118 13 [1,3,11,0,9,8,0,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step108537 : Forces 14 118 13 [1,3,11,12,9,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step147762 : Forces 14 118 14 [1,3,11,0,9,8,12,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step147763 : Forces 14 118 14 [1,3,11,13,9,8,12,0,6,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step147764 : Forces 14 118 14 [1,3,11,0,9,8,12,13,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step147765 : Forces 14 118 14 [1,3,11,0,9,8,12,0,6,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108538 : Forces 14 118 13 [1,3,11,0,9,8,12,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147764⟩, True.intro⟩, True.intro⟩, step147765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108539 : Forces 14 118 13 [1,3,11,0,9,8,0,12,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step108540 : Forces 14 118 13 [1,3,11,0,9,8,0,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62569 : Forces 14 118 12 [1,3,11,0,9,8,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108537⟩, True.intro⟩, True.intro⟩, step108538⟩, step108539⟩, True.intro⟩, True.intro⟩, step108540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62570 : Forces 14 118 12 [1,3,0,11,9,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step108541 : Forces 14 118 13 [1,3,0,0,9,8,11,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108542 : Forces 14 118 13 [1,3,12,0,9,8,11,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step147766 : Forces 14 118 14 [1,3,0,12,9,8,11,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step147767 : Forces 14 118 14 [1,3,13,12,9,8,11,0,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147768 : Forces 14 118 14 [1,3,0,12,9,8,11,13,6,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step147769 : Forces 14 118 14 [1,3,0,12,9,8,11,0,6,10,13,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step108543 : Forces 14 118 13 [1,3,0,12,9,8,11,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147768⟩, True.intro⟩, True.intro⟩, step147769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108544 : Forces 14 118 13 [1,3,0,0,9,8,11,12,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step108545 : Forces 14 118 13 [1,3,0,0,9,8,11,0,6,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62571 : Forces 14 118 12 [1,3,0,0,9,8,11,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108542⟩, step108543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108544⟩, True.intro⟩, True.intro⟩, step108545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62572 : Forces 14 118 12 [1,3,0,0,9,8,0,11,6,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step62573 : Forces 14 118 12 [1,3,0,0,9,8,0,0,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32902 : Forces 14 118 11 [1,3,0,0,9,8,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62569⟩, step62570⟩, True.intro⟩, True.intro⟩, step62571⟩, step62572⟩, True.intro⟩, True.intro⟩, step62573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32903 : Forces 14 118 11 [1,3,0,0,9,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step17555 : Forces 14 118 10 [1,3,0,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32898⟩, step32899⟩, True.intro⟩, True.intro⟩, step32900⟩, step32901⟩, True.intro⟩, step32902⟩, step32903⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
