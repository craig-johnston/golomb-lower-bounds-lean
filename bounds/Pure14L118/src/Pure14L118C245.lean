import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7219 : Forces 14 118 9 [1,3,0,6,0,0,5,0,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step7220 : Forces 14 118 9 [1,3,8,6,0,0,5,0,0,0,0,7,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6daa520e4d11ca40a51852882942),(715,p 0x1b6554c941c89e2948)] ?_
  decide +kernel

theorem step7221 : Forces 14 118 9 [1,3,0,6,8,0,5,0,0,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xdb6caa520e4c831439882c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step7222 : Forces 14 118 9 [1,3,0,6,0,8,5,0,0,0,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step28405 : Forces 14 118 11 [1,3,0,6,0,0,5,8,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step28406 : Forces 14 118 11 [1,3,10,6,0,0,5,8,0,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step28407 : Forces 14 118 11 [1,3,0,6,10,0,5,8,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(556,p 0x6db5ca4a0524e4c831439882c518828c2),(185,p 0x6db5ca4a0524e44731439882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28408 : Forces 14 118 11 [1,3,0,6,0,10,5,8,0,0,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25261e394824418820c2)] ?_
  decide +kernel

theorem step52485 : Forces 14 118 12 [1,3,0,6,0,0,5,8,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step52486 : Forces 14 118 12 [1,3,11,6,0,0,5,8,10,0,0,7,2] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa48a520528e4d11ca40a51852882942),(715,p 0x1b64a52489e2948)] ?_
  decide +kernel

theorem step52487 : Forces 14 118 12 [1,3,0,6,11,0,5,8,10,0,0,7,2] [] Required := by
  refine priced 10003 [(513,p 0x36d9aa48b520528e4c831441882c518828c2),(513,p 0x36d96a48a520528e4c831439882c518828c2),(128,p 0x1b54a524398c24418820c2)] ?_
  decide +kernel

theorem step52488 : Forces 14 118 12 [1,3,0,6,0,11,5,8,10,0,0,7,2] [] Required := by
  refine priced 9998 [(1111,p 0x1b6cb524529029472239482c418820c2),(370,p 0x6d729491a294824418820c2)] ?_
  decide +kernel

theorem step52489 : Forces 14 118 12 [1,3,0,6,0,0,5,8,10,11,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a1ab48b5a0aa241482c518828c2),(293,p 0x1b356a1ab48b5a09a239482c518828c2),(58,p 0xd9ab50b5a49a239482c518828c2),(351,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step52490 : Forces 14 118 12 [1,3,0,6,0,0,5,8,10,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step28409 : Forces 14 118 11 [1,3,0,6,0,0,5,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step52485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52486⟩, True.intro⟩, step52487⟩, step52488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52489⟩, step52490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52491 : Forces 14 118 12 [1,3,0,6,0,0,5,8,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step52492 : Forces 14 118 12 [1,3,11,6,0,0,5,8,0,10,0,7,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4d11ca40a51852882942),(715,p 0x6cc5a8a92940949c89e2948)] ?_
  decide +kernel

theorem step52493 : Forces 14 118 12 [1,3,0,6,11,0,5,8,0,10,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x366ad46cb4a0524e4c8314418834518828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad454a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step52494 : Forces 14 118 12 [1,3,0,6,0,11,5,8,0,10,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step52495 : Forces 14 118 12 [1,3,0,6,0,0,5,8,11,10,0,7,2] [] Required := by
  refine priced 10002 [(632,p 0x1b356a1ab48b5a0aa241482c518828c2),(288,p 0xd9ab50b5a499e31482c518828c2),(172,p 0xd9ab50b5a489a294824418820c2),(115,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step52496 : Forces 14 118 12 [1,3,0,6,0,0,5,8,0,10,11,7,2] [] Required := by
  refine priced 10000 [(123,p 0xd96940a49c9a241482c518828c2),(371,p 0xd96940a49c9a239482c518828c2),(123,p 0xb94940a49c8a239482c518828c2),(741,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step28410 : Forces 14 118 11 [1,3,0,6,0,0,5,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step52491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52492⟩, True.intro⟩, step52493⟩, step52494⟩, True.intro⟩, True.intro⟩, step52495⟩, True.intro⟩, step52496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52497 : Forces 14 118 12 [1,3,0,6,0,0,5,8,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step52498 : Forces 14 118 12 [1,3,11,6,0,0,5,8,0,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step52499 : Forces 14 118 12 [1,3,0,6,11,0,5,8,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step91693 : Forces 14 118 13 [1,3,0,6,0,11,5,8,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step91694 : Forces 14 118 13 [1,3,12,6,0,11,5,8,0,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91695 : Forces 14 118 13 [1,3,0,6,12,11,5,8,0,0,10,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b54a4a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step162040 : Forces 14 118 15 [1,3,0,6,0,11,5,8,12,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162041 : Forces 14 118 15 [1,3,14,6,0,11,5,8,12,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162042 : Forces 14 118 15 [1,3,0,6,14,11,5,8,12,0,10,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step162043 : Forces 14 118 15 [1,3,0,6,0,11,5,8,12,14,10,7,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step135366 : Forces 14 118 14 [1,3,0,6,0,11,5,8,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step162040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162041⟩, True.intro⟩, step162042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91696 : Forces 14 118 13 [1,3,0,6,0,11,5,8,12,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step135366
  decide +kernel

theorem step91697 : Forces 14 118 13 [1,3,0,6,0,11,5,8,0,12,10,7,2] [] Required := by
  refine priced 10002 [(833,p 0x5ca4a04a4e252622394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step52500 : Forces 14 118 12 [1,3,0,6,0,11,5,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step91693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91694⟩, True.intro⟩, step91695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91696⟩, step91697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52501 : Forces 14 118 12 [1,3,0,6,0,0,5,8,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91698 : Forces 14 118 13 [1,3,0,6,0,0,5,8,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step91699 : Forces 14 118 13 [1,3,12,6,0,0,5,8,0,11,10,7,2] [] Required := by
  refine collision 1 4 9 11 21 ?_
  decide +kernel

theorem step91700 : Forces 14 118 13 [1,3,0,6,12,0,5,8,0,11,10,7,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step91701 : Forces 14 118 13 [1,3,0,6,0,12,5,8,0,11,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step91702 : Forces 14 118 13 [1,3,0,6,0,0,5,8,12,11,10,7,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step52502 : Forces 14 118 12 [1,3,0,6,0,0,5,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step91698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91699⟩, True.intro⟩, step91700⟩, step91701⟩, True.intro⟩, True.intro⟩, step91702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28411 : Forces 14 118 11 [1,3,0,6,0,0,5,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step52497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52498⟩, True.intro⟩, step52499⟩, step52500⟩, True.intro⟩, True.intro⟩, step52501⟩, step52502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15010 : Forces 14 118 10 [1,3,0,6,0,0,5,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step28405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28406⟩, True.intro⟩, step28407⟩, step28408⟩, True.intro⟩, True.intro⟩, step28409⟩, step28410⟩, step28411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7223 : Forces 14 118 9 [1,3,0,6,0,0,5,8,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15010
  decide +kernel

theorem step28412 : Forces 14 118 11 [1,3,0,6,0,0,5,0,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28413 : Forces 14 118 11 [1,3,10,6,0,0,5,0,8,0,0,7,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step28414 : Forces 14 118 11 [1,3,0,6,10,0,5,0,8,0,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step52503 : Forces 14 118 12 [1,3,0,6,0,10,5,0,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52504 : Forces 14 118 12 [1,3,11,6,0,10,5,0,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step52505 : Forces 14 118 12 [1,3,0,6,11,10,5,0,8,0,0,7,2] [] Required := by
  refine priced 34 [(2,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step91703 : Forces 14 118 13 [1,3,0,6,0,10,5,11,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step91704 : Forces 14 118 13 [1,3,12,6,0,10,5,11,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step91705 : Forces 14 118 13 [1,3,0,6,12,10,5,11,8,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step91706 : Forces 14 118 13 [1,3,0,6,0,10,5,11,8,12,0,7,2] [] Required := by
  refine priced 10002 [(149,p 0x6cd5a86ad22d682641483c618830c2),(448,p 0x366ad42d6922394824418820c2),(896,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step91707 : Forces 14 118 13 [1,3,0,6,0,10,5,11,8,0,12,7,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step52506 : Forces 14 118 12 [1,3,0,6,0,10,5,11,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step91703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91704⟩, True.intro⟩, step91705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91706⟩, step91707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52507 : Forces 14 118 12 [1,3,0,6,0,10,5,0,8,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step91708 : Forces 14 118 13 [1,3,0,6,0,10,5,0,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91709 : Forces 14 118 13 [1,3,12,6,0,10,5,0,8,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step91710 : Forces 14 118 13 [1,3,0,6,12,10,5,0,8,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step91711 : Forces 14 118 13 [1,3,0,6,0,10,5,12,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step91712 : Forces 14 118 13 [1,3,0,6,0,10,5,0,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step52508 : Forces 14 118 12 [1,3,0,6,0,10,5,0,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step91708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91709⟩, True.intro⟩, step91710⟩, True.intro⟩, True.intro⟩, step91711⟩, True.intro⟩, step91712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28415 : Forces 14 118 11 [1,3,0,6,0,10,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step52503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52504⟩, True.intro⟩, step52505⟩, True.intro⟩, True.intro⟩, step52506⟩, True.intro⟩, step52507⟩, step52508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52509 : Forces 14 118 12 [1,3,0,6,0,0,5,10,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step52510 : Forces 14 118 12 [1,3,11,6,0,0,5,10,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step52511 : Forces 14 118 12 [1,3,0,6,11,0,5,10,8,0,0,7,2] [] Required := by
  refine priced 10003 [(513,p 0x36d9aa48b520528e4c831441882c518828c2),(513,p 0x36d96a48a520528e4c831439882c518828c2),(128,p 0x1b54a524398c24418820c2)] ?_
  decide +kernel

theorem step91713 : Forces 14 118 13 [1,3,0,6,0,11,5,10,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step91714 : Forces 14 118 13 [1,3,12,6,0,11,5,10,8,0,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step91715 : Forces 14 118 13 [1,3,0,6,12,11,5,10,8,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step91716 : Forces 14 118 13 [1,3,0,6,0,11,5,10,8,12,0,7,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab50d5a46ad02d6726414834618830c2),(834,p 0x1b356a1e314824418820c2),(166,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step135367 : Forces 14 118 14 [1,3,0,6,0,11,5,10,8,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135368 : Forces 14 118 14 [1,3,13,6,0,11,5,10,8,0,12,7,2] [] Required := by
  refine collision 2 4 10 12 19 ?_
  decide +kernel

theorem step135369 : Forces 14 118 14 [1,3,0,6,13,11,5,10,8,0,12,7,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step135370 : Forces 14 118 14 [1,3,0,6,0,11,5,10,8,13,12,7,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step91717 : Forces 14 118 13 [1,3,0,6,0,11,5,10,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step135367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135368⟩, True.intro⟩, step135369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52512 : Forces 14 118 12 [1,3,0,6,0,11,5,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step91713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91714⟩, True.intro⟩, step91715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91716⟩, step91717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52513 : Forces 14 118 12 [1,3,0,6,0,0,5,10,8,11,0,7,2] [] Required := by
  refine priced 10002 [(632,p 0x1b356a1ab48b5a0aa241482c518828c2),(288,p 0xd9ab50b5a499e31482c518828c2),(172,p 0xd9ab50b5a489a294824418820c2),(115,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step52514 : Forces 14 118 12 [1,3,0,6,0,0,5,10,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step28416 : Forces 14 118 11 [1,3,0,6,0,0,5,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step52509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52510⟩, True.intro⟩, step52511⟩, step52512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52513⟩, step52514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28417 : Forces 14 118 11 [1,3,0,6,0,0,5,0,8,10,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad25ca41c99e39482c518828c2),(555,p 0x6cd5a862d254a41c99e39482c518828c2),(556,p 0x8420318c)] ?_
  decide +kernel

theorem step52515 : Forces 14 118 12 [1,3,0,6,0,0,5,0,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step52516 : Forces 14 118 12 [1,3,11,6,0,0,5,0,8,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step52517 : Forces 14 118 12 [1,3,0,6,11,0,5,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step91718 : Forces 14 118 13 [1,3,0,6,0,11,5,0,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91719 : Forces 14 118 13 [1,3,12,6,0,11,5,0,8,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step135371 : Forces 14 118 14 [1,3,0,6,12,11,5,0,8,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135372 : Forces 14 118 14 [1,3,13,6,12,11,5,0,8,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step135373 : Forces 14 118 14 [1,3,0,6,12,11,5,13,8,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step135374 : Forces 14 118 14 [1,3,0,6,12,11,5,0,8,13,10,7,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step91720 : Forces 14 118 13 [1,3,0,6,12,11,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step135371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135373⟩, True.intro⟩, step135374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91721 : Forces 14 118 13 [1,3,0,6,0,11,5,12,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step91722 : Forces 14 118 13 [1,3,0,6,0,11,5,0,8,12,10,7,2] [] Required := by
  refine priced 16 [(1,p 0x2e520e250622394834518828c2),(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52518 : Forces 14 118 12 [1,3,0,6,0,11,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step91718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91719⟩, True.intro⟩, step91720⟩, True.intro⟩, True.intro⟩, step91721⟩, True.intro⟩, step91722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52519 : Forces 14 118 12 [1,3,0,6,0,0,5,11,8,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step52520 : Forces 14 118 12 [1,3,0,6,0,0,5,0,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28418 : Forces 14 118 11 [1,3,0,6,0,0,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step52515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52516⟩, True.intro⟩, step52517⟩, step52518⟩, True.intro⟩, step52519⟩, True.intro⟩, step52520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15011 : Forces 14 118 10 [1,3,0,6,0,0,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step28412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28413⟩, True.intro⟩, step28414⟩, step28415⟩, True.intro⟩, step28416⟩, True.intro⟩, step28417⟩, step28418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7224 : Forces 14 118 9 [1,3,0,6,0,0,5,0,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15011
  decide +kernel

theorem step7225 : Forces 14 118 9 [1,3,0,6,0,0,5,0,0,8,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step28419 : Forces 14 118 11 [1,3,0,6,0,0,5,0,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28420 : Forces 14 118 11 [1,3,10,6,0,0,5,0,0,0,8,7,2] [] Required := by
  refine priced 10001 [(714,p 0x36daa520e4d11ca40a51852882942),(715,p 0x6554c941c89e2948)] ?_
  decide +kernel

theorem step52521 : Forces 14 118 12 [1,3,0,6,10,0,5,0,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52522 : Forces 14 118 12 [1,3,11,6,10,0,5,0,0,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step52523 : Forces 14 118 12 [1,3,0,6,10,11,5,0,0,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step52524 : Forces 14 118 12 [1,3,0,6,10,0,5,11,0,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step52525 : Forces 14 118 12 [1,3,0,6,10,0,5,0,11,0,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0x1b35492a520e4c831439882c518828c2),(555,p 0x1b31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step52526 : Forces 14 118 12 [1,3,0,6,10,0,5,0,0,11,8,7,2] [] Required := by
  refine priced 9 [(1,p 0xdaa520e44831441882c518828c2)] ?_
  decide +kernel

theorem step28421 : Forces 14 118 11 [1,3,0,6,10,0,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step52521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52522⟩, True.intro⟩, True.intro⟩, step52523⟩, True.intro⟩, step52524⟩, step52525⟩, step52526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28422 : Forces 14 118 11 [1,3,0,6,0,10,5,0,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28423 : Forces 14 118 11 [1,3,0,6,0,0,5,10,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step52527 : Forces 14 118 12 [1,3,0,6,0,0,5,0,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step52528 : Forces 14 118 12 [1,3,11,6,0,0,5,0,10,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step52529 : Forces 14 118 12 [1,3,0,6,11,0,5,0,10,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step91723 : Forces 14 118 13 [1,3,0,6,0,11,5,0,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91724 : Forces 14 118 13 [1,3,12,6,0,11,5,0,10,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135375 : Forces 14 118 14 [1,3,0,6,12,11,5,0,10,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135376 : Forces 14 118 14 [1,3,13,6,12,11,5,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135377 : Forces 14 118 14 [1,3,0,6,12,11,5,13,10,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step135378 : Forces 14 118 14 [1,3,0,6,12,11,5,0,10,13,8,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step91725 : Forces 14 118 13 [1,3,0,6,12,11,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step135375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135377⟩, True.intro⟩, step135378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91726 : Forces 14 118 13 [1,3,0,6,0,11,5,12,10,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step91727 : Forces 14 118 13 [1,3,0,6,0,11,5,0,10,12,8,7,2] [] Required := by
  refine priced 16 [(1,p 0x2e520e250622394834518828c2),(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52530 : Forces 14 118 12 [1,3,0,6,0,11,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step91723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91724⟩, True.intro⟩, step91725⟩, True.intro⟩, True.intro⟩, step91726⟩, True.intro⟩, step91727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91728 : Forces 14 118 13 [1,3,0,6,0,0,5,11,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step91729 : Forces 14 118 13 [1,3,12,6,0,0,5,11,10,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135379 : Forces 14 118 14 [1,3,0,6,12,0,5,11,10,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135380 : Forces 14 118 14 [1,3,13,6,12,0,5,11,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135381 : Forces 14 118 14 [1,3,0,6,12,13,5,11,10,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step135382 : Forces 14 118 14 [1,3,0,6,12,0,5,11,10,13,8,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step91730 : Forces 14 118 13 [1,3,0,6,12,0,5,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step135379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135380⟩, True.intro⟩, True.intro⟩, step135381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91731 : Forces 14 118 13 [1,3,0,6,0,12,5,11,10,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step91732 : Forces 14 118 13 [1,3,0,6,0,0,5,11,10,12,8,7,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step52531 : Forces 14 118 12 [1,3,0,6,0,0,5,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step91728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91729⟩, True.intro⟩, step91730⟩, step91731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52532 : Forces 14 118 12 [1,3,0,6,0,0,5,0,10,11,8,7,2] [] Required := by
  refine priced 10001 [(19,p 0x6ca41c9a649483c618830c2),(651,p 0x5ca41c9a2394834518828c2),(10,p 0x54941c99e39482c418820c2),(19,p 0x54941c99e314824418820c2),(340,p 0x54941c89e314824418820c2),(9,p 0x4c941c89e314824418820c2),(142,p 0x4c941c89a314824418820c2),(19,p 0x4c941c896294824418820c2),(113,p 0x8420318c)] ?_
  decide +kernel

theorem step28424 : Forces 14 118 11 [1,3,0,6,0,0,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step52527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52528⟩, True.intro⟩, step52529⟩, step52530⟩, True.intro⟩, step52531⟩, True.intro⟩, step52532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28425 : Forces 14 118 11 [1,3,0,6,0,0,5,0,0,10,8,7,2] [] Required := by
  refine priced 10002 [(357,p 0x1b5ca41c8a239482c518828c2),(357,p 0x1754941c89e39482c418820c2),(357,p 0x1754941c89e394824418820c2),(358,p 0x1754941c89e314824418820c2)] ?_
  decide +kernel

theorem step15012 : Forces 14 118 10 [1,3,0,6,0,0,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step28419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28420⟩, True.intro⟩, step28421⟩, step28422⟩, True.intro⟩, step28423⟩, step28424⟩, step28425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7226 : Forces 14 118 9 [1,3,0,6,0,0,5,0,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step15012
  decide +kernel

theorem step3155 : Forces 14 118 8 [1,3,0,6,0,0,5,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step7219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7220⟩, True.intro⟩, step7221⟩, step7222⟩, True.intro⟩, step7223⟩, step7224⟩, step7225⟩, step7226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3156 : Forces 14 118 8 [1,3,0,0,6,0,5,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5ca41c990628f34518828c2),(2,p 0x6db6d554941c88e628d24418820c2),(2,p 0x6db5534c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3157 : Forces 14 118 8 [1,3,7,0,6,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 50 [(2,p 0x36db6dae520e4c831478c41852082902),(3,p 0x36db6baa4a0e44831468a41852082902),(1,p 0x36daa9a6420e3c63142108),(6,p 0x1b5d54c8420318c)] ?_
  decide +kernel

theorem step3158 : Forces 14 118 8 [1,3,0,7,6,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 49 [(1,p 0x36db6dae520e4c8314418834518828c2),(3,p 0x36db6dae520e4c8314398834518828c2),(1,p 0x36db6aa64a0e44831439882c518828c2),(1,p 0x1b2d6b264210)] ?_
  decide +kernel

theorem step3159 : Forces 14 118 8 [1,3,0,0,6,7,5,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(323,p 0x36db6db65a0e29061482913c718838c2),(80,p 0x36db6dae5a0e29061282913c718838c2),(81,p 0x36db6dae520e25061282913c618830c2),(242,p 0x1b6d7553210710830b1c318818c2),(726,p 0xdb6baa890838b1c318818c2),(242,p 0x6cb5ac4a52)] ?_
  decide +kernel

end Pure14L118
