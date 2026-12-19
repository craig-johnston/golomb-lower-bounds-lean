import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27927 : Forces 14 118 11 [1,3,0,0,0,5,8,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step27928 : Forces 14 118 11 [1,3,10,0,0,5,8,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step51526 : Forces 14 118 12 [1,3,0,10,0,5,8,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90470 : Forces 14 118 13 [1,3,11,10,0,5,8,0,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step90471 : Forces 14 118 13 [1,3,11,10,12,5,8,0,6,0,0,7,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step90472 : Forces 14 118 13 [1,3,11,10,0,5,8,12,6,0,0,7,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step181016 : Forces 14 118 17 [1,3,11,10,0,5,8,0,6,12,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step181017 : Forces 14 118 17 [1,3,11,10,16,5,8,0,6,12,0,7,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step181018 : Forces 14 118 17 [1,3,11,10,0,5,8,16,6,12,0,7,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step181019 : Forces 14 118 17 [1,3,11,10,0,5,8,0,6,12,16,7,2] [] Required := by
  refine collision 0 4 10 13 25 ?_
  decide +kernel

theorem step174115 : Forces 14 118 16 [1,3,11,10,0,5,8,0,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step181016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181017⟩, True.intro⟩, True.intro⟩, step181018⟩, True.intro⟩, True.intro⟩, step181019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161609 : Forces 14 118 15 [1,3,11,10,0,5,8,0,6,12,0,7,2] [] Required := by
  refine advance 0 3 ?_ step174115
  decide +kernel

theorem step134702 : Forces 14 118 14 [1,3,11,10,0,5,8,0,6,12,0,7,2] [] Required := by
  refine advance 1 3 ?_ step161609
  decide +kernel

theorem step90473 : Forces 14 118 13 [1,3,11,10,0,5,8,0,6,12,0,7,2] [] Required := by
  refine advance 5 7 ?_ step134702
  decide +kernel

theorem step90474 : Forces 14 118 13 [1,3,11,10,0,5,8,0,6,0,12,7,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step51527 : Forces 14 118 12 [1,3,11,10,0,5,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step90470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90471⟩, True.intro⟩, True.intro⟩, step90472⟩, True.intro⟩, step90473⟩, step90474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51528 : Forces 14 118 12 [1,3,0,10,11,5,8,0,6,0,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step51529 : Forces 14 118 12 [1,3,0,10,0,5,8,11,6,0,0,7,2] [] Required := by
  refine priced 9996 [(270,p 0x36d9aa48d5205a8e29462649483c618830c2),(901,p 0xdb25a9229481e314824418820c2),(180,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step90475 : Forces 14 118 13 [1,3,0,10,0,5,8,0,6,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step161610 : Forces 14 118 15 [1,3,12,10,0,5,8,0,6,11,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step161611 : Forces 14 118 15 [1,3,12,10,14,5,8,0,6,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step161612 : Forces 14 118 15 [1,3,12,10,0,5,8,14,6,11,0,7,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step161613 : Forces 14 118 15 [1,3,12,10,0,5,8,0,6,11,14,7,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step134703 : Forces 14 118 14 [1,3,12,10,0,5,8,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step161610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161611⟩, True.intro⟩, True.intro⟩, step161612⟩, True.intro⟩, True.intro⟩, step161613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90476 : Forces 14 118 13 [1,3,12,10,0,5,8,0,6,11,0,7,2] [] Required := by
  refine advance 5 7 ?_ step134703
  decide +kernel

theorem step90477 : Forces 14 118 13 [1,3,0,10,12,5,8,0,6,11,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step90478 : Forces 14 118 13 [1,3,0,10,0,5,8,12,6,11,0,7,2] [] Required := by
  refine priced 10002 [(149,p 0x6cd5a86ad22d682641483c618830c2),(448,p 0x366ad42d6922394824418820c2),(896,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step90479 : Forces 14 118 13 [1,3,0,10,0,5,8,0,6,11,12,7,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step51530 : Forces 14 118 12 [1,3,0,10,0,5,8,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step90475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90476⟩, True.intro⟩, step90477⟩, True.intro⟩, True.intro⟩, step90478⟩, True.intro⟩, True.intro⟩, step90479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90480 : Forces 14 118 13 [1,3,0,10,0,5,8,0,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90481 : Forces 14 118 13 [1,3,12,10,0,5,8,0,6,0,11,7,2] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step161614 : Forces 14 118 15 [1,3,0,10,12,5,8,0,6,0,11,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step161615 : Forces 14 118 15 [1,3,14,10,12,5,8,0,6,0,11,7,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step161616 : Forces 14 118 15 [1,3,0,10,12,5,8,14,6,0,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step161617 : Forces 14 118 15 [1,3,0,10,12,5,8,0,6,14,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step134704 : Forces 14 118 14 [1,3,0,10,12,5,8,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step161614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161616⟩, True.intro⟩, step161617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90482 : Forces 14 118 13 [1,3,0,10,12,5,8,0,6,0,11,7,2] [] Required := by
  refine advance 5 7 ?_ step134704
  decide +kernel

theorem step90483 : Forces 14 118 13 [1,3,0,10,0,5,8,12,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step90484 : Forces 14 118 13 [1,3,0,10,0,5,8,0,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51531 : Forces 14 118 12 [1,3,0,10,0,5,8,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step90480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90481⟩, True.intro⟩, step90482⟩, True.intro⟩, True.intro⟩, step90483⟩, True.intro⟩, step90484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27929 : Forces 14 118 11 [1,3,0,10,0,5,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step51526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51527⟩, True.intro⟩, step51528⟩, True.intro⟩, True.intro⟩, step51529⟩, True.intro⟩, step51530⟩, step51531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51532 : Forces 14 118 12 [1,3,0,0,10,5,8,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step51533 : Forces 14 118 12 [1,3,11,0,10,5,8,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51534 : Forces 14 118 12 [1,3,0,11,10,5,8,0,6,0,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step51535 : Forces 14 118 12 [1,3,0,0,10,5,8,11,6,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step90485 : Forces 14 118 13 [1,3,0,0,10,5,8,0,6,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step90486 : Forces 14 118 13 [1,3,12,0,10,5,8,0,6,11,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step90487 : Forces 14 118 13 [1,3,0,12,10,5,8,0,6,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step90488 : Forces 14 118 13 [1,3,0,0,10,5,8,12,6,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step90489 : Forces 14 118 13 [1,3,0,0,10,5,8,0,6,11,12,7,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step51536 : Forces 14 118 12 [1,3,0,0,10,5,8,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step90485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90486⟩, step90487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90488⟩, True.intro⟩, True.intro⟩, step90489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90490 : Forces 14 118 13 [1,3,0,0,10,5,8,0,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step90491 : Forces 14 118 13 [1,3,12,0,10,5,8,0,6,0,11,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step90492 : Forces 14 118 13 [1,3,0,12,10,5,8,0,6,0,11,7,2] [] Required := by
  refine priced 34 [(2,p 0xd9aa4972907148309414420834618830c2),(1,p 0x6cd524a928389418420a34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step90493 : Forces 14 118 13 [1,3,0,0,10,5,8,12,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step90494 : Forces 14 118 13 [1,3,0,0,10,5,8,0,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51537 : Forces 14 118 12 [1,3,0,0,10,5,8,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step90490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90491⟩, step90492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90493⟩, True.intro⟩, step90494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27930 : Forces 14 118 11 [1,3,0,0,10,5,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step51532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51533⟩, step51534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51535⟩, True.intro⟩, step51536⟩, step51537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27931 : Forces 14 118 11 [1,3,0,0,0,5,8,10,6,0,0,7,2] [] Required := by
  refine priced 9997 [(175,p 0x6db35491aa40d51c5a8c5533c718838c2),(790,p 0x1b6ca52452903cd24418820c2),(88,p 0x1b5ca52452903cd24418820c2),(526,p 0xdae52923cb24318818c2)] ?_
  decide +kernel

theorem step51538 : Forces 14 118 12 [1,3,0,0,0,5,8,0,6,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step51539 : Forces 14 118 12 [1,3,11,0,0,5,8,0,6,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step90495 : Forces 14 118 13 [1,3,0,11,0,5,8,0,6,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90496 : Forces 14 118 13 [1,3,12,11,0,5,8,0,6,10,0,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step90497 : Forces 14 118 13 [1,3,0,11,12,5,8,0,6,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step90498 : Forces 14 118 13 [1,3,0,11,0,5,8,12,6,10,0,7,2] [] Required := by
  refine priced 10002 [(149,p 0x6cd5a86ad22d682641483c618830c2),(448,p 0x366ad42d6922394824418820c2),(896,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step90499 : Forces 14 118 13 [1,3,0,11,0,5,8,0,6,10,12,7,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step51540 : Forces 14 118 12 [1,3,0,11,0,5,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step90495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90496⟩, True.intro⟩, step90497⟩, True.intro⟩, True.intro⟩, step90498⟩, True.intro⟩, True.intro⟩, step90499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51541 : Forces 14 118 12 [1,3,0,0,11,5,8,0,6,10,0,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step51542 : Forces 14 118 12 [1,3,0,0,0,5,8,11,6,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step51543 : Forces 14 118 12 [1,3,0,0,0,5,8,0,6,10,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step27932 : Forces 14 118 11 [1,3,0,0,0,5,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step51538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51539⟩, step51540⟩, step51541⟩, True.intro⟩, True.intro⟩, step51542⟩, True.intro⟩, True.intro⟩, step51543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51544 : Forces 14 118 12 [1,3,0,0,0,5,8,0,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step51545 : Forces 14 118 12 [1,3,11,0,0,5,8,0,6,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step90500 : Forces 14 118 13 [1,3,0,11,0,5,8,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90501 : Forces 14 118 13 [1,3,12,11,0,5,8,0,6,0,10,7,2] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step90502 : Forces 14 118 13 [1,3,0,11,12,5,8,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step161618 : Forces 14 118 15 [1,3,0,11,0,5,8,12,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161619 : Forces 14 118 15 [1,3,14,11,0,5,8,12,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161620 : Forces 14 118 15 [1,3,0,11,14,5,8,12,6,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step161621 : Forces 14 118 15 [1,3,0,11,0,5,8,12,6,14,10,7,2] [] Required := by
  refine collision 5 9 9 12 31 ?_
  decide +kernel

theorem step134705 : Forces 14 118 14 [1,3,0,11,0,5,8,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step161618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161619⟩, True.intro⟩, step161620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90503 : Forces 14 118 13 [1,3,0,11,0,5,8,12,6,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step134705
  decide +kernel

theorem step90504 : Forces 14 118 13 [1,3,0,11,0,5,8,0,6,12,10,7,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step51546 : Forces 14 118 12 [1,3,0,11,0,5,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step90500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90501⟩, True.intro⟩, step90502⟩, True.intro⟩, True.intro⟩, step90503⟩, True.intro⟩, step90504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90505 : Forces 14 118 13 [1,3,0,0,11,5,8,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step90506 : Forces 14 118 13 [1,3,12,0,11,5,8,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step161622 : Forces 14 118 15 [1,3,0,12,11,5,8,0,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step161623 : Forces 14 118 15 [1,3,14,12,11,5,8,0,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161624 : Forces 14 118 15 [1,3,0,12,11,5,8,14,6,0,10,7,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step161625 : Forces 14 118 15 [1,3,0,12,11,5,8,0,6,14,10,7,2] [] Required := by
  refine collision 4 7 9 11 24 ?_
  decide +kernel

theorem step134706 : Forces 14 118 14 [1,3,0,12,11,5,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step161622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161624⟩, True.intro⟩, step161625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90507 : Forces 14 118 13 [1,3,0,12,11,5,8,0,6,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step134706
  decide +kernel

theorem step90508 : Forces 14 118 13 [1,3,0,0,11,5,8,12,6,0,10,7,2] [] Required := by
  refine priced 10006 [(556,p 0x6cd5246a90294714a31134618830c2),(1111,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step90509 : Forces 14 118 13 [1,3,0,0,11,5,8,0,6,12,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x2a4a0e250610828f2c418820c2),(1,p 0x12840b1c318818c2)] ?_
  decide +kernel

theorem step51547 : Forces 14 118 12 [1,3,0,0,11,5,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step90505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90506⟩, step90507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90508⟩, True.intro⟩, step90509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51548 : Forces 14 118 12 [1,3,0,0,0,5,8,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step51549 : Forces 14 118 12 [1,3,0,0,0,5,8,0,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step27933 : Forces 14 118 11 [1,3,0,0,0,5,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step51544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51545⟩, step51546⟩, step51547⟩, True.intro⟩, True.intro⟩, step51548⟩, True.intro⟩, step51549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14760 : Forces 14 118 10 [1,3,0,0,0,5,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step27927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27928⟩, step27929⟩, step27930⟩, True.intro⟩, True.intro⟩, step27931⟩, True.intro⟩, step27932⟩, step27933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7104 : Forces 14 118 9 [1,3,0,0,0,5,8,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14760
  decide +kernel

theorem step27934 : Forces 14 118 11 [1,3,0,0,0,5,0,8,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27935 : Forces 14 118 11 [1,3,10,0,0,5,0,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step51550 : Forces 14 118 12 [1,3,0,10,0,5,0,8,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step51551 : Forces 14 118 12 [1,3,11,10,0,5,0,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step51552 : Forces 14 118 12 [1,3,0,10,11,5,0,8,6,0,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step51553 : Forces 14 118 12 [1,3,0,10,0,5,11,8,6,0,0,7,2] [] Required := by
  refine priced 9996 [(270,p 0x36d9aa48d5205a8e29462649483c618830c2),(901,p 0xdb25a9229481e314824418820c2),(180,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step51554 : Forces 14 118 12 [1,3,0,10,0,5,0,8,6,11,0,7,2] [] Required := by
  refine priced 10003 [(208,p 0x366ad435691ab41528e626414834618830c2),(313,p 0x366ad435691ab41528e622414834618830c2),(417,p 0x1b356a16b49324e61a314824418820c2),(208,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step90510 : Forces 14 118 13 [1,3,0,10,0,5,0,8,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step134707 : Forces 14 118 14 [1,3,12,10,0,5,0,8,6,0,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step134708 : Forces 14 118 14 [1,3,12,10,13,5,0,8,6,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step134709 : Forces 14 118 14 [1,3,12,10,0,5,13,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step134710 : Forces 14 118 14 [1,3,12,10,0,5,0,8,6,13,11,7,2] [] Required := by
  refine priced 58 [(4,p 0xa9273111ca40c51852882942),(2,p 0x1320e61e3148),(2,p 0x447398314a)] ?_
  decide +kernel

theorem step90511 : Forces 14 118 13 [1,3,12,10,0,5,0,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step134707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134708⟩, True.intro⟩, step134709⟩, True.intro⟩, True.intro⟩, step134710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90512 : Forces 14 118 13 [1,3,0,10,12,5,0,8,6,0,11,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step90513 : Forces 14 118 13 [1,3,0,10,0,5,12,8,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step90514 : Forces 14 118 13 [1,3,0,10,0,5,0,8,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51555 : Forces 14 118 12 [1,3,0,10,0,5,0,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step90510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90511⟩, True.intro⟩, step90512⟩, True.intro⟩, step90513⟩, True.intro⟩, True.intro⟩, step90514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27936 : Forces 14 118 11 [1,3,0,10,0,5,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step51550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51551⟩, True.intro⟩, step51552⟩, True.intro⟩, step51553⟩, True.intro⟩, True.intro⟩, step51554⟩, step51555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27937 : Forces 14 118 11 [1,3,0,0,10,5,0,8,6,0,0,7,2] [] Required := by
  refine priced 10004 [(180,p 0x6db35491aa41528e612729134618830c2),(361,p 0x6db35491aa41528e612728f34618830c2),(180,p 0x6db354916a41524e612728f34618830c2),(450,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step27938 : Forces 14 118 11 [1,3,0,0,0,5,10,8,6,0,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x1b64b524529044d24418820c2)] ?_
  decide +kernel

theorem step27939 : Forces 14 118 11 [1,3,0,0,0,5,0,8,6,10,0,7,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step51556 : Forces 14 118 12 [1,3,0,0,0,5,0,8,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step51557 : Forces 14 118 12 [1,3,11,0,0,5,0,8,6,0,10,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step90515 : Forces 14 118 13 [1,3,0,11,0,5,0,8,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step134711 : Forces 14 118 14 [1,3,12,11,0,5,0,8,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step134712 : Forces 14 118 14 [1,3,12,11,13,5,0,8,6,0,10,7,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939439c8),(370,p 0xa52839ce),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step134713 : Forces 14 118 14 [1,3,12,11,0,5,13,8,6,0,10,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step134714 : Forces 14 118 14 [1,3,12,11,0,5,0,8,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step90516 : Forces 14 118 13 [1,3,12,11,0,5,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step134711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134712⟩, True.intro⟩, step134713⟩, True.intro⟩, True.intro⟩, step134714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90517 : Forces 14 118 13 [1,3,0,11,12,5,0,8,6,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step90518 : Forces 14 118 13 [1,3,0,11,0,5,12,8,6,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step90519 : Forces 14 118 13 [1,3,0,11,0,5,0,8,6,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51558 : Forces 14 118 12 [1,3,0,11,0,5,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step90515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90516⟩, True.intro⟩, step90517⟩, True.intro⟩, step90518⟩, True.intro⟩, True.intro⟩, step90519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51559 : Forces 14 118 12 [1,3,0,0,11,5,0,8,6,0,10,7,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0xa52878e73091c318818c2)] ?_
  decide +kernel

theorem step51560 : Forces 14 118 12 [1,3,0,0,0,5,11,8,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step51561 : Forces 14 118 12 [1,3,0,0,0,5,0,8,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step27940 : Forces 14 118 11 [1,3,0,0,0,5,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step51556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51557⟩, step51558⟩, step51559⟩, True.intro⟩, step51560⟩, True.intro⟩, True.intro⟩, step51561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14761 : Forces 14 118 10 [1,3,0,0,0,5,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step27934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27935⟩, step27936⟩, step27937⟩, True.intro⟩, step27938⟩, True.intro⟩, True.intro⟩, step27939⟩, step27940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7105 : Forces 14 118 9 [1,3,0,0,0,5,0,8,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14761
  decide +kernel

theorem step27941 : Forces 14 118 11 [1,3,0,0,0,5,0,0,6,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step27942 : Forces 14 118 11 [1,3,10,0,0,5,0,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step27943 : Forces 14 118 11 [1,3,0,10,0,5,0,0,6,8,0,7,2] [] Required := by
  refine priced 10000 [(429,p 0x6cd5a86ad25d528e622394834618830c2),(142,p 0x6cd5a86ad25d528e622394834518828c2),(286,p 0x6cd5a862d255324e61e314824418820c2),(286,p 0x6cd5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step27944 : Forces 14 118 11 [1,3,0,0,10,5,0,0,6,8,0,7,2] [] Required := by
  refine priced 10000 [(79,p 0x6cd5a86ad26d728e614728f34618830c2),(556,p 0x6cd5a86ad25d528e612728f34618830c2),(238,p 0x6cd5a86ad255320e60e728d24418820c2),(317,p 0x1b2d6a2678e73091c318818c2)] ?_
  decide +kernel

theorem step27945 : Forces 14 118 11 [1,3,0,0,0,5,10,0,6,8,0,7,2] [] Required := by
  refine priced 10002 [(167,p 0x6cd5a86ad25ca41c520c44f34618830c2),(500,p 0x6cd5a86ad25ca41c520c44f34518828c2),(333,p 0x6cd5a86ad254941c4a0c3cd24418820c2),(333,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step27946 : Forces 14 118 11 [1,3,0,0,0,5,0,10,6,8,0,7,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step27947 : Forces 14 118 11 [1,3,0,0,0,5,0,0,6,8,10,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step14762 : Forces 14 118 10 [1,3,0,0,0,5,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step27941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27942⟩, step27943⟩, step27944⟩, True.intro⟩, step27945⟩, step27946⟩, True.intro⟩, True.intro⟩, step27947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7106 : Forces 14 118 9 [1,3,0,0,0,5,0,0,6,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14762
  decide +kernel

theorem step27948 : Forces 14 118 11 [1,3,0,0,0,5,0,0,6,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step27949 : Forces 14 118 11 [1,3,10,0,0,5,0,0,6,0,8,7,2] [] Required := by
  refine priced 4 [(1,p 0x1729492678e730d24420c2104),(1,p 0x52944cf1ce61a2108)] ?_
  decide +kernel

theorem step51562 : Forces 14 118 12 [1,3,0,10,0,5,0,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step51563 : Forces 14 118 12 [1,3,11,10,0,5,0,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step90520 : Forces 14 118 13 [1,3,0,10,11,5,0,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step90521 : Forces 14 118 13 [1,3,12,10,11,5,0,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90522 : Forces 14 118 13 [1,3,0,10,11,5,12,0,6,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90523 : Forces 14 118 13 [1,3,0,10,11,5,0,12,6,0,8,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step90524 : Forces 14 118 13 [1,3,0,10,11,5,0,0,6,12,8,7,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step51564 : Forces 14 118 12 [1,3,0,10,11,5,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step90520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90522⟩, step90523⟩, True.intro⟩, step90524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90525 : Forces 14 118 13 [1,3,0,10,0,5,11,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90526 : Forces 14 118 13 [1,3,12,10,0,5,11,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90527 : Forces 14 118 13 [1,3,0,10,12,5,11,0,6,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step134715 : Forces 14 118 14 [1,3,0,10,0,5,11,12,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134716 : Forces 14 118 14 [1,3,13,10,0,5,11,12,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134717 : Forces 14 118 14 [1,3,0,10,13,5,11,12,6,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step134718 : Forces 14 118 14 [1,3,0,10,0,5,11,12,6,13,8,7,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step90528 : Forces 14 118 13 [1,3,0,10,0,5,11,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step134715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134716⟩, True.intro⟩, step134717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90529 : Forces 14 118 13 [1,3,0,10,0,5,11,0,6,12,8,7,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step51565 : Forces 14 118 12 [1,3,0,10,0,5,11,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step90525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90526⟩, True.intro⟩, step90527⟩, True.intro⟩, True.intro⟩, step90528⟩, True.intro⟩, step90529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51566 : Forces 14 118 12 [1,3,0,10,0,5,0,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step51567 : Forces 14 118 12 [1,3,0,10,0,5,0,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step27950 : Forces 14 118 11 [1,3,0,10,0,5,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step51562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51563⟩, True.intro⟩, step51564⟩, True.intro⟩, step51565⟩, step51566⟩, True.intro⟩, step51567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27951 : Forces 14 118 11 [1,3,0,0,10,5,0,0,6,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step27952 : Forces 14 118 11 [1,3,0,0,0,5,10,0,6,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step51568 : Forces 14 118 12 [1,3,0,0,0,5,0,10,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step51569 : Forces 14 118 12 [1,3,11,0,0,5,0,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step90530 : Forces 14 118 13 [1,3,0,11,0,5,0,10,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90531 : Forces 14 118 13 [1,3,12,11,0,5,0,10,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90532 : Forces 14 118 13 [1,3,0,11,12,5,0,10,6,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step90533 : Forces 14 118 13 [1,3,0,11,0,5,12,10,6,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90534 : Forces 14 118 13 [1,3,0,11,0,5,0,10,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51570 : Forces 14 118 12 [1,3,0,11,0,5,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step90530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90531⟩, True.intro⟩, step90532⟩, True.intro⟩, step90533⟩, True.intro⟩, True.intro⟩, step90534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51571 : Forces 14 118 12 [1,3,0,0,11,5,0,10,6,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step51572 : Forces 14 118 12 [1,3,0,0,0,5,11,10,6,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step51573 : Forces 14 118 12 [1,3,0,0,0,5,0,10,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step27953 : Forces 14 118 11 [1,3,0,0,0,5,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step51568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51569⟩, step51570⟩, step51571⟩, True.intro⟩, step51572⟩, True.intro⟩, True.intro⟩, step51573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27954 : Forces 14 118 11 [1,3,0,0,0,5,0,0,6,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step14763 : Forces 14 118 10 [1,3,0,0,0,5,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step27948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27949⟩, step27950⟩, step27951⟩, True.intro⟩, step27952⟩, step27953⟩, True.intro⟩, step27954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7107 : Forces 14 118 9 [1,3,0,0,0,5,0,0,6,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step14763
  decide +kernel

theorem step3120 : Forces 14 118 8 [1,3,0,0,0,5,0,0,0,6,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a36baa49cc44f34518828c2),(2,p 0x6db356a2aaa641cc3cd24418820c2),(2,p 0x1b356b269a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3121 : Forces 14 118 8 [1,3,7,0,0,5,0,0,0,6,0,0,2] [] Required := by
  refine priced 10005 [(462,p 0x36d9ab51b5d528e62278c41862083102),(307,p 0x36d9ab51755120e61e58841842082102),(462,p 0x36d9ab51555120e61e58841842082102),(154,p 0x36c96b5154d11ce61a2108),(615,p 0x1ac61344739c294a)] ?_
  decide +kernel

theorem step3122 : Forces 14 118 8 [1,3,0,7,0,5,0,0,0,6,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x36d9ab51b5d528e622414834618830c2),(833,p 0x36d9ab51755320e61e314824418820c2)] ?_
  decide +kernel

end Pure14L118
