import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32344 : Forces 14 118 11 [1,3,0,0,9,8,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step32345 : Forces 14 118 11 [1,3,10,0,9,8,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step60612 : Forces 14 118 12 [1,3,0,10,9,8,6,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step60613 : Forces 14 118 12 [1,3,11,10,9,8,6,0,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step60614 : Forces 14 118 12 [1,3,0,10,9,8,6,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step104562 : Forces 14 118 13 [1,3,0,10,9,8,6,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104563 : Forces 14 118 13 [1,3,12,10,9,8,6,0,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step104564 : Forces 14 118 13 [1,3,0,10,9,8,6,12,11,0,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step104565 : Forces 14 118 13 [1,3,0,10,9,8,6,0,11,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step104566 : Forces 14 118 13 [1,3,0,10,9,8,6,0,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60615 : Forces 14 118 12 [1,3,0,10,9,8,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104564⟩, True.intro⟩, step104565⟩, step104566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104567 : Forces 14 118 13 [1,3,0,10,9,8,6,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104568 : Forces 14 118 13 [1,3,12,10,9,8,6,0,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step144468 : Forces 14 118 14 [1,3,0,10,9,8,6,12,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144469 : Forces 14 118 14 [1,3,13,10,9,8,6,12,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step144470 : Forces 14 118 14 [1,3,0,10,9,8,6,12,13,11,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step144471 : Forces 14 118 14 [1,3,0,10,9,8,6,12,0,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104569 : Forces 14 118 13 [1,3,0,10,9,8,6,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step144468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144470⟩, True.intro⟩, step144471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104570 : Forces 14 118 13 [1,3,0,10,9,8,6,0,12,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step104571 : Forces 14 118 13 [1,3,0,10,9,8,6,0,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60616 : Forces 14 118 12 [1,3,0,10,9,8,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104569⟩, step104570⟩, True.intro⟩, step104571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104572 : Forces 14 118 13 [1,3,0,10,9,8,6,0,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104573 : Forces 14 118 13 [1,3,12,10,9,8,6,0,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step104574 : Forces 14 118 13 [1,3,0,10,9,8,6,12,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step144472 : Forces 14 118 14 [1,3,0,10,9,8,6,0,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144473 : Forces 14 118 14 [1,3,13,10,9,8,6,0,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144474 : Forces 14 118 14 [1,3,0,10,9,8,6,13,12,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step176561 : Forces 14 118 16 [1,3,0,10,9,8,6,0,12,13,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step176562 : Forces 14 118 16 [1,3,15,10,9,8,6,0,12,13,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step176563 : Forces 14 118 16 [1,3,0,10,9,8,6,15,12,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step166298 : Forces 14 118 15 [1,3,0,10,9,8,6,0,12,13,11,5,2] [] Required := by
  refine splitGap ?_ step176561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144475 : Forces 14 118 14 [1,3,0,10,9,8,6,0,12,13,11,5,2] [] Required := by
  refine advance 5 7 ?_ step166298
  decide +kernel

theorem step104575 : Forces 14 118 13 [1,3,0,10,9,8,6,0,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step144472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144474⟩, True.intro⟩, step144475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104576 : Forces 14 118 13 [1,3,0,10,9,8,6,0,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step60617 : Forces 14 118 12 [1,3,0,10,9,8,6,0,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step104572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104574⟩, step104575⟩, step104576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32346 : Forces 14 118 11 [1,3,0,10,9,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60614⟩, step60615⟩, step60616⟩, step60617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60618 : Forces 14 118 12 [1,3,0,0,9,8,6,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step60619 : Forces 14 118 12 [1,3,11,0,9,8,6,10,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step60620 : Forces 14 118 12 [1,3,0,11,9,8,6,10,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step60621 : Forces 14 118 12 [1,3,0,0,9,8,6,10,11,0,0,5,2] [] Required := by
  refine priced 5003 [(165,p 0x36d9aa48d5206a8e2d4614a2933c718838c2),(55,p 0x1b6cd5245a90294714a3113c618830c2),(604,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step104577 : Forces 14 118 13 [1,3,0,0,9,8,6,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104578 : Forces 14 118 13 [1,3,12,0,9,8,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step104579 : Forces 14 118 13 [1,3,0,12,9,8,6,10,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step104580 : Forces 14 118 13 [1,3,0,0,9,8,6,10,12,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step104581 : Forces 14 118 13 [1,3,0,0,9,8,6,10,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60622 : Forces 14 118 12 [1,3,0,0,9,8,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104578⟩, step104579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104580⟩, True.intro⟩, step104581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60623 : Forces 14 118 12 [1,3,0,0,9,8,6,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32347 : Forces 14 118 11 [1,3,0,0,9,8,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60619⟩, step60620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60621⟩, step60622⟩, step60623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60624 : Forces 14 118 12 [1,3,0,0,9,8,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step60625 : Forces 14 118 12 [1,3,11,0,9,8,6,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104582 : Forces 14 118 13 [1,3,0,11,9,8,6,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104583 : Forces 14 118 13 [1,3,12,11,9,8,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step104584 : Forces 14 118 13 [1,3,0,11,9,8,6,12,10,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step144476 : Forces 14 118 14 [1,3,0,11,9,8,6,0,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step144477 : Forces 14 118 14 [1,3,13,11,9,8,6,0,10,12,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step144478 : Forces 14 118 14 [1,3,0,11,9,8,6,13,10,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step144479 : Forces 14 118 14 [1,3,0,11,9,8,6,0,10,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104585 : Forces 14 118 13 [1,3,0,11,9,8,6,0,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step144476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144478⟩, True.intro⟩, True.intro⟩, step144479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104586 : Forces 14 118 13 [1,3,0,11,9,8,6,0,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60626 : Forces 14 118 12 [1,3,0,11,9,8,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step104582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104584⟩, True.intro⟩, step104585⟩, step104586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60627 : Forces 14 118 12 [1,3,0,0,9,8,6,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step104587 : Forces 14 118 13 [1,3,0,0,9,8,6,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step144480 : Forces 14 118 14 [1,3,12,0,9,8,6,0,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step144481 : Forces 14 118 14 [1,3,12,13,9,8,6,0,10,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step144482 : Forces 14 118 14 [1,3,12,0,9,8,6,13,10,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step144483 : Forces 14 118 14 [1,3,12,0,9,8,6,0,10,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step104588 : Forces 14 118 13 [1,3,12,0,9,8,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step144480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144482⟩, True.intro⟩, True.intro⟩, step144483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104589 : Forces 14 118 13 [1,3,0,12,9,8,6,0,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144484 : Forces 14 118 14 [1,3,0,0,9,8,6,12,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144485 : Forces 14 118 14 [1,3,13,0,9,8,6,12,10,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step144486 : Forces 14 118 14 [1,3,0,13,9,8,6,12,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step144487 : Forces 14 118 14 [1,3,0,0,9,8,6,12,10,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104590 : Forces 14 118 13 [1,3,0,0,9,8,6,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step144484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144485⟩, step144486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104591 : Forces 14 118 13 [1,3,0,0,9,8,6,0,10,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60628 : Forces 14 118 12 [1,3,0,0,9,8,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step104587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104588⟩, step104589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104590⟩, True.intro⟩, True.intro⟩, step104591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104592 : Forces 14 118 13 [1,3,0,0,9,8,6,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step104593 : Forces 14 118 13 [1,3,12,0,9,8,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144488 : Forces 14 118 14 [1,3,0,12,9,8,6,0,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144489 : Forces 14 118 14 [1,3,13,12,9,8,6,0,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144490 : Forces 14 118 14 [1,3,0,12,9,8,6,13,10,0,11,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step144491 : Forces 14 118 14 [1,3,0,12,9,8,6,0,10,13,11,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step104594 : Forces 14 118 13 [1,3,0,12,9,8,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step144488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144490⟩, True.intro⟩, step144491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104595 : Forces 14 118 13 [1,3,0,0,9,8,6,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step104596 : Forces 14 118 13 [1,3,0,0,9,8,6,0,10,12,11,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step60629 : Forces 14 118 12 [1,3,0,0,9,8,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step104592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104593⟩, step104594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104595⟩, True.intro⟩, step104596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32348 : Forces 14 118 11 [1,3,0,0,9,8,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60625⟩, step60626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60627⟩, True.intro⟩, step60628⟩, step60629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60630 : Forces 14 118 12 [1,3,0,0,9,8,6,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step60631 : Forces 14 118 12 [1,3,11,0,9,8,6,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104597 : Forces 14 118 13 [1,3,0,11,9,8,6,0,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104598 : Forces 14 118 13 [1,3,12,11,9,8,6,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step144492 : Forces 14 118 14 [1,3,0,11,9,8,6,12,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144493 : Forces 14 118 14 [1,3,13,11,9,8,6,12,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step144494 : Forces 14 118 14 [1,3,0,11,9,8,6,12,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step144495 : Forces 14 118 14 [1,3,0,11,9,8,6,12,0,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104599 : Forces 14 118 13 [1,3,0,11,9,8,6,12,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144494⟩, True.intro⟩, step144495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144496 : Forces 14 118 14 [1,3,0,11,9,8,6,0,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step144497 : Forces 14 118 14 [1,3,13,11,9,8,6,0,12,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step144498 : Forces 14 118 14 [1,3,0,11,9,8,6,13,12,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step144499 : Forces 14 118 14 [1,3,0,11,9,8,6,0,12,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104600 : Forces 14 118 13 [1,3,0,11,9,8,6,0,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step144496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144498⟩, True.intro⟩, True.intro⟩, step144499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104601 : Forces 14 118 13 [1,3,0,11,9,8,6,0,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60632 : Forces 14 118 12 [1,3,0,11,9,8,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104599⟩, step104600⟩, True.intro⟩, step104601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60633 : Forces 14 118 12 [1,3,0,0,9,8,6,11,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step104602 : Forces 14 118 13 [1,3,0,0,9,8,6,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step144500 : Forces 14 118 14 [1,3,12,0,9,8,6,0,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step144501 : Forces 14 118 14 [1,3,12,13,9,8,6,0,11,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step144502 : Forces 14 118 14 [1,3,12,0,9,8,6,13,11,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step144503 : Forces 14 118 14 [1,3,12,0,9,8,6,0,11,10,13,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step104603 : Forces 14 118 13 [1,3,12,0,9,8,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step144500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144502⟩, True.intro⟩, True.intro⟩, step144503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104604 : Forces 14 118 13 [1,3,0,12,9,8,6,0,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step104605 : Forces 14 118 13 [1,3,0,0,9,8,6,12,11,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step104606 : Forces 14 118 13 [1,3,0,0,9,8,6,0,11,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60634 : Forces 14 118 12 [1,3,0,0,9,8,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step104602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104603⟩, step104604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104605⟩, True.intro⟩, True.intro⟩, step104606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60635 : Forces 14 118 12 [1,3,0,0,9,8,6,0,0,10,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step32349 : Forces 14 118 11 [1,3,0,0,9,8,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60631⟩, step60632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60633⟩, step60634⟩, True.intro⟩, step60635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32350 : Forces 14 118 11 [1,3,0,0,9,8,6,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step17443 : Forces 14 118 10 [1,3,0,0,9,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32345⟩, step32346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32347⟩, step32348⟩, step32349⟩, step32350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32351 : Forces 14 118 11 [1,3,0,0,0,8,6,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c44f34518828c2),(2,p 0x6db54a4a04a4e3cd24418820c2),(2,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step32352 : Forces 14 118 11 [1,3,10,0,0,8,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step60636 : Forces 14 118 12 [1,3,0,10,0,8,6,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step60637 : Forces 14 118 12 [1,3,11,10,0,8,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step60638 : Forces 14 118 12 [1,3,0,10,11,8,6,9,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step104607 : Forces 14 118 13 [1,3,0,10,0,8,6,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104608 : Forces 14 118 13 [1,3,12,10,0,8,6,9,11,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step104609 : Forces 14 118 13 [1,3,0,10,12,8,6,9,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step104610 : Forces 14 118 13 [1,3,0,10,0,8,6,9,11,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step144504 : Forces 14 118 14 [1,3,0,10,0,8,6,9,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step144505 : Forces 14 118 14 [1,3,13,10,0,8,6,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144506 : Forces 14 118 14 [1,3,0,10,13,8,6,9,11,0,12,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step144507 : Forces 14 118 14 [1,3,0,10,0,8,6,9,11,13,12,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step104611 : Forces 14 118 13 [1,3,0,10,0,8,6,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step144504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144505⟩, True.intro⟩, step144506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60639 : Forces 14 118 12 [1,3,0,10,0,8,6,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104608⟩, True.intro⟩, step104609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104610⟩, step104611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104612 : Forces 14 118 13 [1,3,0,10,0,8,6,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104613 : Forces 14 118 13 [1,3,12,10,0,8,6,9,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104614 : Forces 14 118 13 [1,3,0,10,12,8,6,9,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step104615 : Forces 14 118 13 [1,3,0,10,0,8,6,9,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step104616 : Forces 14 118 13 [1,3,0,10,0,8,6,9,0,11,12,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step60640 : Forces 14 118 12 [1,3,0,10,0,8,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104613⟩, True.intro⟩, step104614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104615⟩, True.intro⟩, step104616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104617 : Forces 14 118 13 [1,3,0,10,0,8,6,9,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104618 : Forces 14 118 13 [1,3,12,10,0,8,6,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step104619 : Forces 14 118 13 [1,3,0,10,12,8,6,9,0,0,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x36a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step144508 : Forces 14 118 14 [1,3,0,10,0,8,6,9,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step144509 : Forces 14 118 14 [1,3,13,10,0,8,6,9,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144510 : Forces 14 118 14 [1,3,0,10,13,8,6,9,12,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144511 : Forces 14 118 14 [1,3,0,10,0,8,6,9,12,13,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step104620 : Forces 14 118 13 [1,3,0,10,0,8,6,9,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step144508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144509⟩, True.intro⟩, step144510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104621 : Forces 14 118 13 [1,3,0,10,0,8,6,9,0,12,11,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step60641 : Forces 14 118 12 [1,3,0,10,0,8,6,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step104617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104618⟩, True.intro⟩, step104619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104620⟩, step104621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32353 : Forces 14 118 11 [1,3,0,10,0,8,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60637⟩, True.intro⟩, step60638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60639⟩, step60640⟩, step60641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60642 : Forces 14 118 12 [1,3,0,0,10,8,6,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step60643 : Forces 14 118 12 [1,3,11,0,10,8,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step60644 : Forces 14 118 12 [1,3,0,11,10,8,6,9,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step60645 : Forces 14 118 12 [1,3,0,0,10,8,6,9,11,0,0,5,2] [] Required := by
  refine priced 5003 [(165,p 0x36d9aa48d5206a8e2d4614a2933c718838c2),(55,p 0x1b6cd5245a90294714a3113c618830c2),(604,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step104622 : Forces 14 118 13 [1,3,0,0,10,8,6,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104623 : Forces 14 118 13 [1,3,12,0,10,8,6,9,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104624 : Forces 14 118 13 [1,3,0,12,10,8,6,9,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step104625 : Forces 14 118 13 [1,3,0,0,10,8,6,9,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step104626 : Forces 14 118 13 [1,3,0,0,10,8,6,9,0,11,12,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step60646 : Forces 14 118 12 [1,3,0,0,10,8,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104623⟩, step104624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104625⟩, True.intro⟩, step104626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60647 : Forces 14 118 12 [1,3,0,0,10,8,6,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32354 : Forces 14 118 11 [1,3,0,0,10,8,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60643⟩, step60644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60645⟩, step60646⟩, step60647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60648 : Forces 14 118 12 [1,3,0,0,0,8,6,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step60649 : Forces 14 118 12 [1,3,11,0,0,8,6,9,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step104627 : Forces 14 118 13 [1,3,0,11,0,8,6,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104628 : Forces 14 118 13 [1,3,12,11,0,8,6,9,10,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104629 : Forces 14 118 13 [1,3,0,11,12,8,6,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step104630 : Forces 14 118 13 [1,3,0,11,0,8,6,9,10,12,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad42d6922394824418820c2),(417,p 0x1b356a1e314824418820c2),(417,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step104631 : Forces 14 118 13 [1,3,0,11,0,8,6,9,10,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60650 : Forces 14 118 12 [1,3,0,11,0,8,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step104627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104628⟩, True.intro⟩, step104629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104630⟩, step104631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60651 : Forces 14 118 12 [1,3,0,0,11,8,6,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step60652 : Forces 14 118 12 [1,3,0,0,0,8,6,9,10,11,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a85ad244d24418820c2),(834,p 0x3662d444d24418820c2)] ?_
  decide +kernel

theorem step60653 : Forces 14 118 12 [1,3,0,0,0,8,6,9,10,0,11,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x6cb524529044d24418820c2),(556,p 0x2e52923cb1c318818c2),(555,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step32355 : Forces 14 118 11 [1,3,0,0,0,8,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60649⟩, step60650⟩, step60651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60652⟩, step60653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60654 : Forces 14 118 12 [1,3,0,0,0,8,6,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step60655 : Forces 14 118 12 [1,3,11,0,0,8,6,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step104632 : Forces 14 118 13 [1,3,0,11,0,8,6,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104633 : Forces 14 118 13 [1,3,12,11,0,8,6,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104634 : Forces 14 118 13 [1,3,0,11,12,8,6,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step104635 : Forces 14 118 13 [1,3,0,11,0,8,6,9,12,10,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a22394824418820c2),(2,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step104636 : Forces 14 118 13 [1,3,0,11,0,8,6,9,0,10,12,5,2] [] Required := by
  refine priced 10002 [(833,p 0x5ca4a04a4e252622394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step60656 : Forces 14 118 12 [1,3,0,11,0,8,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104633⟩, True.intro⟩, step104634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104635⟩, True.intro⟩, step104636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104637 : Forces 14 118 13 [1,3,0,0,11,8,6,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104638 : Forces 14 118 13 [1,3,12,0,11,8,6,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104639 : Forces 14 118 13 [1,3,0,12,11,8,6,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step104640 : Forces 14 118 13 [1,3,0,0,11,8,6,9,12,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab50d24418820c2)] ?_
  decide +kernel

theorem step104641 : Forces 14 118 13 [1,3,0,0,11,8,6,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60657 : Forces 14 118 12 [1,3,0,0,11,8,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104638⟩, step104639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104640⟩, True.intro⟩, step104641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60658 : Forces 14 118 12 [1,3,0,0,0,8,6,9,11,10,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a85ad244d24418820c2),(834,p 0x3662d444d24418820c2)] ?_
  decide +kernel

theorem step60659 : Forces 14 118 12 [1,3,0,0,0,8,6,9,0,10,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0xb94940949c4a4c44d24418820c2),(666,p 0x54a4a04a4e3cd24418820c2),(667,p 0x2a4a503cb1c318818c2)] ?_
  decide +kernel

theorem step32356 : Forces 14 118 11 [1,3,0,0,0,8,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60655⟩, step60656⟩, step60657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60658⟩, True.intro⟩, step60659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32357 : Forces 14 118 11 [1,3,0,0,0,8,6,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step17444 : Forces 14 118 10 [1,3,0,0,0,8,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32352⟩, step32353⟩, step32354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32355⟩, step32356⟩, step32357⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
