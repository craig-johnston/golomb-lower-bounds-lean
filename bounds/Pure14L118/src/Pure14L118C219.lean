import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27848 : Forces 14 118 11 [1,3,0,0,0,5,0,6,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27849 : Forces 14 118 11 [1,3,10,0,0,5,0,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step51413 : Forces 14 118 12 [1,3,0,10,0,5,0,6,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step51414 : Forces 14 118 12 [1,3,11,10,0,5,0,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step51415 : Forces 14 118 12 [1,3,0,10,11,5,0,6,8,0,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step51416 : Forces 14 118 12 [1,3,0,10,0,5,11,6,8,0,0,7,2] [] Required := by
  refine priced 9996 [(270,p 0x36d9aa48d5205a8e29462649483c618830c2),(901,p 0xdb25a9229481e314824418820c2),(180,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step51417 : Forces 14 118 12 [1,3,0,10,0,5,0,6,8,11,0,7,2] [] Required := by
  refine priced 10003 [(208,p 0x366ad435691ab41528e626414834618830c2),(313,p 0x366ad435691ab41528e622414834618830c2),(417,p 0x1b356a16b49324e61a314824418820c2),(208,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step90344 : Forces 14 118 13 [1,3,0,10,0,5,0,6,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90345 : Forces 14 118 13 [1,3,12,10,0,5,0,6,8,0,11,7,2] [] Required := by
  refine priced 50 [(1,p 0xd9aa48d520a9273131ca40c51862883142),(1,p 0xd9aa48d520a92731118a40c51862883142),(6,p 0x17294914a41320e61a3148)] ?_
  decide +kernel

theorem step90346 : Forces 14 118 13 [1,3,0,10,12,5,0,6,8,0,11,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step90347 : Forces 14 118 13 [1,3,0,10,0,5,12,6,8,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step90348 : Forces 14 118 13 [1,3,0,10,0,5,0,6,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step51418 : Forces 14 118 12 [1,3,0,10,0,5,0,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step90344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90345⟩, True.intro⟩, step90346⟩, True.intro⟩, step90347⟩, True.intro⟩, True.intro⟩, step90348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27850 : Forces 14 118 11 [1,3,0,10,0,5,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step51413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51414⟩, True.intro⟩, step51415⟩, True.intro⟩, step51416⟩, True.intro⟩, True.intro⟩, step51417⟩, step51418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27851 : Forces 14 118 11 [1,3,0,0,10,5,0,6,8,0,0,7,2] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612729134618830c2),(666,p 0x1b294a1073891c318818c2)] ?_
  decide +kernel

theorem step27852 : Forces 14 118 11 [1,3,0,0,0,5,10,6,8,0,0,7,2] [] Required := by
  refine priced 10003 [(60,p 0x6db35491aa40d51c6a8c5d33c718838c2),(121,p 0x6db35491aa40b51c528c5533c718838c2),(60,p 0x6db35491aa40b51c528c5533c618830c2),(904,p 0x1b6ca52452903cd24418820c2),(361,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step27853 : Forces 14 118 11 [1,3,0,0,0,5,0,6,8,10,0,7,2] [] Required := by
  refine priced 10003 [(312,p 0x6cd5a86ad235682e51cc4d134618830c2),(313,p 0x6cd5a86ad235682a51cc44d34618830c2),(313,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step51419 : Forces 14 118 12 [1,3,0,0,0,5,0,6,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step51420 : Forces 14 118 12 [1,3,11,0,0,5,0,6,8,0,10,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step90349 : Forces 14 118 13 [1,3,0,11,0,5,0,6,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step134660 : Forces 14 118 14 [1,3,12,11,0,5,0,6,8,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step134661 : Forces 14 118 14 [1,3,12,11,13,5,0,6,8,0,10,7,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939439c8),(370,p 0xa52839ce),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step134662 : Forces 14 118 14 [1,3,12,11,0,5,13,6,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step134663 : Forces 14 118 14 [1,3,12,11,0,5,0,6,8,13,10,7,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step90350 : Forces 14 118 13 [1,3,12,11,0,5,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step134660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134661⟩, True.intro⟩, step134662⟩, True.intro⟩, True.intro⟩, step134663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90351 : Forces 14 118 13 [1,3,0,11,12,5,0,6,8,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step90352 : Forces 14 118 13 [1,3,0,11,0,5,12,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step90353 : Forces 14 118 13 [1,3,0,11,0,5,0,6,8,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51421 : Forces 14 118 12 [1,3,0,11,0,5,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step90349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90350⟩, True.intro⟩, step90351⟩, True.intro⟩, step90352⟩, True.intro⟩, True.intro⟩, step90353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51422 : Forces 14 118 12 [1,3,0,0,11,5,0,6,8,0,10,7,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(333,p 0xa52888e73091c318818c2),(333,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step51423 : Forces 14 118 12 [1,3,0,0,0,5,11,6,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step51424 : Forces 14 118 12 [1,3,0,0,0,5,0,6,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27854 : Forces 14 118 11 [1,3,0,0,0,5,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step51419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51420⟩, step51421⟩, step51422⟩, True.intro⟩, step51423⟩, True.intro⟩, True.intro⟩, step51424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14685 : Forces 14 118 10 [1,3,0,0,0,5,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step27848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27849⟩, step27850⟩, step27851⟩, True.intro⟩, step27852⟩, True.intro⟩, True.intro⟩, step27853⟩, step27854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7065 : Forces 14 118 9 [1,3,0,0,0,5,0,6,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14685
  decide +kernel

theorem step27855 : Forces 14 118 11 [1,3,0,0,0,5,0,6,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step51425 : Forces 14 118 12 [1,3,10,0,0,5,0,6,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step51426 : Forces 14 118 12 [1,3,10,11,0,5,0,6,0,8,0,7,2] [] Required := by
  refine priced 10002 [(59,p 0x366ad46cd4a0a9473111ca40c51862883142),(235,p 0x366ad464b4a0a9273111ca40c51862883142),(177,p 0x366ad454a4a0890730f18a40c51852882942),(1529,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step90354 : Forces 14 118 13 [1,3,10,0,11,5,0,6,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step90355 : Forces 14 118 13 [1,3,10,12,11,5,0,6,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step90356 : Forces 14 118 13 [1,3,10,0,11,5,12,6,0,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step90357 : Forces 14 118 13 [1,3,10,0,11,5,0,6,12,8,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step90358 : Forces 14 118 13 [1,3,10,0,11,5,0,6,0,8,12,7,2] [] Required := by
  refine priced 5000 [(769,p 0x5ca4a0890730739468841842082102),(385,p 0x2a4a504473982108)] ?_
  decide +kernel

theorem step51427 : Forces 14 118 12 [1,3,10,0,11,5,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step90354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step90355⟩, True.intro⟩, True.intro⟩, step90356⟩, True.intro⟩, step90357⟩, True.intro⟩, step90358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51428 : Forces 14 118 12 [1,3,10,0,0,5,11,6,0,8,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step90359 : Forces 14 118 13 [1,3,10,0,0,5,0,6,11,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step90360 : Forces 14 118 13 [1,3,10,12,0,5,0,6,11,8,0,7,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step90361 : Forces 14 118 13 [1,3,10,0,12,5,0,6,11,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step90362 : Forces 14 118 13 [1,3,10,0,0,5,12,6,11,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step90363 : Forces 14 118 13 [1,3,10,0,0,5,0,6,11,8,12,7,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step51429 : Forces 14 118 12 [1,3,10,0,0,5,0,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step90359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step90360⟩, step90361⟩, True.intro⟩, step90362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51430 : Forces 14 118 12 [1,3,10,0,0,5,0,6,0,8,11,7,2] [] Required := by
  refine priced 10001 [(588,p 0xb94941320e61e68841842082102),(588,p 0xb94941120e61a58841842082102),(589,p 0xa94941120e61a58841842082102),(588,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step27856 : Forces 14 118 11 [1,3,10,0,0,5,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step51425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51426⟩, step51427⟩, True.intro⟩, step51428⟩, True.intro⟩, step51429⟩, True.intro⟩, step51430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27857 : Forces 14 118 11 [1,3,0,10,0,5,0,6,0,8,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step51431 : Forces 14 118 12 [1,3,0,0,10,5,0,6,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51432 : Forces 14 118 12 [1,3,11,0,10,5,0,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51433 : Forces 14 118 12 [1,3,0,11,10,5,0,6,0,8,0,7,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(555,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step51434 : Forces 14 118 12 [1,3,0,0,10,5,11,6,0,8,0,7,2] [] Required := by
  refine priced 10004 [(213,p 0x366ad46cd4a05a4e292614929134618830c2),(1135,p 0xd9ab515292812938d24418820c2),(70,p 0x6cb5a8a9494091c318818c2),(142,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step51435 : Forces 14 118 12 [1,3,0,0,10,5,0,6,11,8,0,7,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step90364 : Forces 14 118 13 [1,3,0,0,10,5,0,6,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step90365 : Forces 14 118 13 [1,3,12,0,10,5,0,6,0,8,11,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step90366 : Forces 14 118 13 [1,3,0,12,10,5,0,6,0,8,11,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd4a0a94730939441c834618830c2),(416,p 0x2e525044839841ca24418820c2),(417,p 0x2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step90367 : Forces 14 118 13 [1,3,0,0,10,5,12,6,0,8,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step90368 : Forces 14 118 13 [1,3,0,0,10,5,0,6,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step51436 : Forces 14 118 12 [1,3,0,0,10,5,0,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step90364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90365⟩, step90366⟩, True.intro⟩, True.intro⟩, step90367⟩, True.intro⟩, step90368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27858 : Forces 14 118 11 [1,3,0,0,10,5,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step51431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51432⟩, step51433⟩, True.intro⟩, True.intro⟩, step51434⟩, True.intro⟩, step51435⟩, True.intro⟩, step51436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27859 : Forces 14 118 11 [1,3,0,0,0,5,10,6,0,8,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step27860 : Forces 14 118 11 [1,3,0,0,0,5,0,6,10,8,0,7,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step27861 : Forces 14 118 11 [1,3,0,0,0,5,0,6,0,8,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x1729282241cc3cd24418820c2),(1,p 0x1729282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step14686 : Forces 14 118 10 [1,3,0,0,0,5,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step27855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27856⟩, step27857⟩, step27858⟩, True.intro⟩, step27859⟩, True.intro⟩, step27860⟩, True.intro⟩, step27861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7066 : Forces 14 118 9 [1,3,0,0,0,5,0,6,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14686
  decide +kernel

theorem step27862 : Forces 14 118 11 [1,3,0,0,0,5,0,6,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step27863 : Forces 14 118 11 [1,3,10,0,0,5,0,6,0,0,8,7,2] [] Required := by
  refine priced 10002 [(667,p 0x36b94941120e61a68841842082102),(666,p 0x2e99294111ce61a58841842082102),(1334,p 0x2e99294111ce61a2108),(1333,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step51437 : Forces 14 118 12 [1,3,0,10,0,5,0,6,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51438 : Forces 14 118 12 [1,3,11,10,0,5,0,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step90369 : Forces 14 118 13 [1,3,0,10,11,5,0,6,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step90370 : Forces 14 118 13 [1,3,12,10,11,5,0,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90371 : Forces 14 118 13 [1,3,0,10,11,5,12,6,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90372 : Forces 14 118 13 [1,3,0,10,11,5,0,6,12,0,8,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step134664 : Forces 14 118 14 [1,3,0,10,11,5,0,6,0,12,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step134665 : Forces 14 118 14 [1,3,13,10,11,5,0,6,0,12,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134666 : Forces 14 118 14 [1,3,0,10,11,5,13,6,0,12,8,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step134667 : Forces 14 118 14 [1,3,0,10,11,5,0,6,13,12,8,7,2] [] Required := by
  refine priced 51 [(1,p 0xa94730939441c834618830c2),(3,p 0xa92730839441c834618830c2),(1,p 0x44839839ca1c318818c2)] ?_
  decide +kernel

theorem step90373 : Forces 14 118 13 [1,3,0,10,11,5,0,6,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step134664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134666⟩, True.intro⟩, step134667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51439 : Forces 14 118 12 [1,3,0,10,11,5,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step90369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90371⟩, True.intro⟩, step90372⟩, step90373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51440 : Forces 14 118 12 [1,3,0,10,0,5,11,6,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step51441 : Forces 14 118 12 [1,3,0,10,0,5,0,6,11,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step90374 : Forces 14 118 13 [1,3,0,10,0,5,0,6,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step90375 : Forces 14 118 13 [1,3,12,10,0,5,0,6,0,11,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90376 : Forces 14 118 13 [1,3,0,10,12,5,0,6,0,11,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step90377 : Forces 14 118 13 [1,3,0,10,0,5,12,6,0,11,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90378 : Forces 14 118 13 [1,3,0,10,0,5,0,6,12,11,8,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51442 : Forces 14 118 12 [1,3,0,10,0,5,0,6,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step90374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90375⟩, True.intro⟩, step90376⟩, True.intro⟩, step90377⟩, True.intro⟩, step90378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27864 : Forces 14 118 11 [1,3,0,10,0,5,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step51437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51438⟩, True.intro⟩, step51439⟩, True.intro⟩, step51440⟩, True.intro⟩, step51441⟩, step51442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27865 : Forces 14 118 11 [1,3,0,0,10,5,0,6,0,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step27866 : Forces 14 118 11 [1,3,0,0,0,5,10,6,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step51443 : Forces 14 118 12 [1,3,0,0,0,5,0,6,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step51444 : Forces 14 118 12 [1,3,11,0,0,5,0,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step90379 : Forces 14 118 13 [1,3,0,11,0,5,0,6,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90380 : Forces 14 118 13 [1,3,12,11,0,5,0,6,10,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90381 : Forces 14 118 13 [1,3,0,11,12,5,0,6,10,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step90382 : Forces 14 118 13 [1,3,0,11,0,5,12,6,10,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90383 : Forces 14 118 13 [1,3,0,11,0,5,0,6,10,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51445 : Forces 14 118 12 [1,3,0,11,0,5,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step90379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90380⟩, True.intro⟩, step90381⟩, True.intro⟩, step90382⟩, True.intro⟩, True.intro⟩, step90383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51446 : Forces 14 118 12 [1,3,0,0,11,5,0,6,10,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step51447 : Forces 14 118 12 [1,3,0,0,0,5,11,6,10,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step51448 : Forces 14 118 12 [1,3,0,0,0,5,0,6,10,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27867 : Forces 14 118 11 [1,3,0,0,0,5,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step51443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51444⟩, step51445⟩, step51446⟩, True.intro⟩, step51447⟩, True.intro⟩, True.intro⟩, step51448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27868 : Forces 14 118 11 [1,3,0,0,0,5,0,6,0,10,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x1729282241cc3cd24418820c2),(1,p 0x1729282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step14687 : Forces 14 118 10 [1,3,0,0,0,5,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step27862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27863⟩, step27864⟩, step27865⟩, True.intro⟩, step27866⟩, True.intro⟩, step27867⟩, step27868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7067 : Forces 14 118 9 [1,3,0,0,0,5,0,6,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step14687
  decide +kernel

theorem step3111 : Forces 14 118 8 [1,3,0,0,0,5,0,0,6,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa49cc44f34518828c2),(2,p 0x6db6ca524aa641cc3cd24418820c2),(2,p 0x1b6ca5289a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3112 : Forces 14 118 8 [1,3,7,0,0,5,0,0,6,0,0,0,2] [] Required := by
  refine priced 9997 [(222,p 0x36db66a9265528e62678e41862083102),(222,p 0x36db66a925d528e62678c41862083102),(667,p 0x36dae52924d11ce61a48841842082102),(222,p 0xdb6b94a4934473986922106),(889,p 0x36caa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step7068 : Forces 14 118 9 [1,3,0,7,0,5,0,0,6,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a925d524e622394834518828c2),(2,p 0x36db6529255320e61e314824418820c2),(2,p 0x36d94a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7069 : Forces 14 118 9 [1,3,8,7,0,5,0,0,6,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1b6db35492ea94730f18a40c51862883142),(1,p 0x36d94a513447398314a)] ?_
  decide +kernel

theorem step7070 : Forces 14 118 9 [1,3,0,7,8,5,0,0,6,0,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0x1b6db35492ea92730839439c834518828c2),(217,p 0x1b6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step7071 : Forces 14 118 9 [1,3,0,7,0,5,8,0,6,0,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step7072 : Forces 14 118 9 [1,3,0,7,0,5,0,8,6,0,0,0,2] [] Required := by
  refine priced 10002 [(357,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db354916a41524e622394834618830c2),(238,p 0x1b6db2d4914a41324e61a314824418820c2),(381,p 0xdb6b94a49320e61a314824418820c2),(500,p 0x325ad6)] ?_
  decide +kernel

theorem step7073 : Forces 14 118 9 [1,3,0,7,0,5,0,0,6,8,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd5a86ad25d528e622394834518828c2),(1,p 0x1b6cd5a86ad25d524e61e314834518828c2)] ?_
  decide +kernel

theorem step14688 : Forces 14 118 10 [1,3,0,7,0,5,0,0,6,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14689 : Forces 14 118 10 [1,3,9,7,0,5,0,0,6,0,8,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492ea9273111ca40c51852882942),(62,p 0xd9ac59b2d492a99073111ca40a51852882942),(27,p 0xd9ac59b2d492a990730f18a40a51852882942),(418,p 0x1b358b365a9255320e61e3148),(27,p 0x1b358b365a924d31ce61e3148),(10,p 0x6cd62c62944d11ce61a3148),(99,p 0x6cd62c5a944d11ce61a2948),(275,p 0x1b358b14a513447398314a),(89,p 0x6cd62c52944c839c314a),(10,p 0x6cd62c529444839c294a),(179,p 0x366b1644739c294a)] ?_
  decide +kernel

theorem step14690 : Forces 14 118 10 [1,3,0,7,9,5,0,0,6,0,8,0,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ac59b35492ea92730839439c834518828c2),(217,p 0xd9ac58a5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step14691 : Forces 14 118 10 [1,3,0,7,0,5,9,0,6,0,8,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step14692 : Forces 14 118 10 [1,3,0,7,0,5,0,9,6,0,8,0,2] [] Required := by
  refine priced 10000 [(394,p 0xd9ac59b35491aa41728e626414834618830c2),(78,p 0xd9ac59b354916a41324e622394834518828c2),(79,p 0xd9ac59b354916a41324e61e39482c518828c2),(630,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step14693 : Forces 14 118 10 [1,3,0,7,0,5,0,0,6,9,8,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27869 : Forces 14 118 11 [1,3,0,7,0,5,0,0,6,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step27870 : Forces 14 118 11 [1,3,10,7,0,5,0,0,6,0,8,9,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step27871 : Forces 14 118 11 [1,3,0,7,10,5,0,0,6,0,8,9,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step90384 : Forces 14 118 13 [1,3,0,7,0,5,10,0,6,0,8,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90385 : Forces 14 118 13 [1,3,12,7,0,5,10,0,6,0,8,9,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step90386 : Forces 14 118 13 [1,3,0,7,12,5,10,0,6,0,8,9,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step90387 : Forces 14 118 13 [1,3,0,7,0,5,10,12,6,0,8,9,2] [] Required := by
  refine priced 9997 [(270,p 0xd9aa48d5205a8e29462649483c618830c2),(676,p 0x365a9229481e314824418820c2),(405,p 0x1729491e314824418820c2)] ?_
  decide +kernel

theorem step90388 : Forces 14 118 13 [1,3,0,7,0,5,10,0,6,12,8,9,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step51449 : Forces 14 118 12 [1,3,0,7,0,5,10,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step90384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90385⟩, True.intro⟩, step90386⟩, True.intro⟩, True.intro⟩, step90387⟩, True.intro⟩, step90388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27872 : Forces 14 118 11 [1,3,0,7,0,5,10,0,6,0,8,9,2] [] Required := by
  refine advance 11 13 ?_ step51449
  decide +kernel

theorem step90389 : Forces 14 118 13 [1,3,0,7,0,5,0,10,6,0,8,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90390 : Forces 14 118 13 [1,3,12,7,0,5,0,10,6,0,8,9,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step90391 : Forces 14 118 13 [1,3,0,7,12,5,0,10,6,0,8,9,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step90392 : Forces 14 118 13 [1,3,0,7,0,5,12,10,6,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step90393 : Forces 14 118 13 [1,3,0,7,0,5,0,10,6,12,8,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51450 : Forces 14 118 12 [1,3,0,7,0,5,0,10,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step90389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90390⟩, True.intro⟩, step90391⟩, True.intro⟩, step90392⟩, True.intro⟩, True.intro⟩, step90393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27873 : Forces 14 118 11 [1,3,0,7,0,5,0,10,6,0,8,9,2] [] Required := by
  refine advance 11 13 ?_ step51450
  decide +kernel

theorem step27874 : Forces 14 118 11 [1,3,0,7,0,5,0,0,6,10,8,9,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step14694 : Forces 14 118 10 [1,3,0,7,0,5,0,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step27869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27870⟩, True.intro⟩, step27871⟩, True.intro⟩, step27872⟩, step27873⟩, True.intro⟩, step27874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7074 : Forces 14 118 9 [1,3,0,7,0,5,0,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step14688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14689⟩, True.intro⟩, step14690⟩, True.intro⟩, step14691⟩, step14692⟩, True.intro⟩, step14693⟩, True.intro⟩, step14694⟩, True.intro⟩
  decide +kernel

theorem step14695 : Forces 14 118 10 [1,3,0,7,0,5,0,0,6,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step14696 : Forces 14 118 10 [1,3,9,7,0,5,0,0,6,0,0,8,2] [] Required := by
  refine priced 10000 [(674,p 0x6db35492a992730f1ca40c51862883142),(169,p 0x36b94a493447398314a),(449,p 0x36b94a493447398294a),(169,p 0x36a94a493447398294a),(337,p 0x2ea94a493447398294a),(449,p 0x2ea94a4913c7398294a),(169,p 0xb94a5113c7398294a)] ?_
  decide +kernel

theorem step14697 : Forces 14 118 10 [1,3,0,7,9,5,0,0,6,0,0,8,2] [] Required := by
  refine priced 10002 [(152,p 0x6db35492ea92730939449c83c718838c2),(757,p 0x6db35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step51451 : Forces 14 118 12 [1,3,0,7,0,5,9,0,6,0,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51452 : Forces 14 118 12 [1,3,11,7,0,5,9,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step51453 : Forces 14 118 12 [1,3,0,7,11,5,9,0,6,0,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step51454 : Forces 14 118 12 [1,3,0,7,0,5,9,11,6,0,0,8,2] [] Required := by
  refine priced 9996 [(270,p 0x36d9aa48d5205a8e29462649483c618830c2),(901,p 0xdb25a9229481e314824418820c2),(180,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step51455 : Forces 14 118 12 [1,3,0,7,0,5,9,0,6,11,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e29061e394834518828c2)] ?_
  decide +kernel

theorem step90394 : Forces 14 118 13 [1,3,0,7,0,5,9,0,6,0,11,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90395 : Forces 14 118 13 [1,3,12,7,0,5,9,0,6,0,11,8,2] [] Required := by
  refine collision 2 4 10 12 19 ?_
  decide +kernel

theorem step90396 : Forces 14 118 13 [1,3,0,7,12,5,9,0,6,0,11,8,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step90397 : Forces 14 118 13 [1,3,0,7,0,5,9,12,6,0,11,8,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step90398 : Forces 14 118 13 [1,3,0,7,0,5,9,0,6,12,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51456 : Forces 14 118 12 [1,3,0,7,0,5,9,0,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step90394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90395⟩, True.intro⟩, step90396⟩, True.intro⟩, True.intro⟩, step90397⟩, True.intro⟩, step90398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27875 : Forces 14 118 11 [1,3,0,7,0,5,9,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step51451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51452⟩, True.intro⟩, step51453⟩, True.intro⟩, True.intro⟩, step51454⟩, True.intro⟩, step51455⟩, step51456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14698 : Forces 14 118 10 [1,3,0,7,0,5,9,0,6,0,0,8,2] [] Required := by
  refine advance 11 13 ?_ step27875
  decide +kernel

theorem step14699 : Forces 14 118 10 [1,3,0,7,0,5,0,9,6,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa41528e626414834618830c2),(238,p 0x6d92d4914a41324e61a314824418820c2),(476,p 0x6d7294914a41320e61a314824418820c2),(953,p 0x5ad6)] ?_
  decide +kernel

theorem step14700 : Forces 14 118 10 [1,3,0,7,0,5,0,0,6,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d528e61e394834518828c2)] ?_
  decide +kernel

theorem step51457 : Forces 14 118 12 [1,3,0,7,0,5,0,0,6,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step51458 : Forces 14 118 12 [1,3,11,7,0,5,0,0,6,0,9,8,2] [] Required := by
  refine priced 10000 [(263,p 0x1b35492e992730f1ca40c51862883142),(1579,p 0x2e5a924d11ce61a2948),(1053,p 0x14a513447398314a)] ?_
  decide +kernel

theorem step51459 : Forces 14 118 12 [1,3,0,7,11,5,0,0,6,0,9,8,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step90399 : Forces 14 118 13 [1,3,0,7,0,5,11,0,6,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90400 : Forces 14 118 13 [1,3,12,7,0,5,11,0,6,0,9,8,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step90401 : Forces 14 118 13 [1,3,0,7,12,5,11,0,6,0,9,8,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step134668 : Forces 14 118 14 [1,3,0,7,0,5,11,12,6,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134669 : Forces 14 118 14 [1,3,13,7,0,5,11,12,6,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step134670 : Forces 14 118 14 [1,3,0,7,13,5,11,12,6,0,9,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step134671 : Forces 14 118 14 [1,3,0,7,0,5,11,12,6,13,9,8,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step90402 : Forces 14 118 13 [1,3,0,7,0,5,11,12,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step134668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134669⟩, True.intro⟩, step134670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90403 : Forces 14 118 13 [1,3,0,7,0,5,11,0,6,12,9,8,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step51460 : Forces 14 118 12 [1,3,0,7,0,5,11,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step90399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90400⟩, True.intro⟩, step90401⟩, True.intro⟩, True.intro⟩, step90402⟩, True.intro⟩, step90403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51461 : Forces 14 118 12 [1,3,0,7,0,5,0,11,6,0,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step51462 : Forces 14 118 12 [1,3,0,7,0,5,0,0,6,11,9,8,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step27876 : Forces 14 118 11 [1,3,0,7,0,5,0,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step51457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51458⟩, True.intro⟩, step51459⟩, True.intro⟩, step51460⟩, step51461⟩, True.intro⟩, step51462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14701 : Forces 14 118 10 [1,3,0,7,0,5,0,0,6,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step27876
  decide +kernel

theorem step7075 : Forces 14 118 9 [1,3,0,7,0,5,0,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step14695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14696⟩, True.intro⟩, step14697⟩, True.intro⟩, step14698⟩, step14699⟩, True.intro⟩, step14700⟩, step14701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3113 : Forces 14 118 8 [1,3,0,7,0,5,0,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step7068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7069⟩, True.intro⟩, step7070⟩, True.intro⟩, step7071⟩, step7072⟩, True.intro⟩, step7073⟩, step7074⟩, step7075⟩, True.intro⟩
  decide +kernel

theorem step3114 : Forces 14 118 8 [1,3,0,0,7,5,0,0,6,0,0,0,2] [] Required := by
  refine priced 10002 [(103,p 0x36db66a926d528e612728f34618830c2),(171,p 0x36db66a925d524e612728f34618830c2),(377,p 0x36db66a925d524e612728f34518828c2),(171,p 0x36db66a925d324e612728f34518828c2),(205,p 0x36dae52924cf1ce60e72891c318818c2),(206,p 0x6db294a2678e73091c318818c2),(137,p 0x325ad6)] ?_
  decide +kernel

end Pure14L118
