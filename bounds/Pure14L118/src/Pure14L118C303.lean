import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29553 : Forces 14 118 11 [1,3,0,0,0,7,0,5,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29554 : Forces 14 118 11 [1,3,10,0,0,7,0,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step54526 : Forces 14 118 12 [1,3,0,10,0,7,0,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step54527 : Forces 14 118 12 [1,3,11,10,0,7,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step54528 : Forces 14 118 12 [1,3,0,10,11,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step94507 : Forces 14 118 13 [1,3,0,10,0,7,11,5,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step94508 : Forces 14 118 13 [1,3,12,10,0,7,11,5,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step94509 : Forces 14 118 13 [1,3,0,10,12,7,11,5,9,0,0,6,2] [] Required := by
  refine priced 10002 [(625,p 0x6db35491aa40a51c528c34618830c2),(417,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step94510 : Forces 14 118 13 [1,3,0,10,0,7,11,5,9,12,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94511 : Forces 14 118 13 [1,3,0,10,0,7,11,5,9,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step54529 : Forces 14 118 12 [1,3,0,10,0,7,11,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step94507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94508⟩, True.intro⟩, step94509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94510⟩, step94511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94512 : Forces 14 118 13 [1,3,0,10,0,7,0,5,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step94513 : Forces 14 118 13 [1,3,12,10,0,7,0,5,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step94514 : Forces 14 118 13 [1,3,0,10,12,7,0,5,9,11,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0xd9ab50d5a46ad054939841ca34618830c2)] ?_
  decide +kernel

theorem step94515 : Forces 14 118 13 [1,3,0,10,0,7,12,5,9,11,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94516 : Forces 14 118 13 [1,3,0,10,0,7,0,5,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step54530 : Forces 14 118 12 [1,3,0,10,0,7,0,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step94512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94513⟩, True.intro⟩, step94514⟩, True.intro⟩, step94515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94517 : Forces 14 118 13 [1,3,0,10,0,7,0,5,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94518 : Forces 14 118 13 [1,3,12,10,0,7,0,5,9,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce61a2948)] ?_
  decide +kernel

theorem step94519 : Forces 14 118 13 [1,3,0,10,12,7,0,5,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94520 : Forces 14 118 13 [1,3,0,10,0,7,12,5,9,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step94521 : Forces 14 118 13 [1,3,0,10,0,7,0,5,9,12,11,6,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step54531 : Forces 14 118 12 [1,3,0,10,0,7,0,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step94517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94518⟩, True.intro⟩, step94519⟩, True.intro⟩, step94520⟩, True.intro⟩, True.intro⟩, step94521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29555 : Forces 14 118 11 [1,3,0,10,0,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step54526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54527⟩, True.intro⟩, step54528⟩, True.intro⟩, step54529⟩, True.intro⟩, True.intro⟩, step54530⟩, step54531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54532 : Forces 14 118 12 [1,3,0,0,10,7,0,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step54533 : Forces 14 118 12 [1,3,11,0,10,7,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step54534 : Forces 14 118 12 [1,3,0,11,10,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step54535 : Forces 14 118 12 [1,3,0,0,10,7,11,5,9,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step54536 : Forces 14 118 12 [1,3,0,0,10,7,0,5,9,11,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step54537 : Forces 14 118 12 [1,3,0,0,10,7,0,5,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step29556 : Forces 14 118 11 [1,3,0,0,10,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step54532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54533⟩, step54534⟩, True.intro⟩, True.intro⟩, step54535⟩, True.intro⟩, True.intro⟩, step54536⟩, step54537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29557 : Forces 14 118 11 [1,3,0,0,0,7,10,5,9,0,0,6,2] [] Required := by
  refine priced 10002 [(1111,p 0x1b6cb524529044d24418820c2),(556,p 0x1b5ca524529044d24418820c2)] ?_
  decide +kernel

theorem step54538 : Forces 14 118 12 [1,3,0,0,0,7,0,5,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54539 : Forces 14 118 12 [1,3,11,0,0,7,0,5,9,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step54540 : Forces 14 118 12 [1,3,0,11,0,7,0,5,9,10,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad435691ab41528e626414834618830c2),(139,p 0x366ad435691ab41528e622394834618830c2),(277,p 0x1b356a16b49324e61a314824418820c2),(278,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step54541 : Forces 14 118 12 [1,3,0,0,11,7,0,5,9,10,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step54542 : Forces 14 118 12 [1,3,0,0,0,7,11,5,9,10,0,6,2] [] Required := by
  refine priced 33 [(1,p 0xd9ab50d5a46ad055134618830c2),(3,p 0x366ad43cd24418820c2),(1,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step54543 : Forces 14 118 12 [1,3,0,0,0,7,0,5,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step29558 : Forces 14 118 11 [1,3,0,0,0,7,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step54538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54539⟩, step54540⟩, step54541⟩, True.intro⟩, step54542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54544 : Forces 14 118 12 [1,3,0,0,0,7,0,5,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54545 : Forces 14 118 12 [1,3,11,0,0,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step94522 : Forces 14 118 13 [1,3,0,11,0,7,0,5,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94523 : Forces 14 118 13 [1,3,12,11,0,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step136899 : Forces 14 118 14 [1,3,0,11,12,7,0,5,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step136900 : Forces 14 118 14 [1,3,13,11,12,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136901 : Forces 14 118 14 [1,3,0,11,12,7,13,5,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step136902 : Forces 14 118 14 [1,3,0,11,12,7,0,5,9,13,10,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step94524 : Forces 14 118 13 [1,3,0,11,12,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step136899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136901⟩, True.intro⟩, True.intro⟩, step136902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136903 : Forces 14 118 14 [1,3,0,11,0,7,12,5,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136904 : Forces 14 118 14 [1,3,13,11,0,7,12,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136905 : Forces 14 118 14 [1,3,0,11,13,7,12,5,9,0,10,6,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step136906 : Forces 14 118 14 [1,3,0,11,0,7,12,5,9,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step94525 : Forces 14 118 13 [1,3,0,11,0,7,12,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step136903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136904⟩, True.intro⟩, step136905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94526 : Forces 14 118 13 [1,3,0,11,0,7,0,5,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54546 : Forces 14 118 12 [1,3,0,11,0,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step94522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94523⟩, True.intro⟩, step94524⟩, True.intro⟩, step94525⟩, True.intro⟩, True.intro⟩, step94526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54547 : Forces 14 118 12 [1,3,0,0,11,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step54548 : Forces 14 118 12 [1,3,0,0,0,7,11,5,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step54549 : Forces 14 118 12 [1,3,0,0,0,7,0,5,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29559 : Forces 14 118 11 [1,3,0,0,0,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step54544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54545⟩, step54546⟩, step54547⟩, True.intro⟩, step54548⟩, True.intro⟩, True.intro⟩, step54549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15915 : Forces 14 118 10 [1,3,0,0,0,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step29553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29554⟩, step29555⟩, step29556⟩, True.intro⟩, step29557⟩, True.intro⟩, True.intro⟩, step29558⟩, step29559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29560 : Forces 14 118 11 [1,3,0,0,0,7,0,5,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step54550 : Forces 14 118 12 [1,3,10,0,0,7,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step54551 : Forces 14 118 12 [1,3,10,11,0,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad454a4a0990730f18a40a51852882942),(1429,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step94527 : Forces 14 118 13 [1,3,10,0,11,7,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94528 : Forces 14 118 13 [1,3,10,12,11,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step174702 : Forces 14 118 16 [1,3,10,0,11,7,12,5,0,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174703 : Forces 14 118 16 [1,3,10,15,11,7,12,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step174704 : Forces 14 118 16 [1,3,10,0,11,7,12,5,15,9,0,6,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step174705 : Forces 14 118 16 [1,3,10,0,11,7,12,5,0,9,15,6,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step163124 : Forces 14 118 15 [1,3,10,0,11,7,12,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step174702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174704⟩, True.intro⟩, step174705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136907 : Forces 14 118 14 [1,3,10,0,11,7,12,5,0,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163124
  decide +kernel

theorem step94529 : Forces 14 118 13 [1,3,10,0,11,7,12,5,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136907
  decide +kernel

theorem step174706 : Forces 14 118 16 [1,3,10,0,11,7,0,5,12,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174707 : Forces 14 118 16 [1,3,10,15,11,7,0,5,12,9,0,6,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step181352 : Forces 14 118 17 [1,3,10,0,11,7,15,5,12,9,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181353 : Forces 14 118 17 [1,3,10,16,11,7,15,5,12,9,0,6,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step181354 : Forces 14 118 17 [1,3,10,0,11,7,15,5,12,9,16,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step174708 : Forces 14 118 16 [1,3,10,0,11,7,15,5,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step181352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174709 : Forces 14 118 16 [1,3,10,0,11,7,0,5,12,9,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step163125 : Forces 14 118 15 [1,3,10,0,11,7,0,5,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step174706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174707⟩, True.intro⟩, True.intro⟩, step174708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136908 : Forces 14 118 14 [1,3,10,0,11,7,0,5,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163125
  decide +kernel

theorem step94530 : Forces 14 118 13 [1,3,10,0,11,7,0,5,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136908
  decide +kernel

theorem step94531 : Forces 14 118 13 [1,3,10,0,11,7,0,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step54552 : Forces 14 118 12 [1,3,10,0,11,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94528⟩, True.intro⟩, True.intro⟩, step94529⟩, True.intro⟩, step94530⟩, True.intro⟩, step94531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94532 : Forces 14 118 13 [1,3,10,0,0,7,11,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step94533 : Forces 14 118 13 [1,3,10,12,0,7,11,5,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a525025271e3148),(1,p 0x1b2d6a2a525025271e3148)] ?_
  decide +kernel

theorem step94534 : Forces 14 118 13 [1,3,10,0,12,7,11,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c68841842082102),(1428,p 0x5ad64c94a02108)] ?_
  decide +kernel

theorem step94535 : Forces 14 118 13 [1,3,10,0,0,7,11,5,12,9,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e68841842082102),(1,p 0x2d6b1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step94536 : Forces 14 118 13 [1,3,10,0,0,7,11,5,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step54553 : Forces 14 118 12 [1,3,10,0,0,7,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94533⟩, step94534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94535⟩, True.intro⟩, step94536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94537 : Forces 14 118 13 [1,3,10,0,0,7,0,5,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step94538 : Forces 14 118 13 [1,3,10,12,0,7,0,5,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step174710 : Forces 14 118 16 [1,3,10,0,12,7,0,5,11,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174711 : Forces 14 118 16 [1,3,10,15,12,7,0,5,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step174712 : Forces 14 118 16 [1,3,10,0,12,7,15,5,11,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step174713 : Forces 14 118 16 [1,3,10,0,12,7,0,5,11,9,15,6,2] [] Required := by
  refine priced 25 [(2,p 0xa94730939468c41862083102),(1,p 0x4473982108)] ?_
  decide +kernel

theorem step163126 : Forces 14 118 15 [1,3,10,0,12,7,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step174710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174711⟩, True.intro⟩, True.intro⟩, step174712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136909 : Forces 14 118 14 [1,3,10,0,12,7,0,5,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163126
  decide +kernel

theorem step94539 : Forces 14 118 13 [1,3,10,0,12,7,0,5,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136909
  decide +kernel

theorem step94540 : Forces 14 118 13 [1,3,10,0,0,7,12,5,11,9,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e68841842082102),(1,p 0x2d6b1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step94541 : Forces 14 118 13 [1,3,10,0,0,7,0,5,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step54554 : Forces 14 118 12 [1,3,10,0,0,7,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step94537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94538⟩, step94539⟩, True.intro⟩, step94540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54555 : Forces 14 118 12 [1,3,10,0,0,7,0,5,0,9,11,6,2] [] Required := by
  refine priced 10001 [(588,p 0xb94941320e61e68841842082102),(588,p 0xb94941120e61a58841842082102),(589,p 0xa94941120e61a58841842082102),(588,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step29561 : Forces 14 118 11 [1,3,10,0,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54551⟩, step54552⟩, True.intro⟩, step54553⟩, True.intro⟩, step54554⟩, True.intro⟩, step54555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54556 : Forces 14 118 12 [1,3,0,10,0,7,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54557 : Forces 14 118 12 [1,3,11,10,0,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step94542 : Forces 14 118 13 [1,3,0,10,11,7,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94543 : Forces 14 118 13 [1,3,12,10,11,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step94544 : Forces 14 118 13 [1,3,0,10,11,7,12,5,0,9,0,6,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step94545 : Forces 14 118 13 [1,3,0,10,11,7,0,5,12,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step94546 : Forces 14 118 13 [1,3,0,10,11,7,0,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step54558 : Forces 14 118 12 [1,3,0,10,11,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94544⟩, True.intro⟩, step94545⟩, True.intro⟩, step94546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94547 : Forces 14 118 13 [1,3,0,10,0,7,11,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94548 : Forces 14 118 13 [1,3,12,10,0,7,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step94549 : Forces 14 118 13 [1,3,0,10,12,7,11,5,0,9,0,6,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step94550 : Forces 14 118 13 [1,3,0,10,0,7,11,5,12,9,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94551 : Forces 14 118 13 [1,3,0,10,0,7,11,5,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step54559 : Forces 14 118 12 [1,3,0,10,0,7,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94548⟩, True.intro⟩, step94549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94550⟩, True.intro⟩, step94551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94552 : Forces 14 118 13 [1,3,0,10,0,7,0,5,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step94553 : Forces 14 118 13 [1,3,12,10,0,7,0,5,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step94554 : Forces 14 118 13 [1,3,0,10,12,7,0,5,11,9,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0xd9ab50d5a46ad054939841ca34618830c2)] ?_
  decide +kernel

theorem step94555 : Forces 14 118 13 [1,3,0,10,0,7,12,5,11,9,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94556 : Forces 14 118 13 [1,3,0,10,0,7,0,5,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step54560 : Forces 14 118 12 [1,3,0,10,0,7,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step94552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94553⟩, True.intro⟩, step94554⟩, True.intro⟩, step94555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94557 : Forces 14 118 13 [1,3,0,10,0,7,0,5,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94558 : Forces 14 118 13 [1,3,12,10,0,7,0,5,0,9,11,6,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step94559 : Forces 14 118 13 [1,3,0,10,12,7,0,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94560 : Forces 14 118 13 [1,3,0,10,0,7,12,5,0,9,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step94561 : Forces 14 118 13 [1,3,0,10,0,7,0,5,12,9,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54561 : Forces 14 118 12 [1,3,0,10,0,7,0,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step94557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94558⟩, True.intro⟩, step94559⟩, True.intro⟩, step94560⟩, True.intro⟩, step94561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29562 : Forces 14 118 11 [1,3,0,10,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54557⟩, True.intro⟩, step54558⟩, True.intro⟩, step54559⟩, True.intro⟩, step54560⟩, True.intro⟩, step54561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54562 : Forces 14 118 12 [1,3,0,0,10,7,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94562 : Forces 14 118 13 [1,3,11,0,10,7,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94563 : Forces 14 118 13 [1,3,11,12,10,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step94564 : Forces 14 118 13 [1,3,11,0,10,7,12,5,0,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step94565 : Forces 14 118 13 [1,3,11,0,10,7,0,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step136910 : Forces 14 118 14 [1,3,11,0,10,7,0,5,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step136911 : Forces 14 118 14 [1,3,11,13,10,7,0,5,0,9,12,6,2] [] Required := by
  refine collision 1 4 9 12 27 ?_
  decide +kernel

theorem step136912 : Forces 14 118 14 [1,3,11,0,10,7,13,5,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step136913 : Forces 14 118 14 [1,3,11,0,10,7,0,5,13,9,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94566 : Forces 14 118 13 [1,3,11,0,10,7,0,5,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step136910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136911⟩, True.intro⟩, True.intro⟩, step136912⟩, True.intro⟩, step136913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54563 : Forces 14 118 12 [1,3,11,0,10,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94563⟩, True.intro⟩, True.intro⟩, step94564⟩, True.intro⟩, step94565⟩, True.intro⟩, step94566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94567 : Forces 14 118 13 [1,3,0,11,10,7,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94568 : Forces 14 118 13 [1,3,12,11,10,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step94569 : Forces 14 118 13 [1,3,0,11,10,7,12,5,0,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step94570 : Forces 14 118 13 [1,3,0,11,10,7,0,5,12,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step94571 : Forces 14 118 13 [1,3,0,11,10,7,0,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step54564 : Forces 14 118 12 [1,3,0,11,10,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94569⟩, True.intro⟩, step94570⟩, True.intro⟩, step94571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94572 : Forces 14 118 13 [1,3,0,0,10,7,11,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step94573 : Forces 14 118 13 [1,3,12,0,10,7,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step94574 : Forces 14 118 13 [1,3,0,12,10,7,11,5,0,9,0,6,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step94575 : Forces 14 118 13 [1,3,0,0,10,7,11,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step94576 : Forces 14 118 13 [1,3,0,0,10,7,11,5,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step54565 : Forces 14 118 12 [1,3,0,0,10,7,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94573⟩, step94574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94575⟩, True.intro⟩, step94576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54566 : Forces 14 118 12 [1,3,0,0,10,7,0,5,11,9,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step54567 : Forces 14 118 12 [1,3,0,0,10,7,0,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step29563 : Forces 14 118 11 [1,3,0,0,10,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54563⟩, step54564⟩, True.intro⟩, True.intro⟩, step54565⟩, True.intro⟩, step54566⟩, True.intro⟩, step54567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29564 : Forces 14 118 11 [1,3,0,0,0,7,10,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step54568 : Forces 14 118 12 [1,3,0,0,0,7,0,5,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54569 : Forces 14 118 12 [1,3,11,0,0,7,0,5,10,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step94577 : Forces 14 118 13 [1,3,0,11,0,7,0,5,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step94578 : Forces 14 118 13 [1,3,12,11,0,7,0,5,10,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94579 : Forces 14 118 13 [1,3,0,11,12,7,0,5,10,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step94580 : Forces 14 118 13 [1,3,0,11,0,7,12,5,10,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step94581 : Forces 14 118 13 [1,3,0,11,0,7,0,5,10,9,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54570 : Forces 14 118 12 [1,3,0,11,0,7,0,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step94577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94578⟩, True.intro⟩, step94579⟩, True.intro⟩, step94580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54571 : Forces 14 118 12 [1,3,0,0,11,7,0,5,10,9,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step54572 : Forces 14 118 12 [1,3,0,0,0,7,11,5,10,9,0,6,2] [] Required := by
  refine priced 33 [(1,p 0xd9ab50d5a46ad055134618830c2),(3,p 0x366ad43cd24418820c2),(1,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step54573 : Forces 14 118 12 [1,3,0,0,0,7,0,5,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step29565 : Forces 14 118 11 [1,3,0,0,0,7,0,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step54568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54569⟩, step54570⟩, step54571⟩, True.intro⟩, step54572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54574 : Forces 14 118 12 [1,3,0,0,0,7,0,5,0,9,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step54575 : Forces 14 118 12 [1,3,11,0,0,7,0,5,0,9,10,6,2] [] Required := by
  refine priced 10000 [(690,p 0xb96941320e61e68841842082102),(344,p 0xa94941320e61e68841842082102),(690,p 0xa94941120e61a58841842082102),(345,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step94582 : Forces 14 118 13 [1,3,0,11,0,7,0,5,0,9,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94583 : Forces 14 118 13 [1,3,12,11,0,7,0,5,0,9,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step94584 : Forces 14 118 13 [1,3,0,11,12,7,0,5,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step94585 : Forces 14 118 13 [1,3,0,11,0,7,12,5,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step94586 : Forces 14 118 13 [1,3,0,11,0,7,0,5,12,9,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54576 : Forces 14 118 12 [1,3,0,11,0,7,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step94582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94583⟩, True.intro⟩, step94584⟩, True.intro⟩, step94585⟩, True.intro⟩, step94586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54577 : Forces 14 118 12 [1,3,0,0,11,7,0,5,0,9,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step54578 : Forces 14 118 12 [1,3,0,0,0,7,11,5,0,9,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step54579 : Forces 14 118 12 [1,3,0,0,0,7,0,5,11,9,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step29566 : Forces 14 118 11 [1,3,0,0,0,7,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step54574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54575⟩, step54576⟩, step54577⟩, True.intro⟩, step54578⟩, True.intro⟩, step54579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15916 : Forces 14 118 10 [1,3,0,0,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step29560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29561⟩, step29562⟩, step29563⟩, True.intro⟩, step29564⟩, True.intro⟩, step29565⟩, True.intro⟩, step29566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29567 : Forces 14 118 11 [1,3,0,0,0,7,0,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step29568 : Forces 14 118 11 [1,3,10,0,0,7,0,5,0,0,9,6,2] [] Required := by
  refine priced 10002 [(667,p 0x36b94941120e61a68841842082102),(666,p 0x2e99294111ce61a58841842082102),(1334,p 0x2e99294111ce61a2108),(1333,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step54580 : Forces 14 118 12 [1,3,0,10,0,7,0,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54581 : Forces 14 118 12 [1,3,11,10,0,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step94587 : Forces 14 118 13 [1,3,0,10,11,7,0,5,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94588 : Forces 14 118 13 [1,3,12,10,11,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step94589 : Forces 14 118 13 [1,3,0,10,11,7,12,5,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94590 : Forces 14 118 13 [1,3,0,10,11,7,0,5,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step94591 : Forces 14 118 13 [1,3,0,10,11,7,0,5,0,12,9,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step54582 : Forces 14 118 12 [1,3,0,10,11,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step94587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94589⟩, True.intro⟩, step94590⟩, step94591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94592 : Forces 14 118 13 [1,3,0,10,0,7,11,5,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94593 : Forces 14 118 13 [1,3,12,10,0,7,11,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136914 : Forces 14 118 14 [1,3,0,10,12,7,11,5,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step136915 : Forces 14 118 14 [1,3,13,10,12,7,11,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136916 : Forces 14 118 14 [1,3,0,10,12,7,11,5,13,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136917 : Forces 14 118 14 [1,3,0,10,12,7,11,5,0,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step94594 : Forces 14 118 13 [1,3,0,10,12,7,11,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step136914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136916⟩, step136917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94595 : Forces 14 118 13 [1,3,0,10,0,7,11,5,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step94596 : Forces 14 118 13 [1,3,0,10,0,7,11,5,0,12,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e5250252722314824418820c2)] ?_
  decide +kernel

theorem step54583 : Forces 14 118 12 [1,3,0,10,0,7,11,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step94592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94593⟩, True.intro⟩, step94594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94595⟩, step94596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94597 : Forces 14 118 13 [1,3,0,10,0,7,0,5,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94598 : Forces 14 118 13 [1,3,12,10,0,7,0,5,11,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136918 : Forces 14 118 14 [1,3,0,10,12,7,0,5,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step136919 : Forces 14 118 14 [1,3,13,10,12,7,0,5,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136920 : Forces 14 118 14 [1,3,0,10,12,7,13,5,11,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step136921 : Forces 14 118 14 [1,3,0,10,12,7,0,5,11,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step94599 : Forces 14 118 13 [1,3,0,10,12,7,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step136918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136920⟩, True.intro⟩, True.intro⟩, step136921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94600 : Forces 14 118 13 [1,3,0,10,0,7,12,5,11,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94601 : Forces 14 118 13 [1,3,0,10,0,7,0,5,11,12,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step54584 : Forces 14 118 12 [1,3,0,10,0,7,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step94597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94598⟩, True.intro⟩, step94599⟩, True.intro⟩, step94600⟩, True.intro⟩, True.intro⟩, step94601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94602 : Forces 14 118 13 [1,3,0,10,0,7,0,5,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94603 : Forces 14 118 13 [1,3,12,10,0,7,0,5,0,11,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136922 : Forces 14 118 14 [1,3,0,10,12,7,0,5,0,11,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step136923 : Forces 14 118 14 [1,3,13,10,12,7,0,5,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136924 : Forces 14 118 14 [1,3,0,10,12,7,13,5,0,11,9,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step136925 : Forces 14 118 14 [1,3,0,10,12,7,0,5,13,11,9,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step94604 : Forces 14 118 13 [1,3,0,10,12,7,0,5,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step136922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136924⟩, True.intro⟩, step136925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94605 : Forces 14 118 13 [1,3,0,10,0,7,12,5,0,11,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94606 : Forces 14 118 13 [1,3,0,10,0,7,0,5,12,11,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54585 : Forces 14 118 12 [1,3,0,10,0,7,0,5,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step94602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94603⟩, True.intro⟩, step94604⟩, True.intro⟩, step94605⟩, True.intro⟩, step94606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29569 : Forces 14 118 11 [1,3,0,10,0,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step54580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54581⟩, True.intro⟩, step54582⟩, True.intro⟩, step54583⟩, True.intro⟩, step54584⟩, step54585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29570 : Forces 14 118 11 [1,3,0,0,10,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step29571 : Forces 14 118 11 [1,3,0,0,0,7,10,5,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step29572 : Forces 14 118 11 [1,3,0,0,0,7,0,5,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step54586 : Forces 14 118 12 [1,3,0,0,0,7,0,5,0,10,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step54587 : Forces 14 118 12 [1,3,11,0,0,7,0,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step94607 : Forces 14 118 13 [1,3,0,11,0,7,0,5,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94608 : Forces 14 118 13 [1,3,12,11,0,7,0,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step94609 : Forces 14 118 13 [1,3,0,11,12,7,0,5,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step94610 : Forces 14 118 13 [1,3,0,11,0,7,12,5,0,10,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94611 : Forces 14 118 13 [1,3,0,11,0,7,0,5,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54588 : Forces 14 118 12 [1,3,0,11,0,7,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step94607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94608⟩, True.intro⟩, step94609⟩, True.intro⟩, step94610⟩, True.intro⟩, step94611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94612 : Forces 14 118 13 [1,3,0,0,11,7,0,5,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94613 : Forces 14 118 13 [1,3,12,0,11,7,0,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136926 : Forces 14 118 14 [1,3,0,12,11,7,0,5,0,10,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step136927 : Forces 14 118 14 [1,3,13,12,11,7,0,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136928 : Forces 14 118 14 [1,3,0,12,11,7,13,5,0,10,9,6,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step136929 : Forces 14 118 14 [1,3,0,12,11,7,0,5,13,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step94614 : Forces 14 118 13 [1,3,0,12,11,7,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step136926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136928⟩, True.intro⟩, step136929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94615 : Forces 14 118 13 [1,3,0,0,11,7,12,5,0,10,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94616 : Forces 14 118 13 [1,3,0,0,11,7,0,5,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54589 : Forces 14 118 12 [1,3,0,0,11,7,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step94612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94613⟩, step94614⟩, True.intro⟩, True.intro⟩, step94615⟩, True.intro⟩, step94616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54590 : Forces 14 118 12 [1,3,0,0,0,7,11,5,0,10,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5034b1c318818c2)] ?_
  decide +kernel

theorem step54591 : Forces 14 118 12 [1,3,0,0,0,7,0,5,11,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29573 : Forces 14 118 11 [1,3,0,0,0,7,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step54586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54587⟩, step54588⟩, step54589⟩, True.intro⟩, step54590⟩, True.intro⟩, step54591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15917 : Forces 14 118 10 [1,3,0,0,0,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step29567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29568⟩, step29569⟩, step29570⟩, True.intro⟩, step29571⟩, True.intro⟩, step29572⟩, step29573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15918 : Forces 14 118 10 [1,3,0,0,0,0,7,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step15919 : Forces 14 118 10 [1,3,9,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

end Pure14L118
