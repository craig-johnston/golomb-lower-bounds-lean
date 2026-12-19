import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8055 : Forces 14 118 9 [1,3,0,0,7,0,0,6,0,5,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b2d282a990628f34518828c2),(2,p 0x36d9ab51529282688e628d24418820c2),(2,p 0xd9ab59325282278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8056 : Forces 14 118 9 [1,3,8,0,7,0,0,6,0,5,0,0,2] [] Required := by
  refine priced 9999 [(242,p 0x1b6cd5a8d9694154c831468a41852082902),(338,p 0x1b6cd5a8b9694154c831468a41852082902),(96,p 0x1b6cd5a8b96941344831468a41852082902),(338,p 0x1b6cd5a8b94941344831468a41852082902),(145,p 0x1b6cd5a8b94941344831458a41842082102),(725,p 0xd96b5894a479a318a)] ?_
  decide +kernel

theorem step8057 : Forces 14 118 9 [1,3,0,8,7,0,0,6,0,5,0,0,2] [] Required := by
  refine priced 50 [(1,p 0x1b6cd5a8d9694154c8314418834518828c2),(3,p 0x1b6cd5a8d9694154c8314398834518828c2),(1,p 0x1b6cd5a8b949413448314398834518828c2)] ?_
  decide +kernel

theorem step16531 : Forces 14 118 10 [1,3,0,0,7,8,0,6,0,5,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e610728f34518828c2),(2,p 0x1b6cd5a8a94941320e60e728d24418820c2),(2,p 0x366ad64c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16532 : Forces 14 118 10 [1,3,9,0,7,8,0,6,0,5,0,0,2] [] Required := by
  refine priced 9999 [(127,p 0xdb66ad46cd4a0b94730939478c41862083102),(379,p 0xdb66ad46cc4a0a94730939478c41862083102),(380,p 0xdb66ad45cb4a0990730839468a41852082902),(1139,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step16533 : Forces 14 118 10 [1,3,0,9,7,8,0,6,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46cb4a0a92730839439c834518828c2),(1,p 0x6db356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step16534 : Forces 14 118 10 [1,3,0,0,7,8,9,6,0,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step16535 : Forces 14 118 10 [1,3,0,0,7,8,0,6,9,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step16536 : Forces 14 118 10 [1,3,0,0,7,8,0,6,0,5,9,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac58d628b96941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step30510 : Forces 14 118 11 [1,3,0,0,7,8,0,6,0,5,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step96939 : Forces 14 118 13 [1,3,10,0,7,8,0,6,0,5,0,9,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step96940 : Forces 14 118 13 [1,3,10,12,7,8,0,6,0,5,0,9,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step96941 : Forces 14 118 13 [1,3,10,0,7,8,12,6,0,5,0,9,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a366a502d2714930a49488e41862083102),(416,p 0x6cd5a8b94940a49c68a41852082902),(1667,p 0x5ad6)] ?_
  decide +kernel

theorem step96942 : Forces 14 118 13 [1,3,10,0,7,8,0,6,12,5,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(277,p 0x1b356a1ab48d5a0a94730839468c41852082902),(556,p 0x39ce)] ?_
  decide +kernel

theorem step96943 : Forces 14 118 13 [1,3,10,0,7,8,0,6,0,5,12,9,2] [] Required := by
  refine priced 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step56458 : Forces 14 118 12 [1,3,10,0,7,8,0,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step96939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96940⟩, True.intro⟩, True.intro⟩, step96941⟩, True.intro⟩, step96942⟩, True.intro⟩, step96943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30511 : Forces 14 118 11 [1,3,10,0,7,8,0,6,0,5,0,9,2] [] Required := by
  refine advance 11 13 ?_ step56458
  decide +kernel

theorem step30512 : Forces 14 118 11 [1,3,0,10,7,8,0,6,0,5,0,9,2] [] Required := by
  refine priced 9998 [(278,p 0x366ad46cb4a0a92730839441c834618830c2),(555,p 0x366ad46cb4a0a92730839439c834518828c2),(278,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step30513 : Forces 14 118 11 [1,3,0,0,7,8,10,6,0,5,0,9,2] [] Required := by
  refine priced 9997 [(270,p 0x366ad46cd4a05a4e29261492913c618830c2),(901,p 0xd9ab515292812938d24418820c2),(180,p 0xd9ab515292812938b24318818c2),(361,p 0x18c6)] ?_
  decide +kernel

theorem step30514 : Forces 14 118 11 [1,3,0,0,7,8,0,6,10,5,0,9,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step30515 : Forces 14 118 11 [1,3,0,0,7,8,0,6,0,5,10,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step16537 : Forces 14 118 10 [1,3,0,0,7,8,0,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step30510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30511⟩, step30512⟩, True.intro⟩, True.intro⟩, step30513⟩, True.intro⟩, step30514⟩, True.intro⟩, step30515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8058 : Forces 14 118 9 [1,3,0,0,7,8,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step16531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16532⟩, step16533⟩, True.intro⟩, True.intro⟩, step16534⟩, True.intro⟩, step16535⟩, True.intro⟩, step16536⟩, step16537⟩, True.intro⟩
  decide +kernel

theorem step8059 : Forces 14 118 9 [1,3,0,0,7,0,8,6,0,5,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step8060 : Forces 14 118 9 [1,3,0,0,7,0,0,6,8,5,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0x1b6cd5a86ad22d682a990628f34518828c2),(217,p 0x1b356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step8061 : Forces 14 118 9 [1,3,0,0,7,0,0,6,0,5,8,0,2] [] Required := by
  refine priced 10001 [(150,p 0x1b358b1ac51b35282ea92629134618830c2),(226,p 0x1b358b1ac51b2d282a890628d2c518828c2),(677,p 0x1b358b1ac517292826890628d2c418820c2),(75,p 0x1b358b1ac517292822890628d2c418820c2),(301,p 0x1b358b1ac51525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step16538 : Forces 14 118 10 [1,3,0,0,7,0,0,6,0,5,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step16539 : Forces 14 118 10 [1,3,9,0,7,0,0,6,0,5,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8b96941544831468a41852082902),(1,p 0x5ad625291e318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step16540 : Forces 14 118 10 [1,3,0,9,7,0,0,6,0,5,0,8,2] [] Required := by
  refine priced 49 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(1,p 0x6cd5a8a94941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step56459 : Forces 14 118 12 [1,3,0,0,7,9,0,6,0,5,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step96944 : Forces 14 118 13 [1,3,11,0,7,9,0,6,0,5,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step96945 : Forces 14 118 13 [1,3,11,12,7,9,0,6,0,5,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step138431 : Forces 14 118 14 [1,3,11,0,7,9,12,6,0,5,0,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138432 : Forces 14 118 14 [1,3,11,13,7,9,12,6,0,5,0,8,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step138433 : Forces 14 118 14 [1,3,11,0,7,9,12,6,13,5,0,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138434 : Forces 14 118 14 [1,3,11,0,7,9,12,6,0,5,13,8,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step96946 : Forces 14 118 13 [1,3,11,0,7,9,12,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step138431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138433⟩, True.intro⟩, step138434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96947 : Forces 14 118 13 [1,3,11,0,7,9,0,6,12,5,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(277,p 0x1b356a1ab48d5a0a94730839468c41852082902),(556,p 0x39ce)] ?_
  decide +kernel

theorem step138435 : Forces 14 118 14 [1,3,11,0,7,9,0,6,0,5,12,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step138436 : Forces 14 118 14 [1,3,11,13,7,9,0,6,0,5,12,8,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step138437 : Forces 14 118 14 [1,3,11,0,7,9,13,6,0,5,12,8,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step138438 : Forces 14 118 14 [1,3,11,0,7,9,0,6,13,5,12,8,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step96948 : Forces 14 118 13 [1,3,11,0,7,9,0,6,0,5,12,8,2] [] Required := by
  refine splitGap ?_ step138435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138436⟩, True.intro⟩, True.intro⟩, step138437⟩, True.intro⟩, step138438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56460 : Forces 14 118 12 [1,3,11,0,7,9,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96945⟩, True.intro⟩, True.intro⟩, step96946⟩, True.intro⟩, step96947⟩, True.intro⟩, step96948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56461 : Forces 14 118 12 [1,3,0,11,7,9,0,6,0,5,0,8,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad46cd4a0a92730939441c834618830c2),(185,p 0x366ad45ca4a0990730839439c82c518828c2),(185,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step96949 : Forces 14 118 13 [1,3,0,0,7,9,11,6,0,5,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96950 : Forces 14 118 13 [1,3,12,0,7,9,11,6,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step96951 : Forces 14 118 13 [1,3,0,12,7,9,11,6,0,5,0,8,2] [] Required := by
  refine priced 9998 [(278,p 0x6cd5a8d96940a49c4a4c34618830c2),(555,p 0x6cd5a8d96940a49c4a4c34518828c2),(278,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step96952 : Forces 14 118 13 [1,3,0,0,7,9,11,6,12,5,0,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step96953 : Forces 14 118 13 [1,3,0,0,7,9,11,6,0,5,12,8,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step56462 : Forces 14 118 12 [1,3,0,0,7,9,11,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96950⟩, step96951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96952⟩, True.intro⟩, step96953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56463 : Forces 14 118 12 [1,3,0,0,7,9,0,6,11,5,0,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56464 : Forces 14 118 12 [1,3,0,0,7,9,0,6,0,5,11,8,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30516 : Forces 14 118 11 [1,3,0,0,7,9,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step56459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56460⟩, step56461⟩, True.intro⟩, True.intro⟩, step56462⟩, True.intro⟩, step56463⟩, True.intro⟩, step56464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16541 : Forces 14 118 10 [1,3,0,0,7,9,0,6,0,5,0,8,2] [] Required := by
  refine advance 11 13 ?_ step30516
  decide +kernel

theorem step16542 : Forces 14 118 10 [1,3,0,0,7,0,9,6,0,5,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step16543 : Forces 14 118 10 [1,3,0,0,7,0,0,6,9,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad235682ea92628f34618830c2),(1,p 0x6cd5a86ad235682aa90628d34518828c2),(1,p 0x88c63091c318818c2)] ?_
  decide +kernel

theorem step16544 : Forces 14 118 10 [1,3,0,0,7,0,0,6,0,5,9,8,2] [] Required := by
  refine priced 33 [(1,p 0x1b2d282a890628f2c518828c2),(1,p 0x1b2d282a890628d2c518828c2),(2,p 0x17292822890628d24418820c2),(1,p 0x1525282288c628b1c318818c2)] ?_
  decide +kernel

theorem step8062 : Forces 14 118 9 [1,3,0,0,7,0,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step16538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16539⟩, step16540⟩, True.intro⟩, step16541⟩, step16542⟩, True.intro⟩, step16543⟩, True.intro⟩, step16544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3393 : Forces 14 118 8 [1,3,0,0,7,0,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step8055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8056⟩, step8057⟩, True.intro⟩, step8058⟩, step8059⟩, True.intro⟩, step8060⟩, True.intro⟩, step8061⟩, step8062⟩, True.intro⟩
  decide +kernel

theorem step8063 : Forces 14 118 9 [1,3,0,0,0,7,0,6,0,5,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b2d282a49cc44f34518828c2),(2,p 0x36d9ab51529282641cc3cd24418820c2),(2,p 0xd9ab59325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16545 : Forces 14 118 10 [1,3,8,0,0,7,0,6,0,5,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e62278c41852082902),(2,p 0x1b6cd5a8a94941320e61e68841842082102),(2,p 0x6cd5ac99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16546 : Forces 14 118 10 [1,3,8,9,0,7,0,6,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46cb4a0a9273111ca40c51852882942),(1,p 0x1b6cd5a8a94941320e61e3148),(1,p 0x6b18)] ?_
  decide +kernel

theorem step16547 : Forces 14 118 10 [1,3,8,0,9,7,0,6,0,5,0,0,2] [] Required := by
  refine priced 9999 [(127,p 0xdb66ad46cd4a0b94730939478c41862083102),(379,p 0xdb66ad46cc4a0a94730939478c41862083102),(380,p 0xdb66ad45cb4a0990730839468a41852082902),(1139,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step16548 : Forces 14 118 10 [1,3,8,0,0,7,9,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0x6db356a2a525025272268841842082102),(555,p 0x6db356a2a525025271e68841842082102),(556,p 0x6db2d6a2a525025271e58841842082102),(555,p 0x36b96b51525281e2108)] ?_
  decide +kernel

theorem step16549 : Forces 14 118 10 [1,3,8,0,0,7,0,6,9,5,0,0,2] [] Required := by
  refine priced 9998 [(508,p 0xdb66ad435691ab41728e62268c41862083102),(339,p 0xdb66ad42d6916b41528e62268c41852082902),(85,p 0x36d96b51324e61a48841842082102),(85,p 0xd9ab5911ce61a2108),(85,p 0xd96b5911ce61a2108),(1017,p 0x6b18)] ?_
  decide +kernel

theorem step16550 : Forces 14 118 10 [1,3,8,0,0,7,0,6,0,5,9,0,2] [] Required := by
  refine priced 9999 [(41,p 0xd9ac58d628d9a941728e62268c41862083102),(779,p 0xd9ac58d628b96941324e62268a41842082102),(532,p 0xd9ac58d628b94941120e61e68a41842082102),(164,p 0x1b358b2a4a504483986922106),(533,p 0xd630294a)] ?_
  decide +kernel

theorem step16551 : Forces 14 118 10 [1,3,8,0,0,7,0,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 11 13 11 ?_
  decide +kernel

theorem step8064 : Forces 14 118 9 [1,3,8,0,0,7,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step16545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16546⟩, step16547⟩, True.intro⟩, step16548⟩, True.intro⟩, step16549⟩, True.intro⟩, step16550⟩, step16551⟩, True.intro⟩
  decide +kernel

theorem step8065 : Forces 14 118 9 [1,3,0,8,0,7,0,6,0,5,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cd5a8d9a941528e622414834618830c2),(833,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step16552 : Forces 14 118 10 [1,3,0,0,8,7,0,6,0,5,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e610728f34518828c2),(2,p 0x1b6cd5a8a94941320e60e728d24418820c2),(2,p 0x366ad64c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16553 : Forces 14 118 10 [1,3,9,0,8,7,0,6,0,5,0,0,2] [] Required := by
  refine priced 9999 [(127,p 0xdb66ad46cd4a0b94730939478c41862083102),(379,p 0xdb66ad46cc4a0a94730939478c41862083102),(380,p 0xdb66ad45cb4a0990730839468a41852082902),(1139,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step16554 : Forces 14 118 10 [1,3,0,9,8,7,0,6,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46cb4a0a92730839439c834518828c2),(1,p 0x6db356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step16555 : Forces 14 118 10 [1,3,0,0,8,7,9,6,0,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step16556 : Forces 14 118 10 [1,3,0,0,8,7,0,6,9,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step16557 : Forces 14 118 10 [1,3,0,0,8,7,0,6,0,5,9,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac58d628b96941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step30517 : Forces 14 118 11 [1,3,0,0,8,7,0,6,0,5,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step96954 : Forces 14 118 13 [1,3,10,0,8,7,0,6,0,5,0,9,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step96955 : Forces 14 118 13 [1,3,10,12,8,7,0,6,0,5,0,9,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step181678 : Forces 14 118 17 [1,3,10,0,8,7,12,6,0,5,0,9,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step181679 : Forces 14 118 17 [1,3,10,16,8,7,12,6,0,5,0,9,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step181680 : Forces 14 118 17 [1,3,10,0,8,7,12,6,16,5,0,9,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step181681 : Forces 14 118 17 [1,3,10,0,8,7,12,6,0,5,16,9,2] [] Required := by
  refine collision 4 7 10 13 27 ?_
  decide +kernel

theorem step175089 : Forces 14 118 16 [1,3,10,0,8,7,12,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step181678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181680⟩, True.intro⟩, step181681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164390 : Forces 14 118 15 [1,3,10,0,8,7,12,6,0,5,0,9,2] [] Required := by
  refine advance 4 6 ?_ step175089
  decide +kernel

theorem step138439 : Forces 14 118 14 [1,3,10,0,8,7,12,6,0,5,0,9,2] [] Required := by
  refine advance 0 3 ?_ step164390
  decide +kernel

theorem step96956 : Forces 14 118 13 [1,3,10,0,8,7,12,6,0,5,0,9,2] [] Required := by
  refine advance 1 3 ?_ step138439
  decide +kernel

theorem step96957 : Forces 14 118 13 [1,3,10,0,8,7,0,6,12,5,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(277,p 0x1b356a1ab48d5a0a94730839468c41852082902),(556,p 0x39ce)] ?_
  decide +kernel

theorem step96958 : Forces 14 118 13 [1,3,10,0,8,7,0,6,0,5,12,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x5ca4a0890730739468841842082102),(1666,p 0x94a439ce)] ?_
  decide +kernel

theorem step56465 : Forces 14 118 12 [1,3,10,0,8,7,0,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step96954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96955⟩, True.intro⟩, True.intro⟩, step96956⟩, True.intro⟩, step96957⟩, True.intro⟩, step96958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30518 : Forces 14 118 11 [1,3,10,0,8,7,0,6,0,5,0,9,2] [] Required := by
  refine advance 11 13 ?_ step56465
  decide +kernel

theorem step30519 : Forces 14 118 11 [1,3,0,10,8,7,0,6,0,5,0,9,2] [] Required := by
  refine priced 9998 [(278,p 0x366ad46cb4a0a92730839441c834618830c2),(555,p 0x366ad46cb4a0a92730839439c834518828c2),(278,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step30520 : Forces 14 118 11 [1,3,0,0,8,7,10,6,0,5,0,9,2] [] Required := by
  refine priced 9997 [(270,p 0x366ad46cd4a05a4e29261492913c618830c2),(901,p 0xd9ab515292812938d24418820c2),(180,p 0xd9ab515292812938b24318818c2),(361,p 0x18c6)] ?_
  decide +kernel

theorem step30521 : Forces 14 118 11 [1,3,0,0,8,7,0,6,10,5,0,9,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step30522 : Forces 14 118 11 [1,3,0,0,8,7,0,6,0,5,10,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step16558 : Forces 14 118 10 [1,3,0,0,8,7,0,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step30517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30518⟩, step30519⟩, True.intro⟩, True.intro⟩, step30520⟩, True.intro⟩, step30521⟩, True.intro⟩, step30522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8066 : Forces 14 118 9 [1,3,0,0,8,7,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step16552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16553⟩, step16554⟩, True.intro⟩, True.intro⟩, step16555⟩, True.intro⟩, step16556⟩, True.intro⟩, step16557⟩, step16558⟩, True.intro⟩
  decide +kernel

theorem step8067 : Forces 14 118 9 [1,3,0,0,0,7,8,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(351,p 0x1b6cd5a8b94940a49c4a4c44f2c418820c2),(351,p 0x1b6cd5a8a94940a49c4a4c44d24418820c2),(175,p 0xdb66ad454a4a04a4e44d24418820c2),(527,p 0xdb66ad454a4a04a4e3cd24418820c2),(175,p 0xdb66ad454a4a04a4e3cd24318818c2),(175,p 0x6cb5ac52523c91c318818c2)] ?_
  decide +kernel

theorem step8068 : Forces 14 118 9 [1,3,0,0,0,7,0,6,8,5,0,0,2] [] Required := by
  refine priced 10001 [(617,p 0x1b6cd5a86ad235682e51cc4cf34618830c2),(124,p 0x1b6cd5a86ad235682a51cc3cd34518828c2),(123,p 0x6db2d6a2a49cc34924418820c2)] ?_
  decide +kernel

theorem step8069 : Forces 14 118 9 [1,3,0,0,0,7,0,6,0,5,8,0,2] [] Required := by
  refine priced 10000 [(225,p 0x1b358b1ac51b35282e51cc4d134618830c2),(90,p 0x1b358b1ac51729282641cc44d2c418820c2),(226,p 0x1b358b1ac51729282641cc3cd2c418820c2),(180,p 0x1b358b1ac51729282241cc3cd2c418820c2),(315,p 0x1b358b1ac51729282241cc3cd24418820c2),(90,p 0x1b358b1ac51729282241cc3cd24318818c2),(45,p 0x1b358b1ac51729282241cc3cb24318818c2),(315,p 0x1b358b1ac51529282241cc3cb24318818c2),(46,p 0xd9ac59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16559 : Forces 14 118 10 [1,3,0,0,0,7,0,6,0,5,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step56466 : Forces 14 118 12 [1,3,9,0,0,7,0,6,0,5,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step56467 : Forces 14 118 12 [1,3,9,11,0,7,0,6,0,5,0,8,2] [] Required := by
  refine priced 10001 [(270,p 0x366ad46cb4a0a9473111ca40c51862883142),(271,p 0x366ad454a4a0990730f18a40a51852882942),(135,p 0xd9ab51529282241cc3462902946),(1216,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step164391 : Forces 14 118 15 [1,3,9,0,11,7,0,6,0,5,0,8,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step164392 : Forces 14 118 15 [1,3,9,14,11,7,0,6,0,5,0,8,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step175090 : Forces 14 118 16 [1,3,9,0,11,7,14,6,0,5,0,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175091 : Forces 14 118 16 [1,3,9,15,11,7,14,6,0,5,0,8,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step175092 : Forces 14 118 16 [1,3,9,0,11,7,14,6,15,5,0,8,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step175093 : Forces 14 118 16 [1,3,9,0,11,7,14,6,0,5,15,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step164393 : Forces 14 118 15 [1,3,9,0,11,7,14,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step175090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175092⟩, True.intro⟩, step175093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164394 : Forces 14 118 15 [1,3,9,0,11,7,0,6,14,5,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step164395 : Forces 14 118 15 [1,3,9,0,11,7,0,6,0,5,14,8,2] [] Required := by
  refine priced 5 [(1,p 0x5ca4a0890730739458841842082102)] ?_
  decide +kernel

theorem step138440 : Forces 14 118 14 [1,3,9,0,11,7,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step164391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164392⟩, True.intro⟩, True.intro⟩, step164393⟩, True.intro⟩, step164394⟩, True.intro⟩, step164395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96959 : Forces 14 118 13 [1,3,9,0,11,7,0,6,0,5,0,8,2] [] Required := by
  refine advance 0 3 ?_ step138440
  decide +kernel

theorem step56468 : Forces 14 118 12 [1,3,9,0,11,7,0,6,0,5,0,8,2] [] Required := by
  refine advance 1 3 ?_ step96959
  decide +kernel

theorem step56469 : Forces 14 118 12 [1,3,9,0,0,7,11,6,0,5,0,8,2] [] Required := by
  refine priced 9999 [(385,p 0x366ad45ca4a0524e25262268a41852082902),(384,p 0x366ad45ca4a0524e25262268a41842082102),(769,p 0x1b356a2a525025271e58841842082102),(770,p 0x294a)] ?_
  decide +kernel

theorem step56470 : Forces 14 118 12 [1,3,9,0,0,7,0,6,11,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41528e62268c41852082902)] ?_
  decide +kernel

theorem step56471 : Forces 14 118 12 [1,3,9,0,0,7,0,6,0,5,11,8,2] [] Required := by
  refine priced 10000 [(690,p 0xb96941320e61e68841842082102),(344,p 0xa94941320e61e68841842082102),(690,p 0xa94941120e61a58841842082102),(345,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step30523 : Forces 14 118 11 [1,3,9,0,0,7,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step56466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56467⟩, step56468⟩, True.intro⟩, step56469⟩, True.intro⟩, step56470⟩, True.intro⟩, step56471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16560 : Forces 14 118 10 [1,3,9,0,0,7,0,6,0,5,0,8,2] [] Required := by
  refine advance 11 13 ?_ step30523
  decide +kernel

theorem step16561 : Forces 14 118 10 [1,3,0,9,0,7,0,6,0,5,0,8,2] [] Required := by
  refine priced 10005 [(93,p 0x6cd5a8d9a941728e626414834618830c2),(231,p 0x6cd5a8d9a941728e622414834618830c2),(93,p 0x6cd5a8d96941528e622414834618830c2),(139,p 0x6cd5a8b94941320e61e31482c418820c2),(509,p 0x6cd5a8a94941320e61e314824418820c2),(139,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step56472 : Forces 14 118 12 [1,3,0,0,9,7,0,6,0,5,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step96960 : Forces 14 118 13 [1,3,11,0,9,7,0,6,0,5,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step96961 : Forces 14 118 13 [1,3,11,12,9,7,0,6,0,5,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step138441 : Forces 14 118 14 [1,3,11,0,9,7,12,6,0,5,0,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138442 : Forces 14 118 14 [1,3,11,13,9,7,12,6,0,5,0,8,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step138443 : Forces 14 118 14 [1,3,11,0,9,7,12,6,13,5,0,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138444 : Forces 14 118 14 [1,3,11,0,9,7,12,6,0,5,13,8,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step96962 : Forces 14 118 13 [1,3,11,0,9,7,12,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step138441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138443⟩, True.intro⟩, step138444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96963 : Forces 14 118 13 [1,3,11,0,9,7,0,6,12,5,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(277,p 0x1b356a1ab48d5a0a94730839468c41852082902),(556,p 0x39ce)] ?_
  decide +kernel

theorem step96964 : Forces 14 118 13 [1,3,11,0,9,7,0,6,0,5,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x5ca4a0890730739468841842082102),(1,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step56473 : Forces 14 118 12 [1,3,11,0,9,7,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96961⟩, True.intro⟩, True.intro⟩, step96962⟩, True.intro⟩, step96963⟩, True.intro⟩, step96964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56474 : Forces 14 118 12 [1,3,0,11,9,7,0,6,0,5,0,8,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x1b356a2a52504c839841ca24418820c2),(334,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step56475 : Forces 14 118 12 [1,3,0,0,9,7,11,6,0,5,0,8,2] [] Required := by
  refine priced 10001 [(227,p 0x366ad46cd4a05a4e292614929134618830c2),(228,p 0xd9ab517292814938d24418820c2),(909,p 0xd9ab515292812938d24418820c2)] ?_
  decide +kernel

theorem step56476 : Forces 14 118 12 [1,3,0,0,9,7,0,6,11,5,0,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56477 : Forces 14 118 12 [1,3,0,0,9,7,0,6,0,5,11,8,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30524 : Forces 14 118 11 [1,3,0,0,9,7,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step56472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56473⟩, step56474⟩, True.intro⟩, True.intro⟩, step56475⟩, True.intro⟩, step56476⟩, True.intro⟩, step56477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16562 : Forces 14 118 10 [1,3,0,0,9,7,0,6,0,5,0,8,2] [] Required := by
  refine advance 11 13 ?_ step30524
  decide +kernel

theorem step16563 : Forces 14 118 10 [1,3,0,0,0,7,9,6,0,5,0,8,2] [] Required := by
  refine priced 9998 [(385,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(384,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(769,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step16564 : Forces 14 118 10 [1,3,0,0,0,7,0,6,9,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad235682e51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34518828c2),(1,p 0x41ce2c91c318818c2)] ?_
  decide +kernel

theorem step16565 : Forces 14 118 10 [1,3,0,0,0,7,0,6,0,5,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x1729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step8070 : Forces 14 118 9 [1,3,0,0,0,7,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step16559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16560⟩, step16561⟩, step16562⟩, True.intro⟩, step16563⟩, True.intro⟩, step16564⟩, True.intro⟩, step16565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3394 : Forces 14 118 8 [1,3,0,0,0,7,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step8063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8064⟩, step8065⟩, step8066⟩, True.intro⟩, step8067⟩, True.intro⟩, step8068⟩, True.intro⟩, step8069⟩, step8070⟩, True.intro⟩
  decide +kernel

theorem step3395 : Forces 14 118 8 [1,3,0,0,0,0,7,6,0,5,0,0,2] [] Required := by
  refine priced 10003 [(286,p 0x36d9ab517292814939144f2c518828c2),(285,p 0x36d9ab517292814939144f2c418820c2),(286,p 0x36d9ab517292814939144d2c418820c2),(572,p 0x36d9ab517292814939144b24418820c2)] ?_
  decide +kernel

theorem step3396 : Forces 14 118 8 [1,3,0,0,0,0,0,6,7,5,0,0,2] [] Required := by
  refine priced 23 [(1,p 0x36d9ab50d5a46ad05d54cf34618830c2),(1,p 0x36d9ab50d5a45ad055544d2c518828c2)] ?_
  decide +kernel

theorem step3397 : Forces 14 118 8 [1,3,0,0,0,0,0,6,0,5,7,0,2] [] Required := by
  refine priced 10000 [(153,p 0x366b16358a3662505514512c518828c2),(245,p 0x366b16358a2e5a5055144d2c518828c2),(397,p 0x366b16358a2e5a504d144d24418820c2),(92,p 0x366b16358a2e52504d144d24418820c2),(397,p 0x366b16358a2e52504513cd24418820c2),(123,p 0x366b16358a2a525045134b24318818c2),(61,p 0x366b16358a2a4a5045134b24318818c2),(122,p 0x366b16358a2a4a5044f34b1c318818c2)] ?_
  decide +kernel

end Pure14L118
