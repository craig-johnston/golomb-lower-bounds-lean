import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32043 : Forces 14 118 11 [1,3,0,0,8,6,0,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step32044 : Forces 14 118 11 [1,3,10,0,8,6,0,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step59550 : Forces 14 118 12 [1,3,0,10,8,6,0,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step59551 : Forces 14 118 12 [1,3,11,10,8,6,0,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step102299 : Forces 14 118 13 [1,3,0,10,8,6,11,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102300 : Forces 14 118 13 [1,3,12,10,8,6,11,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step142585 : Forces 14 118 14 [1,3,0,10,8,6,11,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142586 : Forces 14 118 14 [1,3,13,10,8,6,11,12,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step142587 : Forces 14 118 14 [1,3,0,10,8,6,11,12,13,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step142588 : Forces 14 118 14 [1,3,0,10,8,6,11,12,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step102301 : Forces 14 118 13 [1,3,0,10,8,6,11,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142587⟩, True.intro⟩, step142588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142589 : Forces 14 118 14 [1,3,0,10,8,6,11,0,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142590 : Forces 14 118 14 [1,3,13,10,8,6,11,0,12,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142591 : Forces 14 118 14 [1,3,0,10,8,6,11,13,12,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step142592 : Forces 14 118 14 [1,3,0,10,8,6,11,0,12,9,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step102302 : Forces 14 118 13 [1,3,0,10,8,6,11,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step142589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142591⟩, True.intro⟩, True.intro⟩, step142592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102303 : Forces 14 118 13 [1,3,0,10,8,6,11,0,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59552 : Forces 14 118 12 [1,3,0,10,8,6,11,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102301⟩, step102302⟩, True.intro⟩, step102303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102304 : Forces 14 118 13 [1,3,0,10,8,6,0,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102305 : Forces 14 118 13 [1,3,12,10,8,6,0,11,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step102306 : Forces 14 118 13 [1,3,0,10,8,6,12,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step102307 : Forces 14 118 13 [1,3,0,10,8,6,0,11,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142593 : Forces 14 118 14 [1,3,0,10,8,6,0,11,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142594 : Forces 14 118 14 [1,3,13,10,8,6,0,11,0,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142595 : Forces 14 118 14 [1,3,0,10,8,6,13,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step142596 : Forces 14 118 14 [1,3,0,10,8,6,0,11,13,9,12,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step102308 : Forces 14 118 13 [1,3,0,10,8,6,0,11,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step142593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142595⟩, True.intro⟩, step142596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59553 : Forces 14 118 12 [1,3,0,10,8,6,0,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102306⟩, True.intro⟩, step102307⟩, True.intro⟩, step102308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102309 : Forces 14 118 13 [1,3,0,10,8,6,0,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c834518828c2),(2,p 0xd9ab5154c839839ca24418820c2),(2,p 0xd5ac9a239cc1c318818c2)] ?_
  decide +kernel

theorem step102310 : Forces 14 118 13 [1,3,12,10,8,6,0,0,11,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step102311 : Forces 14 118 13 [1,3,0,10,8,6,12,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step102312 : Forces 14 118 13 [1,3,0,10,8,6,0,12,11,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142597 : Forces 14 118 14 [1,3,0,10,8,6,0,0,11,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step142598 : Forces 14 118 14 [1,3,13,10,8,6,0,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142599 : Forces 14 118 14 [1,3,0,10,8,6,13,0,11,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step142600 : Forces 14 118 14 [1,3,0,10,8,6,0,13,11,9,12,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step102313 : Forces 14 118 13 [1,3,0,10,8,6,0,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step142597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142599⟩, step142600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59554 : Forces 14 118 12 [1,3,0,10,8,6,0,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102311⟩, step102312⟩, True.intro⟩, True.intro⟩, step102313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59555 : Forces 14 118 12 [1,3,0,10,8,6,0,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32045 : Forces 14 118 11 [1,3,0,10,8,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59552⟩, step59553⟩, step59554⟩, True.intro⟩, step59555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59556 : Forces 14 118 12 [1,3,0,0,8,6,10,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step59557 : Forces 14 118 12 [1,3,11,0,8,6,10,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step102314 : Forces 14 118 13 [1,3,0,11,8,6,10,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102315 : Forces 14 118 13 [1,3,12,11,8,6,10,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step142601 : Forces 14 118 14 [1,3,0,11,8,6,10,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142602 : Forces 14 118 14 [1,3,13,11,8,6,10,12,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step142603 : Forces 14 118 14 [1,3,0,11,8,6,10,12,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step142604 : Forces 14 118 14 [1,3,0,11,8,6,10,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step102316 : Forces 14 118 13 [1,3,0,11,8,6,10,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142603⟩, True.intro⟩, step142604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142605 : Forces 14 118 14 [1,3,0,11,8,6,10,0,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142606 : Forces 14 118 14 [1,3,13,11,8,6,10,0,12,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step142607 : Forces 14 118 14 [1,3,0,11,8,6,10,13,12,9,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step176251 : Forces 14 118 16 [1,3,0,11,8,6,10,0,12,9,13,5,2] [15] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step176252 : Forces 14 118 16 [1,3,15,11,8,6,10,0,12,9,13,5,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step176253 : Forces 14 118 16 [1,3,0,11,8,6,10,15,12,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 27 ?_
  decide +kernel

theorem step165947 : Forces 14 118 15 [1,3,0,11,8,6,10,0,12,9,13,5,2] [] Required := by
  refine splitGap ?_ step176251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142608 : Forces 14 118 14 [1,3,0,11,8,6,10,0,12,9,13,5,2] [] Required := by
  refine advance 4 6 ?_ step165947
  decide +kernel

theorem step102317 : Forces 14 118 13 [1,3,0,11,8,6,10,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step142605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142607⟩, True.intro⟩, True.intro⟩, step142608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102318 : Forces 14 118 13 [1,3,0,11,8,6,10,0,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59558 : Forces 14 118 12 [1,3,0,11,8,6,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102316⟩, step102317⟩, True.intro⟩, step102318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102319 : Forces 14 118 13 [1,3,0,0,8,6,10,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102320 : Forces 14 118 13 [1,3,12,0,8,6,10,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step142609 : Forces 14 118 14 [1,3,0,12,8,6,10,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142610 : Forces 14 118 14 [1,3,13,12,8,6,10,11,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step142611 : Forces 14 118 14 [1,3,0,12,8,6,10,11,13,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step142612 : Forces 14 118 14 [1,3,0,12,8,6,10,11,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102321 : Forces 14 118 13 [1,3,0,12,8,6,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142611⟩, True.intro⟩, step142612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102322 : Forces 14 118 13 [1,3,0,0,8,6,10,11,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step102323 : Forces 14 118 13 [1,3,0,0,8,6,10,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step59559 : Forces 14 118 12 [1,3,0,0,8,6,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102320⟩, step102321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102322⟩, True.intro⟩, step102323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102324 : Forces 14 118 13 [1,3,0,0,8,6,10,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102325 : Forces 14 118 13 [1,3,12,0,8,6,10,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step102326 : Forces 14 118 13 [1,3,0,12,8,6,10,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step142613 : Forces 14 118 14 [1,3,0,0,8,6,10,12,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142614 : Forces 14 118 14 [1,3,13,0,8,6,10,12,11,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step142615 : Forces 14 118 14 [1,3,0,13,8,6,10,12,11,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142616 : Forces 14 118 14 [1,3,0,0,8,6,10,12,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102327 : Forces 14 118 13 [1,3,0,0,8,6,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step142613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142614⟩, step142615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102328 : Forces 14 118 13 [1,3,0,0,8,6,10,0,11,9,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step59560 : Forces 14 118 12 [1,3,0,0,8,6,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102325⟩, step102326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102327⟩, True.intro⟩, True.intro⟩, step102328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59561 : Forces 14 118 12 [1,3,0,0,8,6,10,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32046 : Forces 14 118 11 [1,3,0,0,8,6,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59557⟩, step59558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59559⟩, step59560⟩, True.intro⟩, step59561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59562 : Forces 14 118 12 [1,3,0,0,8,6,0,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step59563 : Forces 14 118 12 [1,3,11,0,8,6,0,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step102329 : Forces 14 118 13 [1,3,0,11,8,6,0,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102330 : Forces 14 118 13 [1,3,12,11,8,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step142617 : Forces 14 118 14 [1,3,0,11,8,6,12,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142618 : Forces 14 118 14 [1,3,13,11,8,6,12,10,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step142619 : Forces 14 118 14 [1,3,0,11,8,6,12,10,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step142620 : Forces 14 118 14 [1,3,0,11,8,6,12,10,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step102331 : Forces 14 118 13 [1,3,0,11,8,6,12,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142619⟩, True.intro⟩, step142620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102332 : Forces 14 118 13 [1,3,0,11,8,6,0,10,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step102333 : Forces 14 118 13 [1,3,0,11,8,6,0,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59564 : Forces 14 118 12 [1,3,0,11,8,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102331⟩, True.intro⟩, step102332⟩, True.intro⟩, step102333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102334 : Forces 14 118 13 [1,3,0,0,8,6,11,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step142621 : Forces 14 118 14 [1,3,12,0,8,6,11,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step142622 : Forces 14 118 14 [1,3,12,13,8,6,11,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step186555 : Forces 14 118 19 [1,3,12,0,8,6,11,10,13,9,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186556 : Forces 14 118 19 [1,3,12,18,8,6,11,10,13,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step186557 : Forces 14 118 19 [1,3,12,0,8,6,11,10,13,9,18,5,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step185484 : Forces 14 118 18 [1,3,12,0,8,6,11,10,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step186555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182324 : Forces 14 118 17 [1,3,12,0,8,6,11,10,13,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step185484
  decide +kernel

theorem step176254 : Forces 14 118 16 [1,3,12,0,8,6,11,10,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182324
  decide +kernel

theorem step165948 : Forces 14 118 15 [1,3,12,0,8,6,11,10,13,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step176254
  decide +kernel

theorem step142623 : Forces 14 118 14 [1,3,12,0,8,6,11,10,13,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165948
  decide +kernel

theorem step142624 : Forces 14 118 14 [1,3,12,0,8,6,11,10,0,9,13,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step102335 : Forces 14 118 13 [1,3,12,0,8,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142623⟩, True.intro⟩, step142624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142625 : Forces 14 118 14 [1,3,0,12,8,6,11,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142626 : Forces 14 118 14 [1,3,13,12,8,6,11,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142627 : Forces 14 118 14 [1,3,0,12,8,6,11,10,13,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142628 : Forces 14 118 14 [1,3,0,12,8,6,11,10,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102336 : Forces 14 118 13 [1,3,0,12,8,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142627⟩, True.intro⟩, step142628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102337 : Forces 14 118 13 [1,3,0,0,8,6,11,10,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step102338 : Forces 14 118 13 [1,3,0,0,8,6,11,10,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59565 : Forces 14 118 12 [1,3,0,0,8,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102335⟩, step102336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102337⟩, True.intro⟩, step102338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102339 : Forces 14 118 13 [1,3,0,0,8,6,0,10,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step142629 : Forces 14 118 14 [1,3,12,0,8,6,0,10,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step142630 : Forces 14 118 14 [1,3,12,13,8,6,0,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step185485 : Forces 14 118 18 [1,3,12,0,8,6,13,10,11,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185486 : Forces 14 118 18 [1,3,12,17,8,6,13,10,11,9,0,5,2] [] Required := by
  refine collision 2 6 6 10 43 ?_
  decide +kernel

theorem step185487 : Forces 14 118 18 [1,3,12,0,8,6,13,10,11,9,17,5,2] [] Required := by
  refine collision 4 8 8 11 37 ?_
  decide +kernel

theorem step182325 : Forces 14 118 17 [1,3,12,0,8,6,13,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step185485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176255 : Forces 14 118 16 [1,3,12,0,8,6,13,10,11,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182325
  decide +kernel

theorem step165949 : Forces 14 118 15 [1,3,12,0,8,6,13,10,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step176255
  decide +kernel

theorem step142631 : Forces 14 118 14 [1,3,12,0,8,6,13,10,11,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165949
  decide +kernel

theorem step142632 : Forces 14 118 14 [1,3,12,0,8,6,0,10,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102340 : Forces 14 118 13 [1,3,12,0,8,6,0,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step142629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142630⟩, True.intro⟩, True.intro⟩, step142631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102341 : Forces 14 118 13 [1,3,0,12,8,6,0,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step142633 : Forces 14 118 14 [1,3,0,0,8,6,12,10,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step176256 : Forces 14 118 16 [1,3,13,0,8,6,12,10,11,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step176257 : Forces 14 118 16 [1,3,13,15,8,6,12,10,11,9,0,5,2] [] Required := by
  refine collision 2 6 6 10 42 ?_
  decide +kernel

theorem step176258 : Forces 14 118 16 [1,3,13,0,8,6,12,10,11,9,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step165950 : Forces 14 118 15 [1,3,13,0,8,6,12,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step176256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142634 : Forces 14 118 14 [1,3,13,0,8,6,12,10,11,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165950
  decide +kernel

theorem step142635 : Forces 14 118 14 [1,3,0,13,8,6,12,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142636 : Forces 14 118 14 [1,3,0,0,8,6,12,10,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102342 : Forces 14 118 13 [1,3,0,0,8,6,12,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step142633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142634⟩, step142635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102343 : Forces 14 118 13 [1,3,0,0,8,6,0,10,11,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59566 : Forces 14 118 12 [1,3,0,0,8,6,0,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102340⟩, step102341⟩, True.intro⟩, True.intro⟩, step102342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102344 : Forces 14 118 13 [1,3,0,0,8,6,0,10,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step102345 : Forces 14 118 13 [1,3,12,0,8,6,0,10,0,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102346 : Forces 14 118 13 [1,3,0,12,8,6,0,10,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step102347 : Forces 14 118 13 [1,3,0,0,8,6,12,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step142637 : Forces 14 118 14 [1,3,0,0,8,6,0,10,12,9,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step142638 : Forces 14 118 14 [1,3,13,0,8,6,0,10,12,9,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142639 : Forces 14 118 14 [1,3,0,13,8,6,0,10,12,9,11,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step142640 : Forces 14 118 14 [1,3,0,0,8,6,13,10,12,9,11,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step102348 : Forces 14 118 13 [1,3,0,0,8,6,0,10,12,9,11,5,2] [] Required := by
  refine splitGap ?_ step142637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142638⟩, step142639⟩, True.intro⟩, True.intro⟩, step142640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59567 : Forces 14 118 12 [1,3,0,0,8,6,0,10,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step102344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102345⟩, step102346⟩, True.intro⟩, True.intro⟩, step102347⟩, True.intro⟩, step102348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32047 : Forces 14 118 11 [1,3,0,0,8,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59563⟩, step59564⟩, True.intro⟩, True.intro⟩, step59565⟩, True.intro⟩, step59566⟩, True.intro⟩, step59567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59568 : Forces 14 118 12 [1,3,0,0,8,6,0,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step59569 : Forces 14 118 12 [1,3,11,0,8,6,0,0,10,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step59570 : Forces 14 118 12 [1,3,0,11,8,6,0,0,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step102349 : Forces 14 118 13 [1,3,0,0,8,6,11,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102350 : Forces 14 118 13 [1,3,12,0,8,6,11,0,10,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step142641 : Forces 14 118 14 [1,3,0,12,8,6,11,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142642 : Forces 14 118 14 [1,3,13,12,8,6,11,0,10,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142643 : Forces 14 118 14 [1,3,0,12,8,6,11,13,10,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142644 : Forces 14 118 14 [1,3,0,12,8,6,11,0,10,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102351 : Forces 14 118 13 [1,3,0,12,8,6,11,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142643⟩, True.intro⟩, True.intro⟩, step142644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142645 : Forces 14 118 14 [1,3,0,0,8,6,11,12,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142646 : Forces 14 118 14 [1,3,13,0,8,6,11,12,10,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142647 : Forces 14 118 14 [1,3,0,13,8,6,11,12,10,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142648 : Forces 14 118 14 [1,3,0,0,8,6,11,12,10,9,13,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step102352 : Forces 14 118 13 [1,3,0,0,8,6,11,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142646⟩, step142647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102353 : Forces 14 118 13 [1,3,0,0,8,6,11,0,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59571 : Forces 14 118 12 [1,3,0,0,8,6,11,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step102349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102350⟩, step102351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102352⟩, True.intro⟩, True.intro⟩, step102353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102354 : Forces 14 118 13 [1,3,0,0,8,6,0,11,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step142649 : Forces 14 118 14 [1,3,12,0,8,6,0,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step142650 : Forces 14 118 14 [1,3,12,13,8,6,0,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142651 : Forces 14 118 14 [1,3,12,0,8,6,13,11,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step142652 : Forces 14 118 14 [1,3,12,0,8,6,0,11,10,9,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step102355 : Forces 14 118 13 [1,3,12,0,8,6,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142650⟩, True.intro⟩, True.intro⟩, step142651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102356 : Forces 14 118 13 [1,3,0,12,8,6,0,11,10,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142653 : Forces 14 118 14 [1,3,0,0,8,6,12,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step176259 : Forces 14 118 16 [1,3,13,0,8,6,12,11,10,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step176260 : Forces 14 118 16 [1,3,13,15,8,6,12,11,10,9,0,5,2] [] Required := by
  refine collision 2 6 6 10 42 ?_
  decide +kernel

theorem step176261 : Forces 14 118 16 [1,3,13,0,8,6,12,11,10,9,15,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step165951 : Forces 14 118 15 [1,3,13,0,8,6,12,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step176259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142654 : Forces 14 118 14 [1,3,13,0,8,6,12,11,10,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165951
  decide +kernel

theorem step142655 : Forces 14 118 14 [1,3,0,13,8,6,12,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142656 : Forces 14 118 14 [1,3,0,0,8,6,12,11,10,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step102357 : Forces 14 118 13 [1,3,0,0,8,6,12,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142654⟩, step142655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102358 : Forces 14 118 13 [1,3,0,0,8,6,0,11,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59572 : Forces 14 118 12 [1,3,0,0,8,6,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step102354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102355⟩, step102356⟩, True.intro⟩, True.intro⟩, step102357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102359 : Forces 14 118 13 [1,3,0,0,8,6,0,0,10,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step102360 : Forces 14 118 13 [1,3,12,0,8,6,0,0,10,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102361 : Forces 14 118 13 [1,3,0,12,8,6,0,0,10,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step102362 : Forces 14 118 13 [1,3,0,0,8,6,12,0,10,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step142657 : Forces 14 118 14 [1,3,0,0,8,6,0,12,10,9,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step142658 : Forces 14 118 14 [1,3,13,0,8,6,0,12,10,9,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142659 : Forces 14 118 14 [1,3,0,13,8,6,0,12,10,9,11,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step142660 : Forces 14 118 14 [1,3,0,0,8,6,13,12,10,9,11,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step102363 : Forces 14 118 13 [1,3,0,0,8,6,0,12,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step142657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142658⟩, step142659⟩, True.intro⟩, True.intro⟩, step142660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59573 : Forces 14 118 12 [1,3,0,0,8,6,0,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step102359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102360⟩, step102361⟩, True.intro⟩, True.intro⟩, step102362⟩, step102363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32048 : Forces 14 118 11 [1,3,0,0,8,6,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step59568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59569⟩, step59570⟩, True.intro⟩, True.intro⟩, step59571⟩, step59572⟩, True.intro⟩, True.intro⟩, step59573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32049 : Forces 14 118 11 [1,3,0,0,8,6,0,0,0,9,10,5,2] [] Required := by
  refine priced 3 [(1,p 0xaa688e730d1c318818c2)] ?_
  decide +kernel

theorem step17382 : Forces 14 118 10 [1,3,0,0,8,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32044⟩, step32045⟩, True.intro⟩, True.intro⟩, step32046⟩, step32047⟩, step32048⟩, True.intro⟩, step32049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17383 : Forces 14 118 10 [1,3,0,0,8,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step17384 : Forces 14 118 10 [1,3,0,0,0,6,8,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step17385 : Forces 14 118 10 [1,3,9,0,0,6,8,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175532108162108)] ?_
  decide +kernel

end Pure14L118
