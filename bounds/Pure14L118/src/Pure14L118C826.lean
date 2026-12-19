import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38632 : Forces 14 118 11 [1,6,0,0,9,4,0,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step73461 : Forces 14 118 12 [1,6,10,0,9,4,0,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step73462 : Forces 14 118 12 [1,6,10,11,9,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step120662 : Forces 14 118 13 [1,6,10,0,9,4,11,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step120663 : Forces 14 118 13 [1,6,10,12,9,4,11,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step170504 : Forces 14 118 15 [1,6,10,0,9,4,11,12,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170505 : Forces 14 118 15 [1,6,10,14,9,4,11,12,0,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step186651 : Forces 14 118 19 [1,6,10,0,9,4,11,12,14,8,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186652 : Forces 14 118 19 [1,6,10,18,9,4,11,12,14,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step186653 : Forces 14 118 19 [1,6,10,0,9,4,11,12,14,8,18,3,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step186044 : Forces 14 118 18 [1,6,10,0,9,4,11,12,14,8,0,3,2] [] Required := by
  refine splitGap ?_ step186651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184055 : Forces 14 118 17 [1,6,10,0,9,4,11,12,14,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step186044
  decide +kernel

theorem step179079 : Forces 14 118 16 [1,6,10,0,9,4,11,12,14,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step184055
  decide +kernel

theorem step170506 : Forces 14 118 15 [1,6,10,0,9,4,11,12,14,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179079
  decide +kernel

theorem step170507 : Forces 14 118 15 [1,6,10,0,9,4,11,12,0,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154459 : Forces 14 118 14 [1,6,10,0,9,4,11,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step170504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170506⟩, True.intro⟩, step170507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120664 : Forces 14 118 13 [1,6,10,0,9,4,11,12,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154459
  decide +kernel

theorem step170508 : Forces 14 118 15 [1,6,10,0,9,4,11,0,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170509 : Forces 14 118 15 [1,6,10,14,9,4,11,0,12,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step186654 : Forces 14 118 19 [1,6,10,0,9,4,11,14,12,8,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186655 : Forces 14 118 19 [1,6,10,18,9,4,11,14,12,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step186656 : Forces 14 118 19 [1,6,10,0,9,4,11,14,12,8,18,3,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step186045 : Forces 14 118 18 [1,6,10,0,9,4,11,14,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step186654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184056 : Forces 14 118 17 [1,6,10,0,9,4,11,14,12,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step186045
  decide +kernel

theorem step179080 : Forces 14 118 16 [1,6,10,0,9,4,11,14,12,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step184056
  decide +kernel

theorem step170510 : Forces 14 118 15 [1,6,10,0,9,4,11,14,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179080
  decide +kernel

theorem step170511 : Forces 14 118 15 [1,6,10,0,9,4,11,0,12,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154460 : Forces 14 118 14 [1,6,10,0,9,4,11,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step170508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170510⟩, True.intro⟩, True.intro⟩, step170511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120665 : Forces 14 118 13 [1,6,10,0,9,4,11,0,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154460
  decide +kernel

theorem step120666 : Forces 14 118 13 [1,6,10,0,9,4,11,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73463 : Forces 14 118 12 [1,6,10,0,9,4,11,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120664⟩, step120665⟩, True.intro⟩, step120666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120667 : Forces 14 118 13 [1,6,10,0,9,4,0,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120668 : Forces 14 118 13 [1,6,10,12,9,4,0,11,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step120669 : Forces 14 118 13 [1,6,10,0,9,4,12,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step170512 : Forces 14 118 15 [1,6,10,0,9,4,0,11,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170513 : Forces 14 118 15 [1,6,10,14,9,4,0,11,12,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step179081 : Forces 14 118 16 [1,6,10,0,9,4,14,11,12,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179082 : Forces 14 118 16 [1,6,10,15,9,4,14,11,12,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step179083 : Forces 14 118 16 [1,6,10,0,9,4,14,11,12,8,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170514 : Forces 14 118 15 [1,6,10,0,9,4,14,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step179081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170515 : Forces 14 118 15 [1,6,10,0,9,4,0,11,12,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154461 : Forces 14 118 14 [1,6,10,0,9,4,0,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step170512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170513⟩, True.intro⟩, True.intro⟩, step170514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120670 : Forces 14 118 13 [1,6,10,0,9,4,0,11,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154461
  decide +kernel

theorem step120671 : Forces 14 118 13 [1,6,10,0,9,4,0,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73464 : Forces 14 118 12 [1,6,10,0,9,4,0,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120668⟩, True.intro⟩, True.intro⟩, step120669⟩, True.intro⟩, step120670⟩, True.intro⟩, step120671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120672 : Forces 14 118 13 [1,6,10,0,9,4,0,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step120673 : Forces 14 118 13 [1,6,10,12,9,4,0,0,11,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step120674 : Forces 14 118 13 [1,6,10,0,9,4,12,0,11,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step170516 : Forces 14 118 15 [1,6,10,0,9,4,0,12,11,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170517 : Forces 14 118 15 [1,6,10,14,9,4,0,12,11,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step179084 : Forces 14 118 16 [1,6,10,0,9,4,14,12,11,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179085 : Forces 14 118 16 [1,6,10,15,9,4,14,12,11,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step179086 : Forces 14 118 16 [1,6,10,0,9,4,14,12,11,8,15,3,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step170518 : Forces 14 118 15 [1,6,10,0,9,4,14,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step179084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170519 : Forces 14 118 15 [1,6,10,0,9,4,0,12,11,8,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154462 : Forces 14 118 14 [1,6,10,0,9,4,0,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step170516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170517⟩, True.intro⟩, True.intro⟩, step170518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120675 : Forces 14 118 13 [1,6,10,0,9,4,0,12,11,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154462
  decide +kernel

theorem step120676 : Forces 14 118 13 [1,6,10,0,9,4,0,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73465 : Forces 14 118 12 [1,6,10,0,9,4,0,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120673⟩, True.intro⟩, True.intro⟩, step120674⟩, step120675⟩, True.intro⟩, True.intro⟩, step120676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73466 : Forces 14 118 12 [1,6,10,0,9,4,0,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38633 : Forces 14 118 11 [1,6,10,0,9,4,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73462⟩, True.intro⟩, True.intro⟩, step73463⟩, step73464⟩, step73465⟩, True.intro⟩, step73466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38634 : Forces 14 118 11 [1,6,0,10,9,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x6cd5a8db6a94730939441c834618830c2),(278,p 0x6cd5a8daea92730839441c834618830c2),(185,p 0x6cd5a8daa992730839439c834518828c2),(185,p 0x366ad455344839839ca24318818c2),(185,p 0x366ad455344739839ca24318818c2)] ?_
  decide +kernel

theorem step73467 : Forces 14 118 12 [1,6,0,0,9,4,10,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step120677 : Forces 14 118 13 [1,6,11,0,9,4,10,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step120678 : Forces 14 118 13 [1,6,11,12,9,4,10,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step179087 : Forces 14 118 16 [1,6,11,0,9,4,10,12,0,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179088 : Forces 14 118 16 [1,6,11,15,9,4,10,12,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step179089 : Forces 14 118 16 [1,6,11,0,9,4,10,12,15,8,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step179090 : Forces 14 118 16 [1,6,11,0,9,4,10,12,0,8,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step170520 : Forces 14 118 15 [1,6,11,0,9,4,10,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step179087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179089⟩, True.intro⟩, step179090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154463 : Forces 14 118 14 [1,6,11,0,9,4,10,12,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170520
  decide +kernel

theorem step120679 : Forces 14 118 13 [1,6,11,0,9,4,10,12,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154463
  decide +kernel

theorem step179091 : Forces 14 118 16 [1,6,11,0,9,4,10,0,12,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step179092 : Forces 14 118 16 [1,6,11,15,9,4,10,0,12,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step184057 : Forces 14 118 17 [1,6,11,0,9,4,10,15,12,8,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184058 : Forces 14 118 17 [1,6,11,16,9,4,10,15,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 27 ?_
  decide +kernel

theorem step184059 : Forces 14 118 17 [1,6,11,0,9,4,10,15,12,8,16,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step179093 : Forces 14 118 16 [1,6,11,0,9,4,10,15,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step184057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179094 : Forces 14 118 16 [1,6,11,0,9,4,10,0,12,8,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170521 : Forces 14 118 15 [1,6,11,0,9,4,10,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step179091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179093⟩, True.intro⟩, True.intro⟩, step179094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154464 : Forces 14 118 14 [1,6,11,0,9,4,10,0,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170521
  decide +kernel

theorem step120680 : Forces 14 118 13 [1,6,11,0,9,4,10,0,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154464
  decide +kernel

theorem step120681 : Forces 14 118 13 [1,6,11,0,9,4,10,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73468 : Forces 14 118 12 [1,6,11,0,9,4,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120679⟩, step120680⟩, True.intro⟩, step120681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73469 : Forces 14 118 12 [1,6,0,11,9,4,10,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step120682 : Forces 14 118 13 [1,6,0,0,9,4,10,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step179095 : Forces 14 118 16 [1,6,12,0,9,4,10,11,0,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179096 : Forces 14 118 16 [1,6,12,15,9,4,10,11,0,8,0,3,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step179097 : Forces 14 118 16 [1,6,12,0,9,4,10,11,15,8,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step179098 : Forces 14 118 16 [1,6,12,0,9,4,10,11,0,8,15,3,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step170522 : Forces 14 118 15 [1,6,12,0,9,4,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step179095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179097⟩, True.intro⟩, step179098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154465 : Forces 14 118 14 [1,6,12,0,9,4,10,11,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170522
  decide +kernel

theorem step120683 : Forces 14 118 13 [1,6,12,0,9,4,10,11,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154465
  decide +kernel

theorem step120684 : Forces 14 118 13 [1,6,0,12,9,4,10,11,0,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step120685 : Forces 14 118 13 [1,6,0,0,9,4,10,11,12,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step120686 : Forces 14 118 13 [1,6,0,0,9,4,10,11,0,8,12,3,2] [] Required := by
  refine collision 5 8 9 13 25 ?_
  decide +kernel

theorem step73470 : Forces 14 118 12 [1,6,0,0,9,4,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120683⟩, step120684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120685⟩, True.intro⟩, step120686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120687 : Forces 14 118 13 [1,6,0,0,9,4,10,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step120688 : Forces 14 118 13 [1,6,12,0,9,4,10,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120689 : Forces 14 118 13 [1,6,0,12,9,4,10,0,11,8,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120690 : Forces 14 118 13 [1,6,0,0,9,4,10,12,11,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step120691 : Forces 14 118 13 [1,6,0,0,9,4,10,0,11,8,12,3,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step73471 : Forces 14 118 12 [1,6,0,0,9,4,10,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120688⟩, step120689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120690⟩, True.intro⟩, True.intro⟩, step120691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73472 : Forces 14 118 12 [1,6,0,0,9,4,10,0,0,8,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38635 : Forces 14 118 11 [1,6,0,0,9,4,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73468⟩, step73469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73470⟩, step73471⟩, True.intro⟩, step73472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73473 : Forces 14 118 12 [1,6,0,0,9,4,0,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step120692 : Forces 14 118 13 [1,6,11,0,9,4,0,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120693 : Forces 14 118 13 [1,6,11,12,9,4,0,10,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step170523 : Forces 14 118 15 [1,6,11,0,9,4,12,10,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170524 : Forces 14 118 15 [1,6,11,14,9,4,12,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step170525 : Forces 14 118 15 [1,6,11,0,9,4,12,10,14,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step170526 : Forces 14 118 15 [1,6,11,0,9,4,12,10,0,8,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154466 : Forces 14 118 14 [1,6,11,0,9,4,12,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step170523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170525⟩, True.intro⟩, step170526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120694 : Forces 14 118 13 [1,6,11,0,9,4,12,10,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154466
  decide +kernel

theorem step170527 : Forces 14 118 15 [1,6,11,0,9,4,0,10,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170528 : Forces 14 118 15 [1,6,11,14,9,4,0,10,12,8,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a1ab48c5a0a94730839439c8),(1,p 0x1b356a1ab48b5a0a94730839439c8),(3,p 0x1b356a1ab48b5a0a92730839439c8),(1,p 0xd9ab50d5a4a92730839439c8),(1,p 0x6cd5a86ad254839841ca),(1,p 0x6cd5a85ad254839841ca),(4,p 0x366ad444839839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step170529 : Forces 14 118 15 [1,6,11,0,9,4,14,10,12,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step170530 : Forces 14 118 15 [1,6,11,0,9,4,0,10,12,8,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154467 : Forces 14 118 14 [1,6,11,0,9,4,0,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step170527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170528⟩, True.intro⟩, True.intro⟩, step170529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120695 : Forces 14 118 13 [1,6,11,0,9,4,0,10,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154467
  decide +kernel

theorem step120696 : Forces 14 118 13 [1,6,11,0,9,4,0,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73474 : Forces 14 118 12 [1,6,11,0,9,4,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120693⟩, True.intro⟩, True.intro⟩, step120694⟩, True.intro⟩, step120695⟩, True.intro⟩, step120696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73475 : Forces 14 118 12 [1,6,0,11,9,4,0,10,0,8,0,3,2] [] Required := by
  refine priced 102 [(2,p 0x366ad46cd4a0a94730939441c83c618830c2),(3,p 0x366ad46cd4a0a94730939441c834618830c2),(6,p 0x1b356a2a525044839839ca24418820c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step120697 : Forces 14 118 13 [1,6,0,0,9,4,11,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step170531 : Forces 14 118 15 [1,6,12,0,9,4,11,10,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170532 : Forces 14 118 15 [1,6,12,14,9,4,11,10,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step170533 : Forces 14 118 15 [1,6,12,0,9,4,11,10,14,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step170534 : Forces 14 118 15 [1,6,12,0,9,4,11,10,0,8,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154468 : Forces 14 118 14 [1,6,12,0,9,4,11,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step170531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170533⟩, True.intro⟩, step170534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120698 : Forces 14 118 13 [1,6,12,0,9,4,11,10,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154468
  decide +kernel

theorem step120699 : Forces 14 118 13 [1,6,0,12,9,4,11,10,0,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step120700 : Forces 14 118 13 [1,6,0,0,9,4,11,10,12,8,0,3,2] [] Required := by
  refine priced 10004 [(492,p 0x366ad435691ab4113c618830c2),(656,p 0xd9ab50d24318818c2),(163,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step120701 : Forces 14 118 13 [1,6,0,0,9,4,11,10,0,8,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73476 : Forces 14 118 12 [1,6,0,0,9,4,11,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120698⟩, step120699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120700⟩, True.intro⟩, step120701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73477 : Forces 14 118 12 [1,6,0,0,9,4,0,10,11,8,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73478 : Forces 14 118 12 [1,6,0,0,9,4,0,10,0,8,11,3,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e60e728d24318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step38636 : Forces 14 118 11 [1,6,0,0,9,4,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73474⟩, step73475⟩, True.intro⟩, True.intro⟩, step73476⟩, True.intro⟩, step73477⟩, True.intro⟩, step73478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73479 : Forces 14 118 12 [1,6,0,0,9,4,0,0,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step73480 : Forces 14 118 12 [1,6,11,0,9,4,0,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step73481 : Forces 14 118 12 [1,6,0,11,9,4,0,0,10,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step120702 : Forces 14 118 13 [1,6,0,0,9,4,11,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step120703 : Forces 14 118 13 [1,6,12,0,9,4,11,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120704 : Forces 14 118 13 [1,6,0,12,9,4,11,0,10,8,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120705 : Forces 14 118 13 [1,6,0,0,9,4,11,12,10,8,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab40f34618830c2),(416,p 0x366ad435691ab40f34518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step120706 : Forces 14 118 13 [1,6,0,0,9,4,11,0,10,8,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73482 : Forces 14 118 12 [1,6,0,0,9,4,11,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step120702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120703⟩, step120704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120705⟩, True.intro⟩, True.intro⟩, step120706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73483 : Forces 14 118 12 [1,6,0,0,9,4,0,11,10,8,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73484 : Forces 14 118 12 [1,6,0,0,9,4,0,0,10,8,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step38637 : Forces 14 118 11 [1,6,0,0,9,4,0,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step73479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73480⟩, step73481⟩, True.intro⟩, True.intro⟩, step73482⟩, step73483⟩, True.intro⟩, True.intro⟩, step73484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38638 : Forces 14 118 11 [1,6,0,0,9,4,0,0,0,8,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20748 : Forces 14 118 10 [1,6,0,0,9,4,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step38632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38633⟩, step38634⟩, True.intro⟩, True.intro⟩, step38635⟩, step38636⟩, step38637⟩, True.intro⟩, step38638⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
