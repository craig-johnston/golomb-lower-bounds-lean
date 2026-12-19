import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40835 : Forces 14 118 11 [1,6,0,0,9,8,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step40836 : Forces 14 118 11 [1,6,10,0,9,8,0,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step78540 : Forces 14 118 12 [1,6,0,10,9,8,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step78541 : Forces 14 118 12 [1,6,11,10,9,8,0,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step78542 : Forces 14 118 12 [1,6,0,10,9,8,11,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step126677 : Forces 14 118 13 [1,6,0,10,9,8,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126678 : Forces 14 118 13 [1,6,12,10,9,8,0,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step157735 : Forces 14 118 14 [1,6,0,10,9,8,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157736 : Forces 14 118 14 [1,6,13,10,9,8,12,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step157737 : Forces 14 118 14 [1,6,0,10,9,8,12,11,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157738 : Forces 14 118 14 [1,6,0,10,9,8,12,11,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step126679 : Forces 14 118 13 [1,6,0,10,9,8,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157737⟩, True.intro⟩, step157738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126680 : Forces 14 118 13 [1,6,0,10,9,8,0,11,12,4,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step126681 : Forces 14 118 13 [1,6,0,10,9,8,0,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78543 : Forces 14 118 12 [1,6,0,10,9,8,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126679⟩, True.intro⟩, step126680⟩, True.intro⟩, step126681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78544 : Forces 14 118 12 [1,6,0,10,9,8,0,0,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step78545 : Forces 14 118 12 [1,6,0,10,9,8,0,0,0,4,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x2a9a239cc24318818c2),(1,p 0x5513c739818c6)] ?_
  decide +kernel

theorem step40837 : Forces 14 118 11 [1,6,0,10,9,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78542⟩, step78543⟩, step78544⟩, True.intro⟩, step78545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78546 : Forces 14 118 12 [1,6,0,0,9,8,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step78547 : Forces 14 118 12 [1,6,11,0,9,8,10,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step126682 : Forces 14 118 13 [1,6,0,11,9,8,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step126683 : Forces 14 118 13 [1,6,12,11,9,8,10,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step157739 : Forces 14 118 14 [1,6,0,11,9,8,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157740 : Forces 14 118 14 [1,6,13,11,9,8,10,12,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step157741 : Forces 14 118 14 [1,6,0,11,9,8,10,12,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157742 : Forces 14 118 14 [1,6,0,11,9,8,10,12,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126684 : Forces 14 118 13 [1,6,0,11,9,8,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157741⟩, True.intro⟩, step157742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126685 : Forces 14 118 13 [1,6,0,11,9,8,10,0,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126686 : Forces 14 118 13 [1,6,0,11,9,8,10,0,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78548 : Forces 14 118 12 [1,6,0,11,9,8,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126684⟩, step126685⟩, True.intro⟩, step126686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126687 : Forces 14 118 13 [1,6,0,0,9,8,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126688 : Forces 14 118 13 [1,6,12,0,9,8,10,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step126689 : Forces 14 118 13 [1,6,0,12,9,8,10,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126690 : Forces 14 118 13 [1,6,0,0,9,8,10,11,12,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step126691 : Forces 14 118 13 [1,6,0,0,9,8,10,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78549 : Forces 14 118 12 [1,6,0,0,9,8,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126688⟩, step126689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126690⟩, True.intro⟩, step126691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126692 : Forces 14 118 13 [1,6,0,0,9,8,10,0,11,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step126693 : Forces 14 118 13 [1,6,12,0,9,8,10,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step126694 : Forces 14 118 13 [1,6,0,12,9,8,10,0,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126695 : Forces 14 118 13 [1,6,0,0,9,8,10,12,11,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step126696 : Forces 14 118 13 [1,6,0,0,9,8,10,0,11,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78550 : Forces 14 118 12 [1,6,0,0,9,8,10,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step126692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126693⟩, step126694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126695⟩, True.intro⟩, True.intro⟩, step126696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78551 : Forces 14 118 12 [1,6,0,0,9,8,10,0,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step40838 : Forces 14 118 11 [1,6,0,0,9,8,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78547⟩, step78548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78549⟩, step78550⟩, True.intro⟩, step78551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78552 : Forces 14 118 12 [1,6,0,0,9,8,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step78553 : Forces 14 118 12 [1,6,11,0,9,8,0,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step126697 : Forces 14 118 13 [1,6,0,11,9,8,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126698 : Forces 14 118 13 [1,6,12,11,9,8,0,10,0,4,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x366ad46cc4a0a92730839441c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step126699 : Forces 14 118 13 [1,6,0,11,9,8,12,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step126700 : Forces 14 118 13 [1,6,0,11,9,8,0,10,12,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step126701 : Forces 14 118 13 [1,6,0,11,9,8,0,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78554 : Forces 14 118 12 [1,6,0,11,9,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126699⟩, True.intro⟩, step126700⟩, True.intro⟩, step126701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126702 : Forces 14 118 13 [1,6,0,0,9,8,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126703 : Forces 14 118 13 [1,6,12,0,9,8,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step126704 : Forces 14 118 13 [1,6,0,12,9,8,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126705 : Forces 14 118 13 [1,6,0,0,9,8,11,10,12,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab40f34518828c2),(454,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step126706 : Forces 14 118 13 [1,6,0,0,9,8,11,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78555 : Forces 14 118 12 [1,6,0,0,9,8,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126703⟩, step126704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126705⟩, True.intro⟩, step126706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78556 : Forces 14 118 12 [1,6,0,0,9,8,0,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step78557 : Forces 14 118 12 [1,6,0,0,9,8,0,10,0,4,11,3,2] [] Required := by
  refine priced 9999 [(294,p 0xd9a941524e610729134618830c2),(294,p 0xd9a941524e610729134518828c2),(1177,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step40839 : Forces 14 118 11 [1,6,0,0,9,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78553⟩, step78554⟩, True.intro⟩, True.intro⟩, step78555⟩, True.intro⟩, step78556⟩, True.intro⟩, step78557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78558 : Forces 14 118 12 [1,6,0,0,9,8,0,0,10,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step78559 : Forces 14 118 12 [1,6,11,0,9,8,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step78560 : Forces 14 118 12 [1,6,0,11,9,8,0,0,10,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step126707 : Forces 14 118 13 [1,6,0,0,9,8,11,0,10,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step126708 : Forces 14 118 13 [1,6,12,0,9,8,11,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step126709 : Forces 14 118 13 [1,6,0,12,9,8,11,0,10,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126710 : Forces 14 118 13 [1,6,0,0,9,8,11,12,10,4,0,3,2] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad2356818b38f34518828c2),(682,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step126711 : Forces 14 118 13 [1,6,0,0,9,8,11,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78561 : Forces 14 118 12 [1,6,0,0,9,8,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step126707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126708⟩, step126709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126710⟩, True.intro⟩, True.intro⟩, step126711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78562 : Forces 14 118 12 [1,6,0,0,9,8,0,11,10,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step78563 : Forces 14 118 12 [1,6,0,0,9,8,0,0,10,4,11,3,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step40840 : Forces 14 118 11 [1,6,0,0,9,8,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step78558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78559⟩, step78560⟩, True.intro⟩, True.intro⟩, step78561⟩, step78562⟩, True.intro⟩, True.intro⟩, step78563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40841 : Forces 14 118 11 [1,6,0,0,9,8,0,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step21826 : Forces 14 118 10 [1,6,0,0,9,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40836⟩, step40837⟩, True.intro⟩, True.intro⟩, step40838⟩, step40839⟩, step40840⟩, True.intro⟩, step40841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40842 : Forces 14 118 11 [1,6,0,0,0,8,9,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step40843 : Forces 14 118 11 [1,6,10,0,0,8,9,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step78564 : Forces 14 118 12 [1,6,0,10,0,8,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78565 : Forces 14 118 12 [1,6,11,10,0,8,9,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step126712 : Forces 14 118 13 [1,6,0,10,11,8,9,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step126713 : Forces 14 118 13 [1,6,12,10,11,8,9,0,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step126714 : Forces 14 118 13 [1,6,0,10,11,8,9,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126715 : Forces 14 118 13 [1,6,0,10,11,8,9,0,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126716 : Forces 14 118 13 [1,6,0,10,11,8,9,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78566 : Forces 14 118 12 [1,6,0,10,11,8,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126714⟩, step126715⟩, True.intro⟩, step126716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126717 : Forces 14 118 13 [1,6,0,10,0,8,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126718 : Forces 14 118 13 [1,6,12,10,0,8,9,11,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step126719 : Forces 14 118 13 [1,6,0,10,12,8,9,11,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step126720 : Forces 14 118 13 [1,6,0,10,0,8,9,11,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126721 : Forces 14 118 13 [1,6,0,10,0,8,9,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78567 : Forces 14 118 12 [1,6,0,10,0,8,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126718⟩, True.intro⟩, step126719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126720⟩, True.intro⟩, step126721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78568 : Forces 14 118 12 [1,6,0,10,0,8,9,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78569 : Forces 14 118 12 [1,6,0,10,0,8,9,0,0,4,11,3,2] [] Required := by
  refine priced 16 [(2,p 0xdaa420e21061e314824418820c2),(1,p 0x55121071a314824318818c2)] ?_
  decide +kernel

theorem step40844 : Forces 14 118 11 [1,6,0,10,0,8,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78565⟩, True.intro⟩, step78566⟩, True.intro⟩, True.intro⟩, step78567⟩, step78568⟩, True.intro⟩, step78569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78570 : Forces 14 118 12 [1,6,0,0,10,8,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step78571 : Forces 14 118 12 [1,6,11,0,10,8,9,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step126722 : Forces 14 118 13 [1,6,0,11,10,8,9,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step126723 : Forces 14 118 13 [1,6,12,11,10,8,9,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step126724 : Forces 14 118 13 [1,6,0,11,10,8,9,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126725 : Forces 14 118 13 [1,6,0,11,10,8,9,0,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126726 : Forces 14 118 13 [1,6,0,11,10,8,9,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78572 : Forces 14 118 12 [1,6,0,11,10,8,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126724⟩, step126725⟩, True.intro⟩, step126726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126727 : Forces 14 118 13 [1,6,0,0,10,8,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126728 : Forces 14 118 13 [1,6,12,0,10,8,9,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step157743 : Forces 14 118 14 [1,6,0,12,10,8,9,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157744 : Forces 14 118 14 [1,6,13,12,10,8,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step157745 : Forces 14 118 14 [1,6,0,12,10,8,9,11,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157746 : Forces 14 118 14 [1,6,0,12,10,8,9,11,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step126729 : Forces 14 118 13 [1,6,0,12,10,8,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157745⟩, True.intro⟩, step157746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126730 : Forces 14 118 13 [1,6,0,0,10,8,9,11,12,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step126731 : Forces 14 118 13 [1,6,0,0,10,8,9,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78573 : Forces 14 118 12 [1,6,0,0,10,8,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126728⟩, step126729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126730⟩, True.intro⟩, step126731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126732 : Forces 14 118 13 [1,6,0,0,10,8,9,0,11,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step126733 : Forces 14 118 13 [1,6,12,0,10,8,9,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step126734 : Forces 14 118 13 [1,6,0,12,10,8,9,0,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126735 : Forces 14 118 13 [1,6,0,0,10,8,9,12,11,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step126736 : Forces 14 118 13 [1,6,0,0,10,8,9,0,11,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78574 : Forces 14 118 12 [1,6,0,0,10,8,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step126732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126733⟩, step126734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126735⟩, True.intro⟩, True.intro⟩, step126736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78575 : Forces 14 118 12 [1,6,0,0,10,8,9,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step40845 : Forces 14 118 11 [1,6,0,0,10,8,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78571⟩, step78572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78573⟩, step78574⟩, True.intro⟩, step78575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78576 : Forces 14 118 12 [1,6,0,0,0,8,9,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step78577 : Forces 14 118 12 [1,6,11,0,0,8,9,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step126737 : Forces 14 118 13 [1,6,0,11,0,8,9,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126738 : Forces 14 118 13 [1,6,12,11,0,8,9,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step157747 : Forces 14 118 14 [1,6,0,11,12,8,9,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157748 : Forces 14 118 14 [1,6,13,11,12,8,9,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step157749 : Forces 14 118 14 [1,6,0,11,12,8,9,10,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157750 : Forces 14 118 14 [1,6,0,11,12,8,9,10,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step126739 : Forces 14 118 13 [1,6,0,11,12,8,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157749⟩, True.intro⟩, step157750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126740 : Forces 14 118 13 [1,6,0,11,0,8,9,10,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126741 : Forces 14 118 13 [1,6,0,11,0,8,9,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78578 : Forces 14 118 12 [1,6,0,11,0,8,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126738⟩, True.intro⟩, step126739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126740⟩, True.intro⟩, step126741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78579 : Forces 14 118 12 [1,6,0,0,11,8,9,10,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step78580 : Forces 14 118 12 [1,6,0,0,0,8,9,10,11,4,0,3,2] [] Required := by
  refine priced 61 [(1,p 0xd9ab50d5a462d044f34518828c2),(4,p 0xd9ab50d5a45ad044f34518828c2),(1,p 0xd9ab50d5a45ad044d24418820c2)] ?_
  decide +kernel

theorem step78581 : Forces 14 118 12 [1,6,0,0,0,8,9,10,0,4,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x2e525034d1c318818c2),(2,p 0x264a503491c318818c2),(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step40846 : Forces 14 118 11 [1,6,0,0,0,8,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78577⟩, step78578⟩, step78579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78580⟩, True.intro⟩, step78581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78582 : Forces 14 118 12 [1,6,0,0,0,8,9,0,10,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step78583 : Forces 14 118 12 [1,6,11,0,0,8,9,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step78584 : Forces 14 118 12 [1,6,0,11,0,8,9,0,10,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78585 : Forces 14 118 12 [1,6,0,0,11,8,9,0,10,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e290610828f34518828c2),(172,p 0x1b356a1ab495290710830d2c418820c2)] ?_
  decide +kernel

theorem step78586 : Forces 14 118 12 [1,6,0,0,0,8,9,11,10,4,0,3,2] [] Required := by
  refine priced 61 [(1,p 0xd9ab50d5a462d044f34518828c2),(4,p 0xd9ab50d5a45ad044f34518828c2),(1,p 0xd9ab50d5a45ad044d24418820c2)] ?_
  decide +kernel

theorem step78587 : Forces 14 118 12 [1,6,0,0,0,8,9,0,10,4,11,3,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step40847 : Forces 14 118 11 [1,6,0,0,0,8,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step78582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78583⟩, step78584⟩, step78585⟩, True.intro⟩, True.intro⟩, step78586⟩, True.intro⟩, True.intro⟩, step78587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40848 : Forces 14 118 11 [1,6,0,0,0,8,9,0,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step21827 : Forces 14 118 10 [1,6,0,0,0,8,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40843⟩, step40844⟩, step40845⟩, True.intro⟩, True.intro⟩, step40846⟩, step40847⟩, True.intro⟩, step40848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40849 : Forces 14 118 11 [1,6,0,0,0,8,0,9,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step78588 : Forces 14 118 12 [1,6,10,0,0,8,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step126742 : Forces 14 118 13 [1,6,10,11,0,8,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step126743 : Forces 14 118 13 [1,6,10,11,12,8,0,9,0,4,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x366ad46cc4a0a94730839439c8),(1,p 0x366ad46cb4a0a94730839439c8),(3,p 0x366ad46cb4a0a92730839439c8),(1,p 0x366ad46ca4a0a92730839439c8),(1,p 0x1b356a36525054839841ca),(1,p 0x1b356a2e525054839841ca),(4,p 0x1b356a2a525044839839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step126744 : Forces 14 118 13 [1,6,10,11,0,8,12,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step126745 : Forces 14 118 13 [1,6,10,11,0,8,0,9,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126746 : Forces 14 118 13 [1,6,10,11,0,8,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78589 : Forces 14 118 12 [1,6,10,11,0,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126743⟩, True.intro⟩, step126744⟩, True.intro⟩, step126745⟩, True.intro⟩, step126746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126747 : Forces 14 118 13 [1,6,10,0,11,8,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126748 : Forces 14 118 13 [1,6,10,12,11,8,0,9,0,4,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x366ad46cc4a0a94730839439c8),(1,p 0x366ad46cb4a0a94730839439c8),(3,p 0x366ad46cb4a0a92730839439c8),(1,p 0x366ad46ca4a0a92730839439c8),(1,p 0x1b356a36525054839841ca),(1,p 0x1b356a2e525054839841ca),(4,p 0x1b356a2a525044839839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step157751 : Forces 14 118 14 [1,6,10,0,11,8,12,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157752 : Forces 14 118 14 [1,6,10,13,11,8,12,9,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step157753 : Forces 14 118 14 [1,6,10,0,11,8,12,9,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157754 : Forces 14 118 14 [1,6,10,0,11,8,12,9,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step126749 : Forces 14 118 13 [1,6,10,0,11,8,12,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157753⟩, True.intro⟩, step157754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126750 : Forces 14 118 13 [1,6,10,0,11,8,0,9,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126751 : Forces 14 118 13 [1,6,10,0,11,8,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78590 : Forces 14 118 12 [1,6,10,0,11,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126748⟩, True.intro⟩, True.intro⟩, step126749⟩, True.intro⟩, step126750⟩, True.intro⟩, step126751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126752 : Forces 14 118 13 [1,6,10,0,0,8,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126753 : Forces 14 118 13 [1,6,10,12,0,8,11,9,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step126754 : Forces 14 118 13 [1,6,10,0,12,8,11,9,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step126755 : Forces 14 118 13 [1,6,10,0,0,8,11,9,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126756 : Forces 14 118 13 [1,6,10,0,0,8,11,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78591 : Forces 14 118 12 [1,6,10,0,0,8,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126753⟩, step126754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126755⟩, True.intro⟩, step126756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78592 : Forces 14 118 12 [1,6,10,0,0,8,0,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41528e62278c41852082902)] ?_
  decide +kernel

theorem step78593 : Forces 14 118 12 [1,6,10,0,0,8,0,9,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40850 : Forces 14 118 11 [1,6,10,0,0,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78589⟩, step78590⟩, True.intro⟩, step78591⟩, True.intro⟩, step78592⟩, True.intro⟩, step78593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78594 : Forces 14 118 12 [1,6,0,10,0,8,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step126757 : Forces 14 118 13 [1,6,11,10,0,8,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step126758 : Forces 14 118 13 [1,6,11,10,12,8,0,9,0,4,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x366ad46cc4a0a94730839439c8),(1,p 0x366ad46cb4a0a94730839439c8),(3,p 0x366ad46cb4a0a92730839439c8),(1,p 0x366ad46ca4a0a92730839439c8),(1,p 0x1b356a36525054839841ca),(1,p 0x1b356a2e525054839841ca),(4,p 0x1b356a2a525044839839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step126759 : Forces 14 118 13 [1,6,11,10,0,8,12,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step126760 : Forces 14 118 13 [1,6,11,10,0,8,0,9,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step126761 : Forces 14 118 13 [1,6,11,10,0,8,0,9,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78595 : Forces 14 118 12 [1,6,11,10,0,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126758⟩, True.intro⟩, step126759⟩, True.intro⟩, step126760⟩, True.intro⟩, step126761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126762 : Forces 14 118 13 [1,6,0,10,11,8,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126763 : Forces 14 118 13 [1,6,12,10,11,8,0,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step126764 : Forces 14 118 13 [1,6,0,10,11,8,12,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126765 : Forces 14 118 13 [1,6,0,10,11,8,0,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step126766 : Forces 14 118 13 [1,6,0,10,11,8,0,9,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 13 21 ?_
  decide +kernel

theorem step78596 : Forces 14 118 12 [1,6,0,10,11,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126764⟩, True.intro⟩, step126765⟩, True.intro⟩, step126766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126767 : Forces 14 118 13 [1,6,0,10,0,8,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126768 : Forces 14 118 13 [1,6,12,10,0,8,11,9,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step126769 : Forces 14 118 13 [1,6,0,10,12,8,11,9,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step126770 : Forces 14 118 13 [1,6,0,10,0,8,11,9,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126771 : Forces 14 118 13 [1,6,0,10,0,8,11,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step78597 : Forces 14 118 12 [1,6,0,10,0,8,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126768⟩, True.intro⟩, step126769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126770⟩, True.intro⟩, step126771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78598 : Forces 14 118 12 [1,6,0,10,0,8,0,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41528e622394834518828c2)] ?_
  decide +kernel

theorem step78599 : Forces 14 118 12 [1,6,0,10,0,8,0,9,0,4,11,3,2] [] Required := by
  refine priced 10000 [(645,p 0xd94941320e61e314824418820c2),(323,p 0xa94941320e61e314824418820c2),(645,p 0xa94941120e61e314824418820c2),(322,p 0x29292239cc34529018c6)] ?_
  decide +kernel

theorem step40851 : Forces 14 118 11 [1,6,0,10,0,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78595⟩, True.intro⟩, step78596⟩, True.intro⟩, step78597⟩, True.intro⟩, step78598⟩, True.intro⟩, step78599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78600 : Forces 14 118 12 [1,6,0,0,10,8,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step78601 : Forces 14 118 12 [1,6,11,0,10,8,0,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step126772 : Forces 14 118 13 [1,6,0,11,10,8,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126773 : Forces 14 118 13 [1,6,12,11,10,8,0,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step126774 : Forces 14 118 13 [1,6,0,11,10,8,12,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126775 : Forces 14 118 13 [1,6,0,11,10,8,0,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step126776 : Forces 14 118 13 [1,6,0,11,10,8,0,9,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 13 21 ?_
  decide +kernel

theorem step78602 : Forces 14 118 12 [1,6,0,11,10,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126774⟩, True.intro⟩, step126775⟩, True.intro⟩, step126776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126777 : Forces 14 118 13 [1,6,0,0,10,8,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126778 : Forces 14 118 13 [1,6,12,0,10,8,11,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step157755 : Forces 14 118 14 [1,6,0,12,10,8,11,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157756 : Forces 14 118 14 [1,6,13,12,10,8,11,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step157757 : Forces 14 118 14 [1,6,0,12,10,8,11,9,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step157758 : Forces 14 118 14 [1,6,0,12,10,8,11,9,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step126779 : Forces 14 118 13 [1,6,0,12,10,8,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157757⟩, True.intro⟩, step157758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126780 : Forces 14 118 13 [1,6,0,0,10,8,11,9,12,4,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x6cd5a86ad2356818b39134618830c2)] ?_
  decide +kernel

theorem step126781 : Forces 14 118 13 [1,6,0,0,10,8,11,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step78603 : Forces 14 118 12 [1,6,0,0,10,8,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126778⟩, step126779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126780⟩, True.intro⟩, step126781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78604 : Forces 14 118 12 [1,6,0,0,10,8,0,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step78605 : Forces 14 118 12 [1,6,0,0,10,8,0,9,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step40852 : Forces 14 118 11 [1,6,0,0,10,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78601⟩, step78602⟩, True.intro⟩, True.intro⟩, step78603⟩, True.intro⟩, step78604⟩, True.intro⟩, step78605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78606 : Forces 14 118 12 [1,6,0,0,0,8,10,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step78607 : Forces 14 118 12 [1,6,11,0,0,8,10,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step126782 : Forces 14 118 13 [1,6,0,11,0,8,10,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126783 : Forces 14 118 13 [1,6,12,11,0,8,10,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step157759 : Forces 14 118 14 [1,6,0,11,12,8,10,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157760 : Forces 14 118 14 [1,6,13,11,12,8,10,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step157761 : Forces 14 118 14 [1,6,0,11,12,8,10,9,13,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xd9ab50d5a45ad03c618830c2),(469,p 0x6cd5a86ad234518828c2),(469,p 0x6cd5a86ad22c418820c2)] ?_
  decide +kernel

theorem step157762 : Forces 14 118 14 [1,6,0,11,12,8,10,9,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126784 : Forces 14 118 13 [1,6,0,11,12,8,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157761⟩, True.intro⟩, step157762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126785 : Forces 14 118 13 [1,6,0,11,0,8,10,9,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126786 : Forces 14 118 13 [1,6,0,11,0,8,10,9,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step78608 : Forces 14 118 12 [1,6,0,11,0,8,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126783⟩, True.intro⟩, step126784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126785⟩, True.intro⟩, step126786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78609 : Forces 14 118 12 [1,6,0,0,11,8,10,9,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step78610 : Forces 14 118 12 [1,6,0,0,0,8,10,9,11,4,0,3,2] [] Required := by
  refine priced 61 [(1,p 0xd9ab50d5a462d044f34518828c2),(4,p 0xd9ab50d5a45ad044f34518828c2),(1,p 0xd9ab50d5a45ad044d24418820c2)] ?_
  decide +kernel

theorem step78611 : Forces 14 118 12 [1,6,0,0,0,8,10,9,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step40853 : Forces 14 118 11 [1,6,0,0,0,8,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78607⟩, step78608⟩, step78609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78610⟩, True.intro⟩, step78611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40854 : Forces 14 118 11 [1,6,0,0,0,8,0,9,10,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x6cd5a86ad235682a51cc4cf34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step40855 : Forces 14 118 11 [1,6,0,0,0,8,0,9,0,4,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21828 : Forces 14 118 10 [1,6,0,0,0,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40850⟩, step40851⟩, step40852⟩, True.intro⟩, step40853⟩, True.intro⟩, step40854⟩, True.intro⟩, step40855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21829 : Forces 14 118 10 [1,6,0,0,0,8,0,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(690,p 0xd9ab50d5a4baa51cc44f34518828c2),(344,p 0xd9ab50d5a4aaa41cc3cd2c418820c2),(345,p 0x529418c6)] ?_
  decide +kernel

theorem step21830 : Forces 14 118 10 [1,6,0,0,0,8,0,0,0,4,9,3,2] [] Required := by
  refine priced 10001 [(476,p 0x36aa241cc3cd24418820c2),(953,p 0x2e9a241cc3cd24318818c2),(476,p 0x2e9a239cc34d24318818c2),(476,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step21831 : Forces 14 118 10 [1,6,0,0,0,0,8,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
