import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32624 : Forces 14 118 11 [1,3,0,0,9,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step61614 : Forces 14 118 12 [1,3,10,0,9,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step61615 : Forces 14 118 12 [1,3,10,11,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step61616 : Forces 14 118 12 [1,3,10,0,9,8,11,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step61617 : Forces 14 118 12 [1,3,10,0,9,8,0,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step106590 : Forces 14 118 13 [1,3,10,0,9,8,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step106591 : Forces 14 118 13 [1,3,10,12,9,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step176770 : Forces 14 118 16 [1,3,10,0,9,8,12,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176771 : Forces 14 118 16 [1,3,10,15,9,8,12,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step176772 : Forces 14 118 16 [1,3,10,0,9,8,12,6,15,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step176773 : Forces 14 118 16 [1,3,10,0,9,8,12,6,0,11,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166639 : Forces 14 118 15 [1,3,10,0,9,8,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step176770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176772⟩, True.intro⟩, step176773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146118 : Forces 14 118 14 [1,3,10,0,9,8,12,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166639
  decide +kernel

theorem step106592 : Forces 14 118 13 [1,3,10,0,9,8,12,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step146118
  decide +kernel

theorem step176774 : Forces 14 118 16 [1,3,10,0,9,8,0,6,12,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176775 : Forces 14 118 16 [1,3,10,15,9,8,0,6,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step176776 : Forces 14 118 16 [1,3,10,0,9,8,15,6,12,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step182644 : Forces 14 118 17 [1,3,10,0,9,8,0,6,12,11,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step182645 : Forces 14 118 17 [1,3,10,16,9,8,0,6,12,11,15,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step182646 : Forces 14 118 17 [1,3,10,0,9,8,16,6,12,11,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step176777 : Forces 14 118 16 [1,3,10,0,9,8,0,6,12,11,15,5,2] [] Required := by
  refine splitGap ?_ step182644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182645⟩, True.intro⟩, True.intro⟩, step182646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166640 : Forces 14 118 15 [1,3,10,0,9,8,0,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step176774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176775⟩, True.intro⟩, True.intro⟩, step176776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146119 : Forces 14 118 14 [1,3,10,0,9,8,0,6,12,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166640
  decide +kernel

theorem step106593 : Forces 14 118 13 [1,3,10,0,9,8,0,6,12,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step146119
  decide +kernel

theorem step106594 : Forces 14 118 13 [1,3,10,0,9,8,0,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61618 : Forces 14 118 12 [1,3,10,0,9,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106591⟩, True.intro⟩, True.intro⟩, step106592⟩, True.intro⟩, step106593⟩, True.intro⟩, step106594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61619 : Forces 14 118 12 [1,3,10,0,9,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step32625 : Forces 14 118 11 [1,3,10,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61615⟩, True.intro⟩, True.intro⟩, step61616⟩, True.intro⟩, step61617⟩, step61618⟩, step61619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61620 : Forces 14 118 12 [1,3,0,10,9,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step61621 : Forces 14 118 12 [1,3,11,10,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step61622 : Forces 14 118 12 [1,3,0,10,9,8,11,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step61623 : Forces 14 118 12 [1,3,0,10,9,8,0,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step106595 : Forces 14 118 13 [1,3,0,10,9,8,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106596 : Forces 14 118 13 [1,3,12,10,9,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step146120 : Forces 14 118 14 [1,3,0,10,9,8,12,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146121 : Forces 14 118 14 [1,3,13,10,9,8,12,6,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step146122 : Forces 14 118 14 [1,3,0,10,9,8,12,6,13,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step146123 : Forces 14 118 14 [1,3,0,10,9,8,12,6,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106597 : Forces 14 118 13 [1,3,0,10,9,8,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146122⟩, True.intro⟩, step146123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106598 : Forces 14 118 13 [1,3,0,10,9,8,0,6,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step106599 : Forces 14 118 13 [1,3,0,10,9,8,0,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61624 : Forces 14 118 12 [1,3,0,10,9,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106597⟩, True.intro⟩, step106598⟩, True.intro⟩, step106599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106600 : Forces 14 118 13 [1,3,0,10,9,8,0,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106601 : Forces 14 118 13 [1,3,12,10,9,8,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step106602 : Forces 14 118 13 [1,3,0,10,9,8,12,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step106603 : Forces 14 118 13 [1,3,0,10,9,8,0,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step146124 : Forces 14 118 14 [1,3,0,10,9,8,0,6,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146125 : Forces 14 118 14 [1,3,13,10,9,8,0,6,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146126 : Forces 14 118 14 [1,3,0,10,9,8,13,6,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step146127 : Forces 14 118 14 [1,3,0,10,9,8,0,6,13,12,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step106604 : Forces 14 118 13 [1,3,0,10,9,8,0,6,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step146124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146126⟩, True.intro⟩, step146127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61625 : Forces 14 118 12 [1,3,0,10,9,8,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step106600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106602⟩, True.intro⟩, step106603⟩, step106604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32626 : Forces 14 118 11 [1,3,0,10,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61622⟩, True.intro⟩, step61623⟩, step61624⟩, step61625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61626 : Forces 14 118 12 [1,3,0,0,9,8,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step61627 : Forces 14 118 12 [1,3,11,0,9,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step106605 : Forces 14 118 13 [1,3,0,11,9,8,10,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step106606 : Forces 14 118 13 [1,3,12,11,9,8,10,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step106607 : Forces 14 118 13 [1,3,0,11,9,8,10,6,12,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step146128 : Forces 14 118 14 [1,3,0,11,9,8,10,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146129 : Forces 14 118 14 [1,3,13,11,9,8,10,6,0,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146130 : Forces 14 118 14 [1,3,0,11,9,8,10,6,13,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146131 : Forces 14 118 14 [1,3,0,11,9,8,10,6,0,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106608 : Forces 14 118 13 [1,3,0,11,9,8,10,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step146128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146130⟩, True.intro⟩, step146131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106609 : Forces 14 118 13 [1,3,0,11,9,8,10,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61628 : Forces 14 118 12 [1,3,0,11,9,8,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step106605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106607⟩, step106608⟩, step106609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61629 : Forces 14 118 12 [1,3,0,0,9,8,10,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step106610 : Forces 14 118 13 [1,3,0,0,9,8,10,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step106611 : Forces 14 118 13 [1,3,12,0,9,8,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146132 : Forces 14 118 14 [1,3,0,12,9,8,10,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146133 : Forces 14 118 14 [1,3,13,12,9,8,10,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146134 : Forces 14 118 14 [1,3,0,12,9,8,10,6,13,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step146135 : Forces 14 118 14 [1,3,0,12,9,8,10,6,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106612 : Forces 14 118 13 [1,3,0,12,9,8,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146134⟩, True.intro⟩, step146135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106613 : Forces 14 118 13 [1,3,0,0,9,8,10,6,12,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step106614 : Forces 14 118 13 [1,3,0,0,9,8,10,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61630 : Forces 14 118 12 [1,3,0,0,9,8,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106611⟩, step106612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106613⟩, True.intro⟩, step106614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61631 : Forces 14 118 12 [1,3,0,0,9,8,10,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32627 : Forces 14 118 11 [1,3,0,0,9,8,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61627⟩, step61628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61629⟩, step61630⟩, step61631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61632 : Forces 14 118 12 [1,3,0,0,9,8,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step106615 : Forces 14 118 13 [1,3,11,0,9,8,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step106616 : Forces 14 118 13 [1,3,11,12,9,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step106617 : Forces 14 118 13 [1,3,11,0,9,8,12,6,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step146136 : Forces 14 118 14 [1,3,11,0,9,8,0,6,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step146137 : Forces 14 118 14 [1,3,11,13,9,8,0,6,10,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146138 : Forces 14 118 14 [1,3,11,0,9,8,13,6,10,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step146139 : Forces 14 118 14 [1,3,11,0,9,8,0,6,10,12,13,5,2] [] Required := by
  refine priced 9998 [(714,p 0xa92730939468c41862083102),(1429,p 0x839c2108)] ?_
  decide +kernel

theorem step106618 : Forces 14 118 13 [1,3,11,0,9,8,0,6,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step146136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146137⟩, True.intro⟩, True.intro⟩, step146138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106619 : Forces 14 118 13 [1,3,11,0,9,8,0,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61633 : Forces 14 118 12 [1,3,11,0,9,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106616⟩, True.intro⟩, True.intro⟩, step106617⟩, True.intro⟩, True.intro⟩, step106618⟩, step106619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106620 : Forces 14 118 13 [1,3,0,11,9,8,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106621 : Forces 14 118 13 [1,3,12,11,9,8,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106622 : Forces 14 118 13 [1,3,0,11,9,8,12,6,10,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step106623 : Forces 14 118 13 [1,3,0,11,9,8,0,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step106624 : Forces 14 118 13 [1,3,0,11,9,8,0,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61634 : Forces 14 118 12 [1,3,0,11,9,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106622⟩, True.intro⟩, True.intro⟩, step106623⟩, step106624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61635 : Forces 14 118 12 [1,3,0,0,9,8,11,6,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step106625 : Forces 14 118 13 [1,3,0,0,9,8,0,6,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step106626 : Forces 14 118 13 [1,3,12,0,9,8,0,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106627 : Forces 14 118 13 [1,3,0,12,9,8,0,6,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146140 : Forces 14 118 14 [1,3,0,0,9,8,12,6,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step146141 : Forces 14 118 14 [1,3,13,0,9,8,12,6,10,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step146142 : Forces 14 118 14 [1,3,0,13,9,8,12,6,10,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146143 : Forces 14 118 14 [1,3,0,0,9,8,12,6,10,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106628 : Forces 14 118 13 [1,3,0,0,9,8,12,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step146140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146141⟩, step146142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106629 : Forces 14 118 13 [1,3,0,0,9,8,0,6,10,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61636 : Forces 14 118 12 [1,3,0,0,9,8,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step106625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106626⟩, step106627⟩, True.intro⟩, True.intro⟩, step106628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61637 : Forces 14 118 12 [1,3,0,0,9,8,0,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32628 : Forces 14 118 11 [1,3,0,0,9,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61633⟩, step61634⟩, True.intro⟩, True.intro⟩, step61635⟩, True.intro⟩, True.intro⟩, step61636⟩, step61637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61638 : Forces 14 118 12 [1,3,0,0,9,8,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step106630 : Forces 14 118 13 [1,3,11,0,9,8,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step106631 : Forces 14 118 13 [1,3,11,12,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step146144 : Forces 14 118 14 [1,3,11,0,9,8,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step146145 : Forces 14 118 14 [1,3,11,13,9,8,12,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step146146 : Forces 14 118 14 [1,3,11,0,9,8,12,6,13,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step146147 : Forces 14 118 14 [1,3,11,0,9,8,12,6,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106632 : Forces 14 118 13 [1,3,11,0,9,8,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step146144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146146⟩, True.intro⟩, step146147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146148 : Forces 14 118 14 [1,3,11,0,9,8,0,6,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step146149 : Forces 14 118 14 [1,3,11,13,9,8,0,6,12,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step182647 : Forces 14 118 17 [1,3,11,0,9,8,13,6,12,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182648 : Forces 14 118 17 [1,3,11,16,9,8,13,6,12,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step182649 : Forces 14 118 17 [1,3,11,0,9,8,13,6,12,10,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176778 : Forces 14 118 16 [1,3,11,0,9,8,13,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step182647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166641 : Forces 14 118 15 [1,3,11,0,9,8,13,6,12,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176778
  decide +kernel

theorem step146150 : Forces 14 118 14 [1,3,11,0,9,8,13,6,12,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166641
  decide +kernel

theorem step146151 : Forces 14 118 14 [1,3,11,0,9,8,0,6,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106633 : Forces 14 118 13 [1,3,11,0,9,8,0,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step146148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146149⟩, True.intro⟩, True.intro⟩, step146150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106634 : Forces 14 118 13 [1,3,11,0,9,8,0,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61639 : Forces 14 118 12 [1,3,11,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106631⟩, True.intro⟩, True.intro⟩, step106632⟩, True.intro⟩, step106633⟩, True.intro⟩, step106634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106635 : Forces 14 118 13 [1,3,0,11,9,8,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106636 : Forces 14 118 13 [1,3,12,11,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step106637 : Forces 14 118 13 [1,3,0,11,9,8,12,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step106638 : Forces 14 118 13 [1,3,0,11,9,8,0,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step106639 : Forces 14 118 13 [1,3,0,11,9,8,0,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61640 : Forces 14 118 12 [1,3,0,11,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106637⟩, True.intro⟩, step106638⟩, True.intro⟩, step106639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61641 : Forces 14 118 12 [1,3,0,0,9,8,11,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step61642 : Forces 14 118 12 [1,3,0,0,9,8,0,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step106640 : Forces 14 118 13 [1,3,0,0,9,8,0,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step106641 : Forces 14 118 13 [1,3,12,0,9,8,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step106642 : Forces 14 118 13 [1,3,0,12,9,8,0,6,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step106643 : Forces 14 118 13 [1,3,0,0,9,8,12,6,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step106644 : Forces 14 118 13 [1,3,0,0,9,8,0,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61643 : Forces 14 118 12 [1,3,0,0,9,8,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step106640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106641⟩, step106642⟩, True.intro⟩, True.intro⟩, step106643⟩, True.intro⟩, step106644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32629 : Forces 14 118 11 [1,3,0,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61639⟩, step61640⟩, True.intro⟩, True.intro⟩, step61641⟩, True.intro⟩, step61642⟩, True.intro⟩, step61643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32630 : Forces 14 118 11 [1,3,0,0,9,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step17499 : Forces 14 118 10 [1,3,0,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32625⟩, step32626⟩, True.intro⟩, True.intro⟩, step32627⟩, True.intro⟩, step32628⟩, step32629⟩, step32630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32631 : Forces 14 118 11 [1,3,0,0,0,8,9,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c44f34518828c2),(2,p 0x6db54a4a04a4e3cd24418820c2),(2,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step32632 : Forces 14 118 11 [1,3,10,0,0,8,9,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x36baa525025271e58841842082102),(1,p 0x6d54c94a06922106),(1,p 0x5d525291a2108)] ?_
  decide +kernel

theorem step61644 : Forces 14 118 12 [1,3,0,10,0,8,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step61645 : Forces 14 118 12 [1,3,11,10,0,8,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step106645 : Forces 14 118 13 [1,3,0,10,11,8,9,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step106646 : Forces 14 118 13 [1,3,12,10,11,8,9,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146152 : Forces 14 118 14 [1,3,0,10,11,8,9,6,12,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146153 : Forces 14 118 14 [1,3,13,10,11,8,9,6,12,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step146154 : Forces 14 118 14 [1,3,0,10,11,8,9,6,12,13,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step146155 : Forces 14 118 14 [1,3,0,10,11,8,9,6,12,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106647 : Forces 14 118 13 [1,3,0,10,11,8,9,6,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step146152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146154⟩, step146155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146156 : Forces 14 118 14 [1,3,0,10,11,8,9,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146157 : Forces 14 118 14 [1,3,13,10,11,8,9,6,0,12,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step146158 : Forces 14 118 14 [1,3,0,10,11,8,9,6,13,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step166642 : Forces 14 118 15 [1,3,0,10,11,8,9,6,0,12,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step166643 : Forces 14 118 15 [1,3,14,10,11,8,9,6,0,12,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step166644 : Forces 14 118 15 [1,3,0,10,11,8,9,6,14,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step146159 : Forces 14 118 14 [1,3,0,10,11,8,9,6,0,12,13,5,2] [] Required := by
  refine splitGap ?_ step166642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106648 : Forces 14 118 13 [1,3,0,10,11,8,9,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step146156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146158⟩, True.intro⟩, step146159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106649 : Forces 14 118 13 [1,3,0,10,11,8,9,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61646 : Forces 14 118 12 [1,3,0,10,11,8,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step106645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106647⟩, step106648⟩, step106649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61647 : Forces 14 118 12 [1,3,0,10,0,8,9,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step106650 : Forces 14 118 13 [1,3,0,10,0,8,9,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106651 : Forces 14 118 13 [1,3,12,10,0,8,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146160 : Forces 14 118 14 [1,3,0,10,12,8,9,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146161 : Forces 14 118 14 [1,3,13,10,12,8,9,6,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step146162 : Forces 14 118 14 [1,3,0,10,12,8,9,6,13,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step146163 : Forces 14 118 14 [1,3,0,10,12,8,9,6,0,11,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106652 : Forces 14 118 13 [1,3,0,10,12,8,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146162⟩, True.intro⟩, step146163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106653 : Forces 14 118 13 [1,3,0,10,0,8,9,6,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step106654 : Forces 14 118 13 [1,3,0,10,0,8,9,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61648 : Forces 14 118 12 [1,3,0,10,0,8,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106651⟩, True.intro⟩, step106652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106653⟩, True.intro⟩, step106654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106655 : Forces 14 118 13 [1,3,0,10,0,8,9,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106656 : Forces 14 118 13 [1,3,12,10,0,8,9,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146164 : Forces 14 118 14 [1,3,0,10,12,8,9,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146165 : Forces 14 118 14 [1,3,13,10,12,8,9,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step166645 : Forces 14 118 15 [1,3,0,10,12,8,9,6,13,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166646 : Forces 14 118 15 [1,3,14,10,12,8,9,6,13,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step166647 : Forces 14 118 15 [1,3,0,10,12,8,9,6,13,14,11,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step146166 : Forces 14 118 14 [1,3,0,10,12,8,9,6,13,0,11,5,2] [] Required := by
  refine splitGap ?_ step166645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146167 : Forces 14 118 14 [1,3,0,10,12,8,9,6,0,13,11,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step106657 : Forces 14 118 13 [1,3,0,10,12,8,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step146164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146166⟩, step146167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106658 : Forces 14 118 13 [1,3,0,10,0,8,9,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step106659 : Forces 14 118 13 [1,3,0,10,0,8,9,6,0,12,11,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step61649 : Forces 14 118 12 [1,3,0,10,0,8,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step106655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106656⟩, True.intro⟩, step106657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106658⟩, step106659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32633 : Forces 14 118 11 [1,3,0,10,0,8,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61645⟩, True.intro⟩, step61646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61647⟩, step61648⟩, step61649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61650 : Forces 14 118 12 [1,3,0,0,10,8,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step61651 : Forces 14 118 12 [1,3,11,0,10,8,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step106660 : Forces 14 118 13 [1,3,0,11,10,8,9,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step106661 : Forces 14 118 13 [1,3,12,11,10,8,9,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step106662 : Forces 14 118 13 [1,3,0,11,10,8,9,6,12,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step146168 : Forces 14 118 14 [1,3,0,11,10,8,9,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146169 : Forces 14 118 14 [1,3,13,11,10,8,9,6,0,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step146170 : Forces 14 118 14 [1,3,0,11,10,8,9,6,13,12,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step146171 : Forces 14 118 14 [1,3,0,11,10,8,9,6,0,12,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step106663 : Forces 14 118 13 [1,3,0,11,10,8,9,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step146168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146170⟩, True.intro⟩, step146171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106664 : Forces 14 118 13 [1,3,0,11,10,8,9,6,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61652 : Forces 14 118 12 [1,3,0,11,10,8,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step106660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106662⟩, step106663⟩, step106664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61653 : Forces 14 118 12 [1,3,0,0,10,8,9,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step106665 : Forces 14 118 13 [1,3,0,0,10,8,9,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step106666 : Forces 14 118 13 [1,3,12,0,10,8,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146172 : Forces 14 118 14 [1,3,0,12,10,8,9,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146173 : Forces 14 118 14 [1,3,13,12,10,8,9,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step146174 : Forces 14 118 14 [1,3,0,12,10,8,9,6,13,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step146175 : Forces 14 118 14 [1,3,0,12,10,8,9,6,0,11,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step106667 : Forces 14 118 13 [1,3,0,12,10,8,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146174⟩, True.intro⟩, step146175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106668 : Forces 14 118 13 [1,3,0,0,10,8,9,6,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step106669 : Forces 14 118 13 [1,3,0,0,10,8,9,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61654 : Forces 14 118 12 [1,3,0,0,10,8,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106666⟩, step106667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106668⟩, True.intro⟩, step106669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61655 : Forces 14 118 12 [1,3,0,0,10,8,9,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32634 : Forces 14 118 11 [1,3,0,0,10,8,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61651⟩, step61652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61653⟩, step61654⟩, step61655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61656 : Forces 14 118 12 [1,3,0,0,0,8,9,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step61657 : Forces 14 118 12 [1,3,11,0,0,8,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step106670 : Forces 14 118 13 [1,3,0,11,0,8,9,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step106671 : Forces 14 118 13 [1,3,12,11,0,8,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106672 : Forces 14 118 13 [1,3,0,11,12,8,9,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step106673 : Forces 14 118 13 [1,3,0,11,0,8,9,6,10,12,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a22314824418820c2)] ?_
  decide +kernel

theorem step106674 : Forces 14 118 13 [1,3,0,11,0,8,9,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61658 : Forces 14 118 12 [1,3,0,11,0,8,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106671⟩, True.intro⟩, step106672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106673⟩, step106674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106675 : Forces 14 118 13 [1,3,0,0,11,8,9,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step106676 : Forces 14 118 13 [1,3,12,0,11,8,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106677 : Forces 14 118 13 [1,3,0,12,11,8,9,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step106678 : Forces 14 118 13 [1,3,0,0,11,8,9,6,10,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step106679 : Forces 14 118 13 [1,3,0,0,11,8,9,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61659 : Forces 14 118 12 [1,3,0,0,11,8,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106676⟩, step106677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106678⟩, step106679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61660 : Forces 14 118 12 [1,3,0,0,0,8,9,6,10,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444d24418820c2)] ?_
  decide +kernel

theorem step61661 : Forces 14 118 12 [1,3,0,0,0,8,9,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32635 : Forces 14 118 11 [1,3,0,0,0,8,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61657⟩, step61658⟩, step61659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61660⟩, step61661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61662 : Forces 14 118 12 [1,3,0,0,0,8,9,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step61663 : Forces 14 118 12 [1,3,11,0,0,8,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step106680 : Forces 14 118 13 [1,3,0,11,0,8,9,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106681 : Forces 14 118 13 [1,3,12,11,0,8,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step106682 : Forces 14 118 13 [1,3,0,11,12,8,9,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step106683 : Forces 14 118 13 [1,3,0,11,0,8,9,6,12,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a22314824418820c2)] ?_
  decide +kernel

theorem step106684 : Forces 14 118 13 [1,3,0,11,0,8,9,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61664 : Forces 14 118 12 [1,3,0,11,0,8,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106681⟩, True.intro⟩, step106682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106683⟩, True.intro⟩, step106684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106685 : Forces 14 118 13 [1,3,0,0,11,8,9,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step106686 : Forces 14 118 13 [1,3,12,0,11,8,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step106687 : Forces 14 118 13 [1,3,0,12,11,8,9,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step106688 : Forces 14 118 13 [1,3,0,0,11,8,9,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step106689 : Forces 14 118 13 [1,3,0,0,11,8,9,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61665 : Forces 14 118 12 [1,3,0,0,11,8,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106686⟩, step106687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106688⟩, True.intro⟩, step106689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61666 : Forces 14 118 12 [1,3,0,0,0,8,9,6,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step61667 : Forces 14 118 12 [1,3,0,0,0,8,9,6,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step32636 : Forces 14 118 11 [1,3,0,0,0,8,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61663⟩, step61664⟩, step61665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61666⟩, True.intro⟩, step61667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32637 : Forces 14 118 11 [1,3,0,0,0,8,9,6,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17500 : Forces 14 118 10 [1,3,0,0,0,8,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32632⟩, step32633⟩, step32634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32635⟩, step32636⟩, step32637⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
