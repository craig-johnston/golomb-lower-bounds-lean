import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24719 : Forces 14 118 11 [1,6,0,0,4,9,0,8,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step45826 : Forces 14 118 12 [1,6,10,0,4,9,0,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step45827 : Forces 14 118 12 [1,6,10,11,4,9,0,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step84404 : Forces 14 118 13 [1,6,10,0,4,9,11,8,0,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814938949878c41852082902),(2,p 0xdb6a94940949c68841842082102),(2,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step84405 : Forces 14 118 13 [1,6,10,12,4,9,11,8,0,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step84406 : Forces 14 118 13 [1,6,10,0,4,9,11,8,12,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step160129 : Forces 14 118 15 [1,6,10,0,4,9,11,8,0,12,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160130 : Forces 14 118 15 [1,6,10,14,4,9,11,8,0,12,0,2,3] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step173429 : Forces 14 118 16 [1,6,10,0,4,9,11,8,14,12,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173430 : Forces 14 118 16 [1,6,10,15,4,9,11,8,14,12,0,2,3] [] Required := by
  refine collision 0 6 6 10 45 ?_
  decide +kernel

theorem step173431 : Forces 14 118 16 [1,6,10,0,4,9,11,8,14,12,15,2,3] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step160131 : Forces 14 118 15 [1,6,10,0,4,9,11,8,14,12,0,2,3] [] Required := by
  refine splitGap ?_ step173429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160132 : Forces 14 118 15 [1,6,10,0,4,9,11,8,0,12,14,2,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step131781 : Forces 14 118 14 [1,6,10,0,4,9,11,8,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step160129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160131⟩, True.intro⟩, step160132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84407 : Forces 14 118 13 [1,6,10,0,4,9,11,8,0,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131781
  decide +kernel

theorem step84408 : Forces 14 118 13 [1,6,10,0,4,9,11,8,0,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45828 : Forces 14 118 12 [1,6,10,0,4,9,11,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step84404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84406⟩, step84407⟩, step84408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84409 : Forces 14 118 13 [1,6,10,0,4,9,0,8,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step84410 : Forces 14 118 13 [1,6,10,12,4,9,0,8,11,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step84411 : Forces 14 118 13 [1,6,10,0,4,9,12,8,11,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0xdb66a92354814a38a51888e41862083102),(1429,p 0x1b54a5242908),(476,p 0x5294)] ?_
  decide +kernel

theorem step84412 : Forces 14 118 13 [1,6,10,0,4,9,0,8,11,12,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step84413 : Forces 14 118 13 [1,6,10,0,4,9,0,8,11,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45829 : Forces 14 118 12 [1,6,10,0,4,9,0,8,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84410⟩, True.intro⟩, True.intro⟩, step84411⟩, True.intro⟩, True.intro⟩, step84412⟩, step84413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84414 : Forces 14 118 13 [1,6,10,0,4,9,0,8,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84415 : Forces 14 118 13 [1,6,10,12,4,9,0,8,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step160133 : Forces 14 118 15 [1,6,10,0,4,9,12,8,0,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160134 : Forces 14 118 15 [1,6,10,14,4,9,12,8,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step160135 : Forces 14 118 15 [1,6,10,0,4,9,12,8,14,11,0,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step160136 : Forces 14 118 15 [1,6,10,0,4,9,12,8,0,11,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131782 : Forces 14 118 14 [1,6,10,0,4,9,12,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step160133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160135⟩, True.intro⟩, step160136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84416 : Forces 14 118 13 [1,6,10,0,4,9,12,8,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131782
  decide +kernel

theorem step160137 : Forces 14 118 15 [1,6,10,0,4,9,0,8,12,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step160138 : Forces 14 118 15 [1,6,10,14,4,9,0,8,12,11,0,2,3] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step160139 : Forces 14 118 15 [1,6,10,0,4,9,14,8,12,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step160140 : Forces 14 118 15 [1,6,10,0,4,9,0,8,12,11,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131783 : Forces 14 118 14 [1,6,10,0,4,9,0,8,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step160137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160138⟩, True.intro⟩, True.intro⟩, step160139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84417 : Forces 14 118 13 [1,6,10,0,4,9,0,8,12,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131783
  decide +kernel

theorem step84418 : Forces 14 118 13 [1,6,10,0,4,9,0,8,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45830 : Forces 14 118 12 [1,6,10,0,4,9,0,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84415⟩, True.intro⟩, True.intro⟩, step84416⟩, True.intro⟩, step84417⟩, True.intro⟩, step84418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45831 : Forces 14 118 12 [1,6,10,0,4,9,0,8,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24720 : Forces 14 118 11 [1,6,10,0,4,9,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45827⟩, True.intro⟩, True.intro⟩, step45828⟩, True.intro⟩, step45829⟩, step45830⟩, step45831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24721 : Forces 14 118 11 [1,6,0,10,4,9,0,8,0,0,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x6db6cb4a0a92730839441c834518828c2),(334,p 0x6db6cb4a0a92730839439c834518828c2),(333,p 0x6db64a4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step45832 : Forces 14 118 12 [1,6,0,0,4,9,10,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step45833 : Forces 14 118 12 [1,6,11,0,4,9,10,8,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step45834 : Forces 14 118 12 [1,6,0,11,4,9,10,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step45835 : Forces 14 118 12 [1,6,0,0,4,9,10,8,11,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step84419 : Forces 14 118 13 [1,6,0,0,4,9,10,8,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84420 : Forces 14 118 13 [1,6,12,0,4,9,10,8,0,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step84421 : Forces 14 118 13 [1,6,0,12,4,9,10,8,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step84422 : Forces 14 118 13 [1,6,0,0,4,9,10,8,12,11,0,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step84423 : Forces 14 118 13 [1,6,0,0,4,9,10,8,0,11,12,2,3] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step45836 : Forces 14 118 12 [1,6,0,0,4,9,10,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84420⟩, step84421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84422⟩, True.intro⟩, step84423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45837 : Forces 14 118 12 [1,6,0,0,4,9,10,8,0,0,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24722 : Forces 14 118 11 [1,6,0,0,4,9,10,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45833⟩, step45834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45835⟩, step45836⟩, step45837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24723 : Forces 14 118 11 [1,6,0,0,4,9,0,8,10,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x36a94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step45838 : Forces 14 118 12 [1,6,0,0,4,9,0,8,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step84424 : Forces 14 118 13 [1,6,11,0,4,9,0,8,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84425 : Forces 14 118 13 [1,6,11,12,4,9,0,8,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step160141 : Forces 14 118 15 [1,6,11,0,4,9,12,8,0,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160142 : Forces 14 118 15 [1,6,11,14,4,9,12,8,0,10,0,2,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step173432 : Forces 14 118 16 [1,6,11,0,4,9,12,8,14,10,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173433 : Forces 14 118 16 [1,6,11,15,4,9,12,8,14,10,0,2,3] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step173434 : Forces 14 118 16 [1,6,11,0,4,9,12,8,14,10,15,2,3] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step160143 : Forces 14 118 15 [1,6,11,0,4,9,12,8,14,10,0,2,3] [] Required := by
  refine splitGap ?_ step173432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160144 : Forces 14 118 15 [1,6,11,0,4,9,12,8,0,10,14,2,3] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step131784 : Forces 14 118 14 [1,6,11,0,4,9,12,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step160141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160143⟩, True.intro⟩, step160144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84426 : Forces 14 118 13 [1,6,11,0,4,9,12,8,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131784
  decide +kernel

theorem step84427 : Forces 14 118 13 [1,6,11,0,4,9,0,8,12,10,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step84428 : Forces 14 118 13 [1,6,11,0,4,9,0,8,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step45839 : Forces 14 118 12 [1,6,11,0,4,9,0,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84425⟩, True.intro⟩, True.intro⟩, step84426⟩, True.intro⟩, step84427⟩, True.intro⟩, step84428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45840 : Forces 14 118 12 [1,6,0,11,4,9,0,8,0,10,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step84429 : Forces 14 118 13 [1,6,0,0,4,9,11,8,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84430 : Forces 14 118 13 [1,6,12,0,4,9,11,8,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step84431 : Forces 14 118 13 [1,6,0,12,4,9,11,8,0,10,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d96940a49c4a4c34518828c2),(527,p 0x366ad46ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step84432 : Forces 14 118 13 [1,6,0,0,4,9,11,8,12,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step84433 : Forces 14 118 13 [1,6,0,0,4,9,11,8,0,10,12,2,3] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step45841 : Forces 14 118 12 [1,6,0,0,4,9,11,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84430⟩, step84431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84432⟩, True.intro⟩, step84433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45842 : Forces 14 118 12 [1,6,0,0,4,9,0,8,11,10,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step45843 : Forces 14 118 12 [1,6,0,0,4,9,0,8,0,10,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24724 : Forces 14 118 11 [1,6,0,0,4,9,0,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45839⟩, step45840⟩, True.intro⟩, True.intro⟩, step45841⟩, True.intro⟩, step45842⟩, True.intro⟩, step45843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24725 : Forces 14 118 11 [1,6,0,0,4,9,0,8,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step13154 : Forces 14 118 10 [1,6,0,0,4,9,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24720⟩, step24721⟩, True.intro⟩, True.intro⟩, step24722⟩, True.intro⟩, step24723⟩, step24724⟩, step24725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24726 : Forces 14 118 11 [1,6,0,0,4,0,9,8,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step24727 : Forces 14 118 11 [1,6,10,0,4,0,9,8,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step24728 : Forces 14 118 11 [1,6,0,10,4,0,9,8,0,0,0,2,3] [] Required := by
  refine priced 9997 [(357,p 0x6db6cc4a0524e4c9314418834518828c2),(714,p 0x6db64a4a04a4e44831439882c518828c2),(358,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step45844 : Forces 14 118 12 [1,6,0,0,4,10,9,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step45845 : Forces 14 118 12 [1,6,11,0,4,10,9,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step45846 : Forces 14 118 12 [1,6,0,11,4,10,9,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step45847 : Forces 14 118 12 [1,6,0,0,4,10,9,8,11,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step84434 : Forces 14 118 13 [1,6,0,0,4,10,9,8,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84435 : Forces 14 118 13 [1,6,12,0,4,10,9,8,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step84436 : Forces 14 118 13 [1,6,0,12,4,10,9,8,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step84437 : Forces 14 118 13 [1,6,0,0,4,10,9,8,12,11,0,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step84438 : Forces 14 118 13 [1,6,0,0,4,10,9,8,0,11,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step45848 : Forces 14 118 12 [1,6,0,0,4,10,9,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84435⟩, step84436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84437⟩, True.intro⟩, step84438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45849 : Forces 14 118 12 [1,6,0,0,4,10,9,8,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step24729 : Forces 14 118 11 [1,6,0,0,4,10,9,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45845⟩, step45846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45847⟩, step45848⟩, step45849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45850 : Forces 14 118 12 [1,6,0,0,4,0,9,8,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step45851 : Forces 14 118 12 [1,6,11,0,4,0,9,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step45852 : Forces 14 118 12 [1,6,0,11,4,0,9,8,10,0,0,2,3] [] Required := by
  refine priced 10002 [(323,p 0x36d9aa48c520528e4c9314418834518828c2),(322,p 0x36d9aa48a520528e4c831439882c518828c2),(323,p 0x1b6cc524529044831439882c518828c2),(322,p 0x1b294a1a318a1c318818c2)] ?_
  decide +kernel

theorem step45853 : Forces 14 118 12 [1,6,0,0,4,11,9,8,10,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step45854 : Forces 14 118 12 [1,6,0,0,4,0,9,8,10,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step45855 : Forces 14 118 12 [1,6,0,0,4,0,9,8,10,0,11,2,3] [] Required := by
  refine priced 9999 [(238,p 0x1b35491aa40a51c992629134518828c2),(238,p 0x1b35491aa40a51c992628f34518828c2),(238,p 0x1b354918a40a51c992628f34518828c2),(953,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step24730 : Forces 14 118 11 [1,6,0,0,4,0,9,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45851⟩, step45852⟩, True.intro⟩, step45853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45854⟩, step45855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45856 : Forces 14 118 12 [1,6,0,0,4,0,9,8,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step45857 : Forces 14 118 12 [1,6,11,0,4,0,9,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step45858 : Forces 14 118 12 [1,6,0,11,4,0,9,8,0,10,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x366ad46cb4a0524e4c8314418834518828c2),(257,p 0x366ad46cb4a0524e4c8314398834518828c2),(256,p 0x366ad46ca4a0524e4c8314398834518828c2),(257,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step84439 : Forces 14 118 13 [1,6,0,0,4,11,9,8,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step131785 : Forces 14 118 14 [1,6,12,0,4,11,9,8,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131786 : Forces 14 118 14 [1,6,12,13,4,11,9,8,0,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step160145 : Forces 14 118 15 [1,6,12,0,4,11,9,8,13,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160146 : Forces 14 118 15 [1,6,12,14,4,11,9,8,13,10,0,2,3] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step160147 : Forces 14 118 15 [1,6,12,0,4,11,9,8,13,10,14,2,3] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step131787 : Forces 14 118 14 [1,6,12,0,4,11,9,8,13,10,0,2,3] [] Required := by
  refine splitGap ?_ step160145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131788 : Forces 14 118 14 [1,6,12,0,4,11,9,8,0,10,13,2,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step84440 : Forces 14 118 13 [1,6,12,0,4,11,9,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step131785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131787⟩, True.intro⟩, step131788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84441 : Forces 14 118 13 [1,6,0,12,4,11,9,8,0,10,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step84442 : Forces 14 118 13 [1,6,0,0,4,11,9,8,12,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step84443 : Forces 14 118 13 [1,6,0,0,4,11,9,8,0,10,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step45859 : Forces 14 118 12 [1,6,0,0,4,11,9,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84440⟩, step84441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84442⟩, True.intro⟩, step84443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45860 : Forces 14 118 12 [1,6,0,0,4,0,9,8,11,10,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step45861 : Forces 14 118 12 [1,6,0,0,4,0,9,8,0,10,11,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step24731 : Forces 14 118 11 [1,6,0,0,4,0,9,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45857⟩, step45858⟩, True.intro⟩, step45859⟩, True.intro⟩, True.intro⟩, step45860⟩, True.intro⟩, step45861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45862 : Forces 14 118 12 [1,6,0,0,4,0,9,8,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step45863 : Forces 14 118 12 [1,6,11,0,4,0,9,8,0,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step45864 : Forces 14 118 12 [1,6,0,11,4,0,9,8,0,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step45865 : Forces 14 118 12 [1,6,0,0,4,11,9,8,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step45866 : Forces 14 118 12 [1,6,0,0,4,0,9,8,11,0,10,2,3] [] Required := by
  refine priced 9999 [(238,p 0x1b35491aa40a51c992629134518828c2),(238,p 0x1b35491aa40a51c992628f34518828c2),(238,p 0x1b354918a40a51c992628f34518828c2),(953,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step45867 : Forces 14 118 12 [1,6,0,0,4,0,9,8,0,11,10,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step24732 : Forces 14 118 11 [1,6,0,0,4,0,9,8,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step45862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45863⟩, step45864⟩, True.intro⟩, step45865⟩, True.intro⟩, True.intro⟩, step45866⟩, step45867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13155 : Forces 14 118 10 [1,6,0,0,4,0,9,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24727⟩, step24728⟩, True.intro⟩, step24729⟩, True.intro⟩, True.intro⟩, step24730⟩, step24731⟩, step24732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24733 : Forces 14 118 11 [1,6,0,0,4,0,0,8,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step24734 : Forces 14 118 11 [1,6,10,0,4,0,0,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step24735 : Forces 14 118 11 [1,6,0,10,4,0,0,8,9,0,0,2,3] [] Required := by
  refine priced 9997 [(208,p 0x6db35491aa4154c9314418834618830c2),(625,p 0x6db354916a4154c8314398834518828c2),(417,p 0x6ca52889a318a1c318818c2)] ?_
  decide +kernel

theorem step24736 : Forces 14 118 11 [1,6,0,0,4,10,0,8,9,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x36a94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step45868 : Forces 14 118 12 [1,6,0,0,4,0,10,8,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step45869 : Forces 14 118 12 [1,6,11,0,4,0,10,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step45870 : Forces 14 118 12 [1,6,0,11,4,0,10,8,9,0,0,2,3] [] Required := by
  refine priced 10002 [(323,p 0x36d9aa48c520528e4c9314418834518828c2),(322,p 0x36d9aa48a520528e4c831439882c518828c2),(323,p 0x1b6cc524529044831439882c518828c2),(322,p 0x1b294a1a318a1c318818c2)] ?_
  decide +kernel

theorem step45871 : Forces 14 118 12 [1,6,0,0,4,11,10,8,9,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step45872 : Forces 14 118 12 [1,6,0,0,4,0,10,8,9,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step45873 : Forces 14 118 12 [1,6,0,0,4,0,10,8,9,0,11,2,3] [] Required := by
  refine priced 9999 [(238,p 0x1b35491aa40a51c992629134518828c2),(238,p 0x1b35491aa40a51c992628f34518828c2),(238,p 0x1b354918a40a51c992628f34518828c2),(953,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step24737 : Forces 14 118 11 [1,6,0,0,4,0,10,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45869⟩, step45870⟩, True.intro⟩, step45871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45872⟩, step45873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24738 : Forces 14 118 11 [1,6,0,0,4,0,0,8,9,10,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step24739 : Forces 14 118 11 [1,6,0,0,4,0,0,8,9,0,10,2,3] [] Required := by
  refine priced 5002 [(345,p 0x366a9235482a992628f34518828c2),(517,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step13156 : Forces 14 118 10 [1,6,0,0,4,0,0,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step24733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24734⟩, step24735⟩, True.intro⟩, step24736⟩, step24737⟩, True.intro⟩, True.intro⟩, step24738⟩, step24739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24740 : Forces 14 118 11 [1,6,0,0,4,0,0,8,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step45874 : Forces 14 118 12 [1,6,10,0,4,0,0,8,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step45875 : Forces 14 118 12 [1,6,10,11,4,0,0,8,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step84444 : Forces 14 118 13 [1,6,10,0,4,11,0,8,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84445 : Forces 14 118 13 [1,6,10,12,4,11,0,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step131789 : Forces 14 118 14 [1,6,10,0,4,11,12,8,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131790 : Forces 14 118 14 [1,6,10,13,4,11,12,8,0,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step160148 : Forces 14 118 15 [1,6,10,0,4,11,12,8,13,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160149 : Forces 14 118 15 [1,6,10,14,4,11,12,8,13,9,0,2,3] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step160150 : Forces 14 118 15 [1,6,10,0,4,11,12,8,13,9,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131791 : Forces 14 118 14 [1,6,10,0,4,11,12,8,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step160148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131792 : Forces 14 118 14 [1,6,10,0,4,11,12,8,0,9,13,2,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step84446 : Forces 14 118 13 [1,6,10,0,4,11,12,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step131789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131791⟩, True.intro⟩, step131792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131793 : Forces 14 118 14 [1,6,10,0,4,11,0,8,12,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131794 : Forces 14 118 14 [1,6,10,13,4,11,0,8,12,9,0,2,3] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step131795 : Forces 14 118 14 [1,6,10,0,4,11,13,8,12,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step131796 : Forces 14 118 14 [1,6,10,0,4,11,0,8,12,9,13,2,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step84447 : Forces 14 118 13 [1,6,10,0,4,11,0,8,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step131793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131794⟩, True.intro⟩, True.intro⟩, step131795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84448 : Forces 14 118 13 [1,6,10,0,4,11,0,8,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45876 : Forces 14 118 12 [1,6,10,0,4,11,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84445⟩, True.intro⟩, True.intro⟩, step84446⟩, True.intro⟩, step84447⟩, True.intro⟩, step84448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84449 : Forces 14 118 13 [1,6,10,0,4,0,11,8,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84450 : Forces 14 118 13 [1,6,10,12,4,0,11,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step84451 : Forces 14 118 13 [1,6,10,0,4,12,11,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step131797 : Forces 14 118 14 [1,6,10,0,4,0,11,8,12,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131798 : Forces 14 118 14 [1,6,10,13,4,0,11,8,12,9,0,2,3] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step131799 : Forces 14 118 14 [1,6,10,0,4,13,11,8,12,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step131800 : Forces 14 118 14 [1,6,10,0,4,0,11,8,12,9,13,2,3] [] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step84452 : Forces 14 118 13 [1,6,10,0,4,0,11,8,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step131797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131798⟩, True.intro⟩, step131799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84453 : Forces 14 118 13 [1,6,10,0,4,0,11,8,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45877 : Forces 14 118 12 [1,6,10,0,4,0,11,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84450⟩, True.intro⟩, step84451⟩, True.intro⟩, True.intro⟩, step84452⟩, True.intro⟩, step84453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45878 : Forces 14 118 12 [1,6,10,0,4,0,0,8,11,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x366ad4356918b4154c931478c41852082902)] ?_
  decide +kernel

theorem step45879 : Forces 14 118 12 [1,6,10,0,4,0,0,8,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24741 : Forces 14 118 11 [1,6,10,0,4,0,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45875⟩, True.intro⟩, step45876⟩, step45877⟩, True.intro⟩, step45878⟩, True.intro⟩, step45879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24742 : Forces 14 118 11 [1,6,0,10,4,0,0,8,0,9,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d9694154c8314398834518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(128,p 0xd5ac79a318a)] ?_
  decide +kernel

theorem step45880 : Forces 14 118 12 [1,6,0,0,4,10,0,8,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step84454 : Forces 14 118 13 [1,6,11,0,4,10,0,8,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84455 : Forces 14 118 13 [1,6,11,12,4,10,0,8,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step131801 : Forces 14 118 14 [1,6,11,0,4,10,12,8,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131802 : Forces 14 118 14 [1,6,11,13,4,10,12,8,0,9,0,2,3] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step131803 : Forces 14 118 14 [1,6,11,0,4,10,12,8,13,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131804 : Forces 14 118 14 [1,6,11,0,4,10,12,8,0,9,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84456 : Forces 14 118 13 [1,6,11,0,4,10,12,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step131801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131803⟩, True.intro⟩, step131804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84457 : Forces 14 118 13 [1,6,11,0,4,10,0,8,12,9,0,2,3] [] Required := by
  refine priced 9997 [(278,p 0x1b356a1ab48d5a0a94730939488c41862083102),(555,p 0x1b356a1ab48d5a0a92730939478c41852082902)] ?_
  decide +kernel

theorem step84458 : Forces 14 118 13 [1,6,11,0,4,10,0,8,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step45881 : Forces 14 118 12 [1,6,11,0,4,10,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84455⟩, True.intro⟩, True.intro⟩, step84456⟩, True.intro⟩, step84457⟩, True.intro⟩, step84458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45882 : Forces 14 118 12 [1,6,0,11,4,10,0,8,0,9,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step84459 : Forces 14 118 13 [1,6,0,0,4,10,11,8,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84460 : Forces 14 118 13 [1,6,12,0,4,10,11,8,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step84461 : Forces 14 118 13 [1,6,0,12,4,10,11,8,0,9,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d96940a49c4a4c34518828c2),(527,p 0x366ad46ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step84462 : Forces 14 118 13 [1,6,0,0,4,10,11,8,12,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step84463 : Forces 14 118 13 [1,6,0,0,4,10,11,8,0,9,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45883 : Forces 14 118 12 [1,6,0,0,4,10,11,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84460⟩, step84461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84462⟩, True.intro⟩, step84463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45884 : Forces 14 118 12 [1,6,0,0,4,10,0,8,11,9,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step45885 : Forces 14 118 12 [1,6,0,0,4,10,0,8,0,9,11,2,3] [] Required := by
  refine priced 20 [(1,p 0xd9a941524e612728f34618830c2),(1,p 0xa92941120e60e728d2c318818c2),(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step24743 : Forces 14 118 11 [1,6,0,0,4,10,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45881⟩, step45882⟩, True.intro⟩, True.intro⟩, step45883⟩, True.intro⟩, step45884⟩, True.intro⟩, step45885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45886 : Forces 14 118 12 [1,6,0,0,4,0,10,8,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step45887 : Forces 14 118 12 [1,6,11,0,4,0,10,8,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step45888 : Forces 14 118 12 [1,6,0,11,4,0,10,8,0,9,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x366ad46cb4a0524e4c8314418834518828c2),(257,p 0x366ad46cb4a0524e4c8314398834518828c2),(256,p 0x366ad46ca4a0524e4c8314398834518828c2),(257,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step84464 : Forces 14 118 13 [1,6,0,0,4,11,10,8,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84465 : Forces 14 118 13 [1,6,12,0,4,11,10,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step84466 : Forces 14 118 13 [1,6,0,12,4,11,10,8,0,9,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d96940a49c4a4c34518828c2),(527,p 0x366ad46ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step84467 : Forces 14 118 13 [1,6,0,0,4,11,10,8,12,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step84468 : Forces 14 118 13 [1,6,0,0,4,11,10,8,0,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step45889 : Forces 14 118 12 [1,6,0,0,4,11,10,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84465⟩, step84466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84467⟩, True.intro⟩, step84468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45890 : Forces 14 118 12 [1,6,0,0,4,0,10,8,11,9,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step45891 : Forces 14 118 12 [1,6,0,0,4,0,10,8,0,9,11,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step24744 : Forces 14 118 11 [1,6,0,0,4,0,10,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45887⟩, step45888⟩, True.intro⟩, step45889⟩, True.intro⟩, True.intro⟩, step45890⟩, True.intro⟩, step45891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24745 : Forces 14 118 11 [1,6,0,0,4,0,0,8,10,9,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step24746 : Forces 14 118 11 [1,6,0,0,4,0,0,8,0,9,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step13157 : Forces 14 118 10 [1,6,0,0,4,0,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step24740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24741⟩, step24742⟩, True.intro⟩, step24743⟩, step24744⟩, True.intro⟩, step24745⟩, True.intro⟩, step24746⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
