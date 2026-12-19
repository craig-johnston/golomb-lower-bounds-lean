import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37850 : Forces 14 118 11 [1,6,9,0,4,8,0,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839478c41852082902),(2,p 0xdb6aaa990730739468841842082102),(2,p 0x6d54d34473982108)] ?_
  decide +kernel

theorem step37851 : Forces 14 118 11 [1,6,9,10,4,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839439c8),(2,p 0x6db5554c839839ca),(2,p 0x36aa69a239cc)] ?_
  decide +kernel

theorem step37852 : Forces 14 118 11 [1,6,9,0,4,8,10,0,0,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db6d5290712830941478e41862083102),(1,p 0x1b55344841c2908),(4,p 0x2eaa64210)] ?_
  decide +kernel

theorem step71376 : Forces 14 118 12 [1,6,9,0,4,8,0,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step71377 : Forces 14 118 12 [1,6,9,11,4,8,0,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71378 : Forces 14 118 12 [1,6,9,0,4,8,11,10,0,0,0,3,2] [] Required := by
  refine priced 4999 [(294,p 0x36db65250292712930949488e41862083102),(294,p 0x1b5494a42908),(1471,p 0xbaa4a52),(294,p 0x5294)] ?_
  decide +kernel

theorem step152787 : Forces 14 118 14 [1,6,9,0,4,8,0,10,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step152788 : Forces 14 118 14 [1,6,9,13,4,8,0,10,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step152789 : Forces 14 118 14 [1,6,9,0,4,8,13,10,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step169667 : Forces 14 118 15 [1,6,9,0,4,8,0,10,11,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169668 : Forces 14 118 15 [1,6,9,14,4,8,0,10,11,13,0,3,2] [] Required := by
  refine collision 0 5 7 10 34 ?_
  decide +kernel

theorem step169669 : Forces 14 118 15 [1,6,9,0,4,8,14,10,11,13,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step169670 : Forces 14 118 15 [1,6,9,0,4,8,0,10,11,13,14,3,2] [] Required := by
  refine priced 9998 [(769,p 0xa92730939478c41862083102),(1539,p 0x39ce)] ?_
  decide +kernel

theorem step152790 : Forces 14 118 14 [1,6,9,0,4,8,0,10,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step169667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169668⟩, True.intro⟩, True.intro⟩, step169669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152791 : Forces 14 118 14 [1,6,9,0,4,8,0,10,11,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118156 : Forces 14 118 13 [1,6,9,0,4,8,0,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step152787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152788⟩, True.intro⟩, True.intro⟩, step152789⟩, True.intro⟩, True.intro⟩, step152790⟩, step152791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71379 : Forces 14 118 12 [1,6,9,0,4,8,0,10,11,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118156
  decide +kernel

theorem step152792 : Forces 14 118 14 [1,6,9,0,4,8,0,10,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step152793 : Forces 14 118 14 [1,6,9,13,4,8,0,10,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step169671 : Forces 14 118 15 [1,6,9,0,4,8,13,10,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169672 : Forces 14 118 15 [1,6,9,14,4,8,13,10,0,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step169673 : Forces 14 118 15 [1,6,9,0,4,8,13,10,14,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step169674 : Forces 14 118 15 [1,6,9,0,4,8,13,10,0,11,14,3,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step152794 : Forces 14 118 14 [1,6,9,0,4,8,13,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step169671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169673⟩, True.intro⟩, step169674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169675 : Forces 14 118 15 [1,6,9,0,4,8,0,10,13,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169676 : Forces 14 118 15 [1,6,9,14,4,8,0,10,13,11,0,3,2] [] Required := by
  refine collision 0 5 7 10 34 ?_
  decide +kernel

theorem step169677 : Forces 14 118 15 [1,6,9,0,4,8,14,10,13,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step169678 : Forces 14 118 15 [1,6,9,0,4,8,0,10,13,11,14,3,2] [] Required := by
  refine priced 10 [(1,p 0x990730839468c41852082902),(3,p 0x39ce)] ?_
  decide +kernel

theorem step152795 : Forces 14 118 14 [1,6,9,0,4,8,0,10,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step169675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169676⟩, True.intro⟩, True.intro⟩, step169677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152796 : Forces 14 118 14 [1,6,9,0,4,8,0,10,0,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118157 : Forces 14 118 13 [1,6,9,0,4,8,0,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step152792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152793⟩, True.intro⟩, True.intro⟩, step152794⟩, True.intro⟩, step152795⟩, True.intro⟩, step152796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71380 : Forces 14 118 12 [1,6,9,0,4,8,0,10,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118157
  decide +kernel

theorem step71381 : Forces 14 118 12 [1,6,9,0,4,8,0,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37853 : Forces 14 118 11 [1,6,9,0,4,8,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71377⟩, True.intro⟩, True.intro⟩, step71378⟩, True.intro⟩, step71379⟩, step71380⟩, step71381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37854 : Forces 14 118 11 [1,6,9,0,4,8,0,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x6db35492ea92730939478c41862083102),(370,p 0x36529444739c2108),(1482,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step71382 : Forces 14 118 12 [1,6,9,0,4,8,0,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step71383 : Forces 14 118 12 [1,6,9,11,4,8,0,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71384 : Forces 14 118 12 [1,6,9,0,4,8,11,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(286,p 0x366ad46d5290712830941478c41862083102),(571,p 0x366ad4655250710830841478c41852082902),(2857,p 0x2d6b264210)] ?_
  decide +kernel

theorem step152797 : Forces 14 118 14 [1,6,9,0,4,8,0,11,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step152798 : Forces 14 118 14 [1,6,9,13,4,8,0,11,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step169679 : Forces 14 118 15 [1,6,9,0,4,8,13,11,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169680 : Forces 14 118 15 [1,6,9,14,4,8,13,11,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step169681 : Forces 14 118 15 [1,6,9,0,4,8,13,11,14,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step169682 : Forces 14 118 15 [1,6,9,0,4,8,13,11,0,10,14,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step152799 : Forces 14 118 14 [1,6,9,0,4,8,13,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step169679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169681⟩, True.intro⟩, step169682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169683 : Forces 14 118 15 [1,6,9,0,4,8,0,11,13,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169684 : Forces 14 118 15 [1,6,9,14,4,8,0,11,13,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step185907 : Forces 14 118 18 [1,6,9,0,4,8,14,11,13,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185908 : Forces 14 118 18 [1,6,9,17,4,8,14,11,13,10,0,3,2] [] Required := by
  refine collision 2 6 6 9 38 ?_
  decide +kernel

theorem step185909 : Forces 14 118 18 [1,6,9,0,4,8,14,11,13,10,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183872 : Forces 14 118 17 [1,6,9,0,4,8,14,11,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step185907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178648 : Forces 14 118 16 [1,6,9,0,4,8,14,11,13,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183872
  decide +kernel

theorem step169685 : Forces 14 118 15 [1,6,9,0,4,8,14,11,13,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178648
  decide +kernel

theorem step169686 : Forces 14 118 15 [1,6,9,0,4,8,0,11,13,10,14,3,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step152800 : Forces 14 118 14 [1,6,9,0,4,8,0,11,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step169683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169684⟩, True.intro⟩, True.intro⟩, step169685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152801 : Forces 14 118 14 [1,6,9,0,4,8,0,11,0,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118158 : Forces 14 118 13 [1,6,9,0,4,8,0,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step152797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152798⟩, True.intro⟩, True.intro⟩, step152799⟩, True.intro⟩, step152800⟩, True.intro⟩, step152801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71385 : Forces 14 118 12 [1,6,9,0,4,8,0,11,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118158
  decide +kernel

theorem step71386 : Forces 14 118 12 [1,6,9,0,4,8,0,0,11,10,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692ea92730939478c41862083102),(277,p 0x366ad435692a990730839468c41852082902),(1945,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step71387 : Forces 14 118 12 [1,6,9,0,4,8,0,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37855 : Forces 14 118 11 [1,6,9,0,4,8,0,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71383⟩, True.intro⟩, True.intro⟩, step71384⟩, step71385⟩, step71386⟩, True.intro⟩, step71387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37856 : Forces 14 118 11 [1,6,9,0,4,8,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20396 : Forces 14 118 10 [1,6,9,0,4,8,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37851⟩, True.intro⟩, True.intro⟩, step37852⟩, step37853⟩, step37854⟩, step37855⟩, step37856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20397 : Forces 14 118 10 [1,6,0,9,4,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xdb6daea92730839441c834518828c2),(1,p 0xdb6daa992730839439c834518828c2)] ?_
  decide +kernel

theorem step37857 : Forces 14 118 11 [1,6,0,0,4,8,9,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step37858 : Forces 14 118 11 [1,6,10,0,4,8,9,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step37859 : Forces 14 118 11 [1,6,0,10,4,8,9,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step71388 : Forces 14 118 12 [1,6,0,0,4,8,9,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step71389 : Forces 14 118 12 [1,6,11,0,4,8,9,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step71390 : Forces 14 118 12 [1,6,0,11,4,8,9,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step71391 : Forces 14 118 12 [1,6,0,0,4,8,9,10,11,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step152802 : Forces 14 118 14 [1,6,0,0,4,8,9,10,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step152803 : Forces 14 118 14 [1,6,13,0,4,8,9,10,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step152804 : Forces 14 118 14 [1,6,0,13,4,8,9,10,0,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152805 : Forces 14 118 14 [1,6,0,0,4,8,9,10,13,11,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x366ad435691ab4113c618830c2),(833,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step152806 : Forces 14 118 14 [1,6,0,0,4,8,9,10,0,11,13,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step118159 : Forces 14 118 13 [1,6,0,0,4,8,9,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step152802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152803⟩, step152804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152805⟩, True.intro⟩, step152806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71392 : Forces 14 118 12 [1,6,0,0,4,8,9,10,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118159
  decide +kernel

theorem step71393 : Forces 14 118 12 [1,6,0,0,4,8,9,10,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940d1c318818c2),(1,p 0x2a992940b1c318818c2),(1,p 0x1525291618c6),(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step37860 : Forces 14 118 11 [1,6,0,0,4,8,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71389⟩, step71390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71391⟩, step71392⟩, step71393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37861 : Forces 14 118 11 [1,6,0,0,4,8,9,0,10,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e250612828f34518828c2),(1,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step71394 : Forces 14 118 12 [1,6,0,0,4,8,9,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step71395 : Forces 14 118 12 [1,6,11,0,4,8,9,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step71396 : Forces 14 118 12 [1,6,0,11,4,8,9,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step152807 : Forces 14 118 14 [1,6,0,0,4,8,9,11,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step152808 : Forces 14 118 14 [1,6,13,0,4,8,9,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step152809 : Forces 14 118 14 [1,6,0,13,4,8,9,11,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step169687 : Forces 14 118 15 [1,6,0,0,4,8,9,11,13,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step169688 : Forces 14 118 15 [1,6,14,0,4,8,9,11,13,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step169689 : Forces 14 118 15 [1,6,0,14,4,8,9,11,13,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step169690 : Forces 14 118 15 [1,6,0,0,4,8,9,11,13,10,14,3,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step152810 : Forces 14 118 14 [1,6,0,0,4,8,9,11,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step169687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169688⟩, step169689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152811 : Forces 14 118 14 [1,6,0,0,4,8,9,11,0,10,13,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step118160 : Forces 14 118 13 [1,6,0,0,4,8,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step152807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152808⟩, step152809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152810⟩, True.intro⟩, step152811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71397 : Forces 14 118 12 [1,6,0,0,4,8,9,11,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118160
  decide +kernel

theorem step71398 : Forces 14 118 12 [1,6,0,0,4,8,9,0,11,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step71399 : Forces 14 118 12 [1,6,0,0,4,8,9,0,0,10,11,3,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step37862 : Forces 14 118 11 [1,6,0,0,4,8,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71395⟩, step71396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71397⟩, step71398⟩, True.intro⟩, step71399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37863 : Forces 14 118 11 [1,6,0,0,4,8,9,0,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x55321081218c6)] ?_
  decide +kernel

theorem step20398 : Forces 14 118 10 [1,6,0,0,4,8,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37858⟩, step37859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37860⟩, step37861⟩, step37862⟩, step37863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37864 : Forces 14 118 11 [1,6,0,0,4,8,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step71400 : Forces 14 118 12 [1,6,10,0,4,8,0,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step71401 : Forces 14 118 12 [1,6,10,11,4,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step71402 : Forces 14 118 12 [1,6,10,0,4,8,11,9,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x36db65a50292712930949488e41862083102),(5,p 0x6d54c94a02908),(3,p 0x2a4a52),(6,p 0x5294)] ?_
  decide +kernel

theorem step152812 : Forces 14 118 14 [1,6,10,0,4,8,0,9,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step152813 : Forces 14 118 14 [1,6,10,13,4,8,0,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step169691 : Forces 14 118 15 [1,6,10,0,4,8,13,9,11,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step169692 : Forces 14 118 15 [1,6,10,14,4,8,13,9,11,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step169693 : Forces 14 118 15 [1,6,10,0,4,8,13,9,11,14,0,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step169694 : Forces 14 118 15 [1,6,10,0,4,8,13,9,11,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152814 : Forces 14 118 14 [1,6,10,0,4,8,13,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step169691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169693⟩, step169694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169695 : Forces 14 118 15 [1,6,10,0,4,8,0,9,11,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169696 : Forces 14 118 15 [1,6,10,14,4,8,0,9,11,13,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step178649 : Forces 14 118 16 [1,6,10,0,4,8,14,9,11,13,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178650 : Forces 14 118 16 [1,6,10,15,4,8,14,9,11,13,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step178651 : Forces 14 118 16 [1,6,10,0,4,8,14,9,11,13,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step169697 : Forces 14 118 15 [1,6,10,0,4,8,14,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step178649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169698 : Forces 14 118 15 [1,6,10,0,4,8,0,9,11,13,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152815 : Forces 14 118 14 [1,6,10,0,4,8,0,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step169695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169696⟩, True.intro⟩, True.intro⟩, step169697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152816 : Forces 14 118 14 [1,6,10,0,4,8,0,9,11,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118161 : Forces 14 118 13 [1,6,10,0,4,8,0,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step152812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152813⟩, True.intro⟩, True.intro⟩, step152814⟩, True.intro⟩, True.intro⟩, step152815⟩, step152816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71403 : Forces 14 118 12 [1,6,10,0,4,8,0,9,11,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118161
  decide +kernel

theorem step152817 : Forces 14 118 14 [1,6,10,0,4,8,0,9,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step152818 : Forces 14 118 14 [1,6,10,13,4,8,0,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step169699 : Forces 14 118 15 [1,6,10,0,4,8,13,9,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169700 : Forces 14 118 15 [1,6,10,14,4,8,13,9,0,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step169701 : Forces 14 118 15 [1,6,10,0,4,8,13,9,14,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step169702 : Forces 14 118 15 [1,6,10,0,4,8,13,9,0,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152819 : Forces 14 118 14 [1,6,10,0,4,8,13,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step169699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169701⟩, True.intro⟩, step169702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169703 : Forces 14 118 15 [1,6,10,0,4,8,0,9,13,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169704 : Forces 14 118 15 [1,6,10,14,4,8,0,9,13,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step169705 : Forces 14 118 15 [1,6,10,0,4,8,14,9,13,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step169706 : Forces 14 118 15 [1,6,10,0,4,8,0,9,13,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152820 : Forces 14 118 14 [1,6,10,0,4,8,0,9,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step169703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169704⟩, True.intro⟩, True.intro⟩, step169705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152821 : Forces 14 118 14 [1,6,10,0,4,8,0,9,0,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118162 : Forces 14 118 13 [1,6,10,0,4,8,0,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step152817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152818⟩, True.intro⟩, True.intro⟩, step152819⟩, True.intro⟩, step152820⟩, True.intro⟩, step152821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71404 : Forces 14 118 12 [1,6,10,0,4,8,0,9,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118162
  decide +kernel

theorem step71405 : Forces 14 118 12 [1,6,10,0,4,8,0,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step37865 : Forces 14 118 11 [1,6,10,0,4,8,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71401⟩, True.intro⟩, True.intro⟩, step71402⟩, True.intro⟩, step71403⟩, step71404⟩, step71405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37866 : Forces 14 118 11 [1,6,0,10,4,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step71406 : Forces 14 118 12 [1,6,0,0,4,8,10,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step71407 : Forces 14 118 12 [1,6,11,0,4,8,10,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step71408 : Forces 14 118 12 [1,6,0,11,4,8,10,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step71409 : Forces 14 118 12 [1,6,0,0,4,8,10,9,11,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x36d9aa48d520528e294614a2913c618830c2),(1053,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step152822 : Forces 14 118 14 [1,6,0,0,4,8,10,9,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step152823 : Forces 14 118 14 [1,6,13,0,4,8,10,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step152824 : Forces 14 118 14 [1,6,0,13,4,8,10,9,0,11,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d281493894984a4a34618830c2),(2,p 0xd9ab51b29281493894984a4a34518828c2),(2,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step152825 : Forces 14 118 14 [1,6,0,0,4,8,10,9,13,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step152826 : Forces 14 118 14 [1,6,0,0,4,8,10,9,0,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step118163 : Forces 14 118 13 [1,6,0,0,4,8,10,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step152822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152823⟩, step152824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152825⟩, True.intro⟩, step152826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71410 : Forces 14 118 12 [1,6,0,0,4,8,10,9,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118163
  decide +kernel

theorem step71411 : Forces 14 118 12 [1,6,0,0,4,8,10,9,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940d1c318818c2),(1,p 0x2a992940b1c318818c2),(1,p 0x1525291618c6),(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step37867 : Forces 14 118 11 [1,6,0,0,4,8,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71407⟩, step71408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71409⟩, step71410⟩, step71411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71412 : Forces 14 118 12 [1,6,0,0,4,8,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step152827 : Forces 14 118 14 [1,6,11,0,4,8,0,9,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step152828 : Forces 14 118 14 [1,6,11,13,4,8,0,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step169707 : Forces 14 118 15 [1,6,11,0,4,8,13,9,10,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step169708 : Forces 14 118 15 [1,6,11,14,4,8,13,9,10,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step178652 : Forces 14 118 16 [1,6,11,0,4,8,13,9,10,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178653 : Forces 14 118 16 [1,6,11,15,4,8,13,9,10,14,0,3,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step178654 : Forces 14 118 16 [1,6,11,0,4,8,13,9,10,14,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step169709 : Forces 14 118 15 [1,6,11,0,4,8,13,9,10,14,0,3,2] [] Required := by
  refine splitGap ?_ step178652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169710 : Forces 14 118 15 [1,6,11,0,4,8,13,9,10,0,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step152829 : Forces 14 118 14 [1,6,11,0,4,8,13,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step169707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169709⟩, step169710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169711 : Forces 14 118 15 [1,6,11,0,4,8,0,9,10,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169712 : Forces 14 118 15 [1,6,11,14,4,8,0,9,10,13,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step169713 : Forces 14 118 15 [1,6,11,0,4,8,14,9,10,13,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step169714 : Forces 14 118 15 [1,6,11,0,4,8,0,9,10,13,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step152830 : Forces 14 118 14 [1,6,11,0,4,8,0,9,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step169711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169712⟩, True.intro⟩, True.intro⟩, step169713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152831 : Forces 14 118 14 [1,6,11,0,4,8,0,9,10,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118164 : Forces 14 118 13 [1,6,11,0,4,8,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step152827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152828⟩, True.intro⟩, True.intro⟩, step152829⟩, True.intro⟩, True.intro⟩, step152830⟩, step152831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71413 : Forces 14 118 12 [1,6,11,0,4,8,0,9,10,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118164
  decide +kernel

theorem step71414 : Forces 14 118 12 [1,6,0,11,4,8,0,9,10,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step71415 : Forces 14 118 12 [1,6,0,0,4,8,11,9,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step71416 : Forces 14 118 12 [1,6,0,0,4,8,0,9,10,11,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad435691ab41528e614729134618830c2),(2,p 0x366ad435691ab41524e612728f34618830c2),(4,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step152832 : Forces 14 118 14 [1,6,0,0,4,8,0,9,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step152833 : Forces 14 118 14 [1,6,13,0,4,8,0,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step152834 : Forces 14 118 14 [1,6,0,13,4,8,0,9,10,0,11,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48d520992730939441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step178655 : Forces 14 118 16 [1,6,0,0,4,8,13,9,10,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step178656 : Forces 14 118 16 [1,6,15,0,4,8,13,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step178657 : Forces 14 118 16 [1,6,0,15,4,8,13,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178658 : Forces 14 118 16 [1,6,0,0,4,8,13,9,10,15,11,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step169715 : Forces 14 118 15 [1,6,0,0,4,8,13,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step178655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178656⟩, step178657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152835 : Forces 14 118 14 [1,6,0,0,4,8,13,9,10,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169715
  decide +kernel

theorem step152836 : Forces 14 118 14 [1,6,0,0,4,8,0,9,10,13,11,3,2] [] Required := by
  refine priced 11 [(1,p 0x1524e612728f34518828c2)] ?_
  decide +kernel

theorem step118165 : Forces 14 118 13 [1,6,0,0,4,8,0,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step152832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152833⟩, step152834⟩, True.intro⟩, True.intro⟩, step152835⟩, True.intro⟩, True.intro⟩, step152836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71417 : Forces 14 118 12 [1,6,0,0,4,8,0,9,10,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step118165
  decide +kernel

theorem step37868 : Forces 14 118 11 [1,6,0,0,4,8,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71413⟩, step71414⟩, True.intro⟩, True.intro⟩, step71415⟩, True.intro⟩, True.intro⟩, step71416⟩, step71417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71418 : Forces 14 118 12 [1,6,0,0,4,8,0,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step152837 : Forces 14 118 14 [1,6,11,0,4,8,0,9,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step152838 : Forces 14 118 14 [1,6,11,13,4,8,0,9,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step169716 : Forces 14 118 15 [1,6,11,0,4,8,13,9,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169717 : Forces 14 118 15 [1,6,11,14,4,8,13,9,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step178659 : Forces 14 118 16 [1,6,11,0,4,8,13,9,14,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178660 : Forces 14 118 16 [1,6,11,15,4,8,13,9,14,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step178661 : Forces 14 118 16 [1,6,11,0,4,8,13,9,14,10,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step169718 : Forces 14 118 15 [1,6,11,0,4,8,13,9,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step178659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169719 : Forces 14 118 15 [1,6,11,0,4,8,13,9,0,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step152839 : Forces 14 118 14 [1,6,11,0,4,8,13,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step169716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169718⟩, True.intro⟩, step169719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169720 : Forces 14 118 15 [1,6,11,0,4,8,0,9,13,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169721 : Forces 14 118 15 [1,6,11,14,4,8,0,9,13,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step169722 : Forces 14 118 15 [1,6,11,0,4,8,14,9,13,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step169723 : Forces 14 118 15 [1,6,11,0,4,8,0,9,13,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step152840 : Forces 14 118 14 [1,6,11,0,4,8,0,9,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step169720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169721⟩, True.intro⟩, True.intro⟩, step169722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152841 : Forces 14 118 14 [1,6,11,0,4,8,0,9,0,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118166 : Forces 14 118 13 [1,6,11,0,4,8,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step152837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152838⟩, True.intro⟩, True.intro⟩, step152839⟩, True.intro⟩, step152840⟩, True.intro⟩, step152841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71419 : Forces 14 118 12 [1,6,11,0,4,8,0,9,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118166
  decide +kernel

theorem step71420 : Forces 14 118 12 [1,6,0,11,4,8,0,9,0,10,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad46cc4a0a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step152842 : Forces 14 118 14 [1,6,0,0,4,8,11,9,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step152843 : Forces 14 118 14 [1,6,13,0,4,8,11,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step152844 : Forces 14 118 14 [1,6,0,13,4,8,11,9,0,10,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d281493894984a4a34618830c2),(2,p 0xd9ab51b29281493894984a4a34518828c2),(2,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step152845 : Forces 14 118 14 [1,6,0,0,4,8,11,9,13,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step152846 : Forces 14 118 14 [1,6,0,0,4,8,11,9,0,10,13,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step118167 : Forces 14 118 13 [1,6,0,0,4,8,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step152842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152843⟩, step152844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152845⟩, True.intro⟩, step152846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71421 : Forces 14 118 12 [1,6,0,0,4,8,11,9,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118167
  decide +kernel

theorem step71422 : Forces 14 118 12 [1,6,0,0,4,8,0,9,11,10,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step71423 : Forces 14 118 12 [1,6,0,0,4,8,0,9,0,10,11,3,2] [] Required := by
  refine priced 10002 [(435,p 0xd9a941524e612728f34618830c2),(869,p 0xa9294111ce60e728d24318818c2),(435,p 0xa9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step37869 : Forces 14 118 11 [1,6,0,0,4,8,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71419⟩, step71420⟩, True.intro⟩, True.intro⟩, step71421⟩, True.intro⟩, step71422⟩, True.intro⟩, step71423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37870 : Forces 14 118 11 [1,6,0,0,4,8,0,9,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step20399 : Forces 14 118 10 [1,6,0,0,4,8,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37865⟩, step37866⟩, True.intro⟩, True.intro⟩, step37867⟩, True.intro⟩, step37868⟩, step37869⟩, step37870⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
