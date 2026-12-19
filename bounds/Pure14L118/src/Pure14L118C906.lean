import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11479 : Forces 14 118 9 [1,0,0,0,6,7,0,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc20e51e6962882),(2,p 0x1b6d529282641cc1ce51a4922082),(2,p 0xdaa99294111ce61238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40064 : Forces 14 118 11 [1,8,0,0,6,7,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76739 : Forces 14 118 12 [1,8,10,0,6,7,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76740 : Forces 14 118 12 [1,8,10,11,6,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step76741 : Forces 14 118 12 [1,8,10,0,6,7,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step76742 : Forces 14 118 12 [1,8,10,0,6,7,0,4,11,0,0,3,2] [] Required := by
  refine priced 10001 [(103,p 0x36d9aa48d520a94730a39488e41862083102),(461,p 0x36d9aa48d520a92730939488c41862083102),(154,p 0x36d9aa48d520a92730939468c41852082902),(461,p 0x3652944473982108)] ?_
  decide +kernel

theorem step124630 : Forces 14 118 13 [1,8,10,0,6,7,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124631 : Forces 14 118 13 [1,8,10,12,6,7,0,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step124632 : Forces 14 118 13 [1,8,10,0,6,7,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step124633 : Forces 14 118 13 [1,8,10,0,6,7,0,4,12,11,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step171785 : Forces 14 118 15 [1,8,10,0,6,7,0,4,0,11,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step171786 : Forces 14 118 15 [1,8,10,14,6,7,0,4,0,11,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c8),(2,p 0x2a52504c839839ca),(2,p 0x1325282239cc)] ?_
  decide +kernel

theorem step171787 : Forces 14 118 15 [1,8,10,0,6,7,14,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171788 : Forces 14 118 15 [1,8,10,0,6,7,0,4,14,11,12,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step156606 : Forces 14 118 14 [1,8,10,0,6,7,0,4,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step171785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171786⟩, True.intro⟩, True.intro⟩, step171787⟩, True.intro⟩, step171788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124634 : Forces 14 118 13 [1,8,10,0,6,7,0,4,0,11,12,3,2] [] Required := by
  refine advance 4 6 ?_ step156606
  decide +kernel

theorem step76743 : Forces 14 118 12 [1,8,10,0,6,7,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124631⟩, True.intro⟩, True.intro⟩, step124632⟩, True.intro⟩, step124633⟩, True.intro⟩, step124634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124635 : Forces 14 118 13 [1,8,10,0,6,7,0,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839478c41852082902),(2,p 0x1b54a4a0990730739468841842082102),(2,p 0xaa64a504473982108)] ?_
  decide +kernel

theorem step124636 : Forces 14 118 13 [1,8,10,12,6,7,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step124637 : Forces 14 118 13 [1,8,10,0,6,7,12,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step124638 : Forces 14 118 13 [1,8,10,0,6,7,0,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step179901 : Forces 14 118 16 [1,8,10,0,6,7,0,4,0,12,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step179902 : Forces 14 118 16 [1,8,10,15,6,7,0,4,0,12,11,3,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step179903 : Forces 14 118 16 [1,8,10,0,6,7,15,4,0,12,11,3,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step179904 : Forces 14 118 16 [1,8,10,0,6,7,0,4,15,12,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step171789 : Forces 14 118 15 [1,8,10,0,6,7,0,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step179901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179902⟩, True.intro⟩, True.intro⟩, step179903⟩, True.intro⟩, step179904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156607 : Forces 14 118 14 [1,8,10,0,6,7,0,4,0,12,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171789
  decide +kernel

theorem step124639 : Forces 14 118 13 [1,8,10,0,6,7,0,4,0,12,11,3,2] [] Required := by
  refine advance 4 6 ?_ step156607
  decide +kernel

theorem step76744 : Forces 14 118 12 [1,8,10,0,6,7,0,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step124635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124636⟩, True.intro⟩, True.intro⟩, step124637⟩, True.intro⟩, step124638⟩, step124639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40065 : Forces 14 118 11 [1,8,10,0,6,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76740⟩, True.intro⟩, True.intro⟩, step76741⟩, True.intro⟩, step76742⟩, step76743⟩, step76744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40066 : Forces 14 118 11 [1,8,0,10,6,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(592,p 0x6db6cd4a0a92730839441c834618830c2),(132,p 0x6db5ca4a0992730839441c834518828c2),(197,p 0x6db54a4a0990730839439c82c418820c2),(197,p 0x36aa64a5044739818c6)] ?_
  decide +kernel

theorem step40067 : Forces 14 118 11 [1,8,0,0,6,7,10,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step40068 : Forces 14 118 11 [1,8,0,0,6,7,0,4,10,0,0,3,2] [] Required := by
  refine priced 10006 [(102,p 0x6db35491aa41728e614729134618830c2),(507,p 0x6db35491aa41524e612729134618830c2),(102,p 0x6db35491aa41524e612728d34518828c2),(457,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step40069 : Forces 14 118 11 [1,8,0,0,6,7,0,4,0,10,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0x6cd5a8d9a941528e612729134618830c2),(278,p 0x6cd5a8d9a941524e610729134618830c2),(555,p 0x6cd5a8a94941120e610728d24318818c2)] ?_
  decide +kernel

theorem step40070 : Forces 14 118 11 [1,8,0,0,6,7,0,4,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step21466 : Forces 14 118 10 [1,8,0,0,6,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40065⟩, step40066⟩, True.intro⟩, True.intro⟩, step40067⟩, True.intro⟩, step40068⟩, step40069⟩, step40070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11480 : Forces 14 118 9 [1,8,0,0,6,7,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21466
  decide +kernel

theorem step21467 : Forces 14 118 10 [1,0,8,0,6,7,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76745 : Forces 14 118 12 [1,9,8,0,6,7,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76746 : Forces 14 118 12 [1,9,8,11,6,7,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step76747 : Forces 14 118 12 [1,9,8,0,6,7,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step76748 : Forces 14 118 12 [1,9,8,0,6,7,0,4,11,0,0,3,2] [] Required := by
  refine priced 10001 [(103,p 0x36d9aa48d520a94730a39488e41862083102),(461,p 0x36d9aa48d520a92730939488c41862083102),(154,p 0x36d9aa48d520a92730939468c41852082902),(461,p 0x3652944473982108)] ?_
  decide +kernel

theorem step124640 : Forces 14 118 13 [1,9,8,0,6,7,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124641 : Forces 14 118 13 [1,9,8,12,6,7,0,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step124642 : Forces 14 118 13 [1,9,8,0,6,7,12,4,0,11,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x1b356a366a502d2714930a49488e41862083102),(6,p 0x6cd5a8a94940a49c68a41842082102),(4,p 0x1b356a2a52502527162906)] ?_
  decide +kernel

theorem step124643 : Forces 14 118 13 [1,9,8,0,6,7,0,4,12,11,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124644 : Forces 14 118 13 [1,9,8,0,6,7,0,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76749 : Forces 14 118 12 [1,9,8,0,6,7,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124641⟩, True.intro⟩, True.intro⟩, step124642⟩, True.intro⟩, step124643⟩, True.intro⟩, step124644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76750 : Forces 14 118 12 [1,9,8,0,6,7,0,4,0,0,11,3,2] [] Required := by
  refine priced 10004 [(417,p 0x1b6cd4a0a92730939478c41862083102),(312,p 0x1b54a4a0890730839468a41842082102),(313,p 0x6d529282241cc20e51a2906),(833,p 0x2a992940839c2108)] ?_
  decide +kernel

theorem step40071 : Forces 14 118 11 [1,9,8,0,6,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76746⟩, True.intro⟩, True.intro⟩, step76747⟩, True.intro⟩, step76748⟩, step76749⟩, step76750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21468 : Forces 14 118 10 [1,9,8,0,6,7,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40071
  decide +kernel

theorem step21469 : Forces 14 118 10 [1,0,8,9,6,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21470 : Forces 14 118 10 [1,0,8,0,6,7,9,4,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step21471 : Forces 14 118 10 [1,0,8,0,6,7,0,4,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step21472 : Forces 14 118 10 [1,0,8,0,6,7,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21473 : Forces 14 118 10 [1,0,8,0,6,7,0,4,0,0,9,3,2] [] Required := by
  refine priced 10003 [(270,p 0x36d9a941524e61272911c831a3082),(271,p 0x36d98941324e610728d1883162882),(135,p 0x36a94941320e610728d1483122082),(405,p 0x36a92941120e60e728b14830e1882),(676,p 0x154c94a041ce10840e1882)] ?_
  decide +kernel

theorem step11481 : Forces 14 118 9 [1,0,8,0,6,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21468⟩, True.intro⟩, step21469⟩, True.intro⟩, True.intro⟩, step21470⟩, True.intro⟩, step21471⟩, step21472⟩, step21473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11482 : Forces 14 118 9 [1,0,0,8,6,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0xdb6d96941524e610728839069a3082),(566,p 0xdb6d96941524e61072873906962882),(188,p 0xdb6c94941324e61072873906962882),(189,p 0xdaa4a5244739838a1082)] ?_
  decide +kernel

theorem step11483 : Forces 14 118 9 [1,0,0,0,6,7,8,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(182,p 0xdb6d9a940a49c524c29252269a3082),(30,p 0xdb6d9a940a49c524c25252269a3082),(91,p 0xdb6d9a940949c4a4c25252269a3082),(30,p 0x6db6cd4a04a4e25261a69a3082),(182,p 0x6db5cb4a04a4e25261a6922082),(606,p 0x36daa525025271a4922082),(303,p 0x1b55325281238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step11484 : Forces 14 118 9 [1,0,0,0,6,7,0,4,8,0,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0xdb66a9235482a51cc28e52279a3082),(666,p 0xd5ac38a1082),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step11485 : Forces 14 118 9 [1,0,0,0,6,7,0,4,0,8,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11486 : Forces 14 118 9 [1,0,0,0,6,7,0,4,0,0,8,3,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step4851 : Forces 14 118 8 [1,0,0,0,6,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11480⟩, step11481⟩, step11482⟩, True.intro⟩, True.intro⟩, step11483⟩, True.intro⟩, step11484⟩, step11485⟩, step11486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11487 : Forces 14 118 9 [1,0,0,0,6,0,7,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40072 : Forces 14 118 11 [1,8,0,0,6,0,7,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124645 : Forces 14 118 13 [1,8,10,0,6,0,7,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step124646 : Forces 14 118 13 [1,8,10,12,6,0,7,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step124647 : Forces 14 118 13 [1,8,10,0,6,12,7,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step156608 : Forces 14 118 14 [1,8,10,0,6,0,7,4,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step156609 : Forces 14 118 14 [1,8,10,13,6,0,7,4,12,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step156610 : Forces 14 118 14 [1,8,10,0,6,13,7,4,12,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step156611 : Forces 14 118 14 [1,8,10,0,6,0,7,4,12,13,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x1b356a1ab48d5a05ace54931488c41852082902),(1,p 0x1b356a1ab48d5a05ace4c931488c41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step156612 : Forces 14 118 14 [1,8,10,0,6,0,7,4,12,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step124648 : Forces 14 118 13 [1,8,10,0,6,0,7,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step156608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156609⟩, True.intro⟩, step156610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156611⟩, step156612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124649 : Forces 14 118 13 [1,8,10,0,6,0,7,4,0,12,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step124650 : Forces 14 118 13 [1,8,10,0,6,0,7,4,0,0,12,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b54a4a04a4e44831458a41842082102),(1428,p 0x2a99294063182108)] ?_
  decide +kernel

theorem step76751 : Forces 14 118 12 [1,8,10,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step124645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124646⟩, True.intro⟩, step124647⟩, True.intro⟩, True.intro⟩, step124648⟩, step124649⟩, step124650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40073 : Forces 14 118 11 [1,8,10,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step76751
  decide +kernel

theorem step40074 : Forces 14 118 11 [1,8,0,10,6,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(351,p 0x6db6cb4a0524e4c831441882c518828c2),(175,p 0x6db5ca4a0524e4c831441882c518828c2),(527,p 0x6db5ca4a0524e44831439882c518828c2),(526,p 0xdaa992940631818c6)] ?_
  decide +kernel

theorem step40075 : Forces 14 118 11 [1,8,0,0,6,10,7,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step40076 : Forces 14 118 11 [1,8,0,0,6,0,7,4,10,0,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x6db35491aa40c51c992629134518828c2),(445,p 0x6db354918a40a51c992629134518828c2),(666,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step40077 : Forces 14 118 11 [1,8,0,0,6,0,7,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(323,p 0x6cd5a8d9a940b49c992629134518828c2),(322,p 0x6cd5a8a94940a49c890628d2c418820c2),(645,p 0x6cd5a8a94940949c890628b2c418820c2)] ?_
  decide +kernel

theorem step40078 : Forces 14 118 11 [1,8,0,0,6,0,7,4,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step21474 : Forces 14 118 10 [1,8,0,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40073⟩, step40074⟩, True.intro⟩, step40075⟩, True.intro⟩, True.intro⟩, step40076⟩, step40077⟩, step40078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11488 : Forces 14 118 9 [1,8,0,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21474
  decide +kernel

theorem step21475 : Forces 14 118 10 [1,0,8,0,6,0,7,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step124651 : Forces 14 118 13 [1,9,8,0,6,0,7,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step124652 : Forces 14 118 13 [1,9,8,12,6,0,7,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step124653 : Forces 14 118 13 [1,9,8,0,6,12,7,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step156613 : Forces 14 118 14 [1,9,8,0,6,0,7,4,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step156614 : Forces 14 118 14 [1,9,8,13,6,0,7,4,12,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b6ca52452904473143188)] ?_
  decide +kernel

theorem step156615 : Forces 14 118 14 [1,9,8,0,6,13,7,4,12,0,0,3,2] [] Required := by
  refine priced 10003 [(435,p 0xdb66a92314814a38a51888e41862083102),(1739,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step156616 : Forces 14 118 14 [1,9,8,0,6,0,7,4,12,13,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x1b356a1ab48d5a05ace54931488c41852082902),(1,p 0x1b356a1ab48d5a05ace4c931488c41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step156617 : Forces 14 118 14 [1,9,8,0,6,0,7,4,12,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124654 : Forces 14 118 13 [1,9,8,0,6,0,7,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step156613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156614⟩, True.intro⟩, step156615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156616⟩, step156617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124655 : Forces 14 118 13 [1,9,8,0,6,0,7,4,0,12,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step124656 : Forces 14 118 13 [1,9,8,0,6,0,7,4,0,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76752 : Forces 14 118 12 [1,9,8,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step124651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124652⟩, True.intro⟩, step124653⟩, True.intro⟩, True.intro⟩, step124654⟩, step124655⟩, step124656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40079 : Forces 14 118 11 [1,9,8,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step76752
  decide +kernel

theorem step21476 : Forces 14 118 10 [1,9,8,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40079
  decide +kernel

theorem step21477 : Forces 14 118 10 [1,0,8,9,6,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21478 : Forces 14 118 10 [1,0,8,0,6,9,7,4,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step21479 : Forces 14 118 10 [1,0,8,0,6,0,7,4,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21480 : Forces 14 118 10 [1,0,8,0,6,0,7,4,0,9,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step21481 : Forces 14 118 10 [1,0,8,0,6,0,7,4,0,0,9,3,2] [] Required := by
  refine priced 10001 [(196,p 0x36d9a940a49c99262911c83162882),(49,p 0x36d96940a49c990628f1883162882),(49,p 0x36a94940949c890628d1483162882),(1324,p 0x36a92940949c88e628b14830e1882),(1176,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step11489 : Forces 14 118 9 [1,0,8,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21476⟩, True.intro⟩, step21477⟩, True.intro⟩, step21478⟩, True.intro⟩, True.intro⟩, step21479⟩, step21480⟩, step21481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11490 : Forces 14 118 9 [1,0,0,8,6,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 100 [(4,p 0xdb6d96940a49c99062883106962882),(4,p 0xdb6d96940a49c99062873106962882),(2,p 0xdb6a94940949c89062873105962882),(2,p 0x1ab5894a438a1082),(1,p 0x316b0a1082),(7,p 0xa1082)] ?_
  decide +kernel

theorem step11491 : Forces 14 118 9 [1,0,0,0,6,8,7,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(182,p 0xdb6d9a940a49c524c29252269a3082),(30,p 0xdb6d9a940a49c524c25252269a3082),(91,p 0xdb6d9a940949c4a4c25252269a3082),(30,p 0x6db6cd4a04a4e25261a69a3082),(182,p 0x6db5cb4a04a4e25261a6922082),(606,p 0x36daa525025271a4922082),(303,p 0x1b55325281238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step11492 : Forces 14 118 9 [1,0,0,0,6,0,7,4,8,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step11493 : Forces 14 118 9 [1,0,0,0,6,0,7,4,0,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11494 : Forces 14 118 9 [1,0,0,0,6,0,7,4,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step4852 : Forces 14 118 8 [1,0,0,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11488⟩, step11489⟩, step11490⟩, True.intro⟩, step11491⟩, True.intro⟩, True.intro⟩, step11492⟩, step11493⟩, step11494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4853 : Forces 14 118 8 [1,0,0,0,6,0,0,4,7,0,0,3,2] [] Required := by
  refine priced 10003 [(370,p 0x1b6cd5246a9055324c52269a3082),(371,p 0x1b6cd5246a9055324c51e6962882),(370,p 0x36529444d18c51638e1882),(741,p 0x739c38a1082)] ?_
  decide +kernel

theorem step11495 : Forces 14 118 9 [1,0,0,0,6,0,0,4,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055320c51e6962882),(2,p 0x1b356a2a52504d11cc51a4922082),(2,p 0x356b264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40080 : Forces 14 118 11 [1,8,0,0,6,0,0,4,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step76753 : Forces 14 118 12 [1,8,10,0,6,0,0,4,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76754 : Forces 14 118 12 [1,8,10,11,6,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step124657 : Forces 14 118 13 [1,8,10,0,6,11,0,4,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124658 : Forces 14 118 13 [1,8,10,12,6,11,0,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step156618 : Forces 14 118 14 [1,8,10,0,6,11,12,4,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156619 : Forces 14 118 14 [1,8,10,13,6,11,12,4,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step156620 : Forces 14 118 14 [1,8,10,0,6,11,12,4,13,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step156621 : Forces 14 118 14 [1,8,10,0,6,11,12,4,0,7,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step124659 : Forces 14 118 13 [1,8,10,0,6,11,12,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step156618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156620⟩, True.intro⟩, step156621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124660 : Forces 14 118 13 [1,8,10,0,6,11,0,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step124661 : Forces 14 118 13 [1,8,10,0,6,11,0,4,0,7,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76755 : Forces 14 118 12 [1,8,10,0,6,11,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step124657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124658⟩, True.intro⟩, True.intro⟩, step124659⟩, True.intro⟩, step124660⟩, True.intro⟩, step124661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124662 : Forces 14 118 13 [1,8,10,0,6,0,11,4,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124663 : Forces 14 118 13 [1,8,10,12,6,0,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step124664 : Forces 14 118 13 [1,8,10,0,6,12,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124665 : Forces 14 118 13 [1,8,10,0,6,0,11,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step124666 : Forces 14 118 13 [1,8,10,0,6,0,11,4,0,7,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76756 : Forces 14 118 12 [1,8,10,0,6,0,11,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step124662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124663⟩, True.intro⟩, step124664⟩, True.intro⟩, True.intro⟩, step124665⟩, True.intro⟩, step124666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76757 : Forces 14 118 12 [1,8,10,0,6,0,0,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step76758 : Forces 14 118 12 [1,8,10,0,6,0,0,4,0,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step40081 : Forces 14 118 11 [1,8,10,0,6,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step76753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76754⟩, True.intro⟩, step76755⟩, step76756⟩, True.intro⟩, step76757⟩, True.intro⟩, step76758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40082 : Forces 14 118 11 [1,8,0,10,6,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 10000 [(377,p 0x6cd5a8d9a94154c8314418834518828c2),(189,p 0x6cd5a8d9894154c8314418834518828c2),(189,p 0x6cd5a8a94941344831431882c518828c2),(188,p 0x6cd5a8a94941344831431882c418820c2),(189,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step76759 : Forces 14 118 12 [1,8,0,0,6,10,0,4,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124667 : Forces 14 118 13 [1,8,11,0,6,10,0,4,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124668 : Forces 14 118 13 [1,8,11,12,6,10,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step124669 : Forces 14 118 13 [1,8,11,0,6,10,12,4,0,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step124670 : Forces 14 118 13 [1,8,11,0,6,10,0,4,12,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step124671 : Forces 14 118 13 [1,8,11,0,6,10,0,4,0,7,12,3,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step76760 : Forces 14 118 12 [1,8,11,0,6,10,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step124667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124668⟩, True.intro⟩, True.intro⟩, step124669⟩, True.intro⟩, step124670⟩, True.intro⟩, step124671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76761 : Forces 14 118 12 [1,8,0,11,6,10,0,4,0,7,0,3,2] [] Required := by
  refine priced 9998 [(583,p 0x366ad46cd4a0a92730939441c834618830c2),(334,p 0x1b356a2a525044839841ca2c418820c2),(166,p 0x1b356a2a4a5044839841ca24318818c2)] ?_
  decide +kernel

theorem step76762 : Forces 14 118 12 [1,8,0,0,6,10,11,4,0,7,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0x366ad46cd4a0524e292612929134618830c2),(445,p 0xd9ab515292812938d2c418820c2),(555,p 0xd9ab515292812938d24318818c2)] ?_
  decide +kernel

theorem step76763 : Forces 14 118 12 [1,8,0,0,6,10,0,4,11,7,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step76764 : Forces 14 118 12 [1,8,0,0,6,10,0,4,0,7,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step40083 : Forces 14 118 11 [1,8,0,0,6,10,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step76759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76760⟩, step76761⟩, True.intro⟩, True.intro⟩, step76762⟩, True.intro⟩, step76763⟩, True.intro⟩, step76764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76765 : Forces 14 118 12 [1,8,0,0,6,0,10,4,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124672 : Forces 14 118 13 [1,8,11,0,6,0,10,4,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124673 : Forces 14 118 13 [1,8,11,12,6,0,10,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step124674 : Forces 14 118 13 [1,8,11,0,6,12,10,4,0,7,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x1b356a366a502d2714930a49488e41862083102),(6,p 0x6cd5a8a94940a49c68a41842082102),(4,p 0x1b356a2a52502527162906)] ?_
  decide +kernel

theorem step124675 : Forces 14 118 13 [1,8,11,0,6,0,10,4,12,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step124676 : Forces 14 118 13 [1,8,11,0,6,0,10,4,0,7,12,3,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step76766 : Forces 14 118 12 [1,8,11,0,6,0,10,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step124672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124673⟩, True.intro⟩, step124674⟩, True.intro⟩, True.intro⟩, step124675⟩, True.intro⟩, step124676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76767 : Forces 14 118 12 [1,8,0,11,6,0,10,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad46cd4a0524e4c8314418834518828c2),(233,p 0x366ad45ca4a0524e44831431882c518828c2),(465,p 0x366ad454a4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step76768 : Forces 14 118 12 [1,8,0,0,6,11,10,4,0,7,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0x366ad46cd4a0524e292612929134618830c2),(445,p 0xd9ab515292812938d2c418820c2),(555,p 0xd9ab515292812938d24318818c2)] ?_
  decide +kernel

theorem step76769 : Forces 14 118 12 [1,8,0,0,6,0,10,4,11,7,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76770 : Forces 14 118 12 [1,8,0,0,6,0,10,4,0,7,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step40084 : Forces 14 118 11 [1,8,0,0,6,0,10,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step76765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76766⟩, step76767⟩, True.intro⟩, step76768⟩, True.intro⟩, True.intro⟩, step76769⟩, True.intro⟩, step76770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40085 : Forces 14 118 11 [1,8,0,0,6,0,0,4,10,7,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step40086 : Forces 14 118 11 [1,8,0,0,6,0,0,4,0,7,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21482 : Forces 14 118 10 [1,8,0,0,6,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step40080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40081⟩, step40082⟩, True.intro⟩, step40083⟩, step40084⟩, True.intro⟩, step40085⟩, True.intro⟩, step40086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11496 : Forces 14 118 9 [1,8,0,0,6,0,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21482
  decide +kernel

theorem step21483 : Forces 14 118 10 [1,0,8,0,6,0,0,4,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76771 : Forces 14 118 12 [1,9,8,0,6,0,0,4,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76772 : Forces 14 118 12 [1,9,8,11,6,0,0,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step76773 : Forces 14 118 12 [1,9,8,0,6,11,0,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step124677 : Forces 14 118 13 [1,9,8,0,6,0,11,4,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124678 : Forces 14 118 13 [1,9,8,12,6,0,11,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step124679 : Forces 14 118 13 [1,9,8,0,6,12,11,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step124680 : Forces 14 118 13 [1,9,8,0,6,0,11,4,12,7,0,3,2] [] Required := by
  refine priced 10001 [(500,p 0xd9ab50d5a46ad054931478c41852082902),(167,p 0xd9ab50d5a45ad04c831468a41852082902),(333,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step124681 : Forces 14 118 13 [1,9,8,0,6,0,11,4,0,7,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76774 : Forces 14 118 12 [1,9,8,0,6,0,11,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step124677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124678⟩, True.intro⟩, step124679⟩, True.intro⟩, True.intro⟩, step124680⟩, True.intro⟩, step124681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76775 : Forces 14 118 12 [1,9,8,0,6,0,0,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step76776 : Forces 14 118 12 [1,9,8,0,6,0,0,4,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step40087 : Forces 14 118 11 [1,9,8,0,6,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step76771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76772⟩, True.intro⟩, step76773⟩, step76774⟩, True.intro⟩, step76775⟩, True.intro⟩, step76776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21484 : Forces 14 118 10 [1,9,8,0,6,0,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40087
  decide +kernel

theorem step21485 : Forces 14 118 10 [1,0,8,9,6,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21486 : Forces 14 118 10 [1,0,8,0,6,9,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21487 : Forces 14 118 10 [1,0,8,0,6,0,9,4,0,7,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step21488 : Forces 14 118 10 [1,0,8,0,6,0,0,4,9,7,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step21489 : Forces 14 118 10 [1,0,8,0,6,0,0,4,0,7,9,3,2] [] Required := by
  refine priced 9999 [(784,p 0x1b2d282a990628f1883162882),(196,p 0x1325282278c628b14830e1882),(393,p 0x4c94a089e318a10840e1882),(196,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step11497 : Forces 14 118 9 [1,0,8,0,6,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step21483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21484⟩, True.intro⟩, step21485⟩, True.intro⟩, step21486⟩, step21487⟩, True.intro⟩, step21488⟩, True.intro⟩, step21489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11498 : Forces 14 118 9 [1,0,0,8,6,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d282a99062883106962882),(2,p 0xd9ab51b2d282a99062873106962882),(1,p 0xd9ab51929282689062873106962882)] ?_
  decide +kernel

theorem step11499 : Forces 14 118 9 [1,0,0,0,6,8,0,4,0,7,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11500 : Forces 14 118 9 [1,0,0,0,6,0,8,4,0,7,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11501 : Forces 14 118 9 [1,0,0,0,6,0,0,4,8,7,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a45ad055320c51e6962882),(217,p 0x6ad644f18c51238e1882)] ?_
  decide +kernel

theorem step11502 : Forces 14 118 9 [1,0,0,0,6,0,0,4,0,7,8,3,2] [] Required := by
  refine priced 10004 [(197,p 0x366a5055320c5226962882),(618,p 0x365a5055120c51e6962882),(84,p 0x264a504511cc51a38e1882),(505,p 0x264a5044f18c51238e1882),(85,p 0x4a5244f18c51238a1082)] ?_
  decide +kernel

theorem step4854 : Forces 14 118 8 [1,0,0,0,6,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step11495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11496⟩, step11497⟩, step11498⟩, True.intro⟩, step11499⟩, step11500⟩, True.intro⟩, step11501⟩, True.intro⟩, step11502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4855 : Forces 14 118 8 [1,0,0,0,6,0,0,4,0,0,7,3,2] [] Required := by
  refine priced 10000 [(459,p 0xdb66a5055324c5226962882),(204,p 0xdaa4a504d11cc51a58e1882),(204,p 0xda64a5044f18c51658e1882),(868,p 0xba64a5044d18c51638e1882),(153,p 0xaa64a5044d18c51638e1882),(306,p 0x2a4a5244d18c51638a1082)] ?_
  decide +kernel

end Pure14L118
