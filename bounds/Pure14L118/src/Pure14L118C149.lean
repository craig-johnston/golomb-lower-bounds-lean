import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2867 : Forces 14 118 8 [1,0,0,6,0,0,0,0,4,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa4975534472906962882),(2,p 0x36d94a4954d13c62904922082),(2,p 0x3652944d13c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13638 : Forces 14 118 10 [1,7,0,6,0,0,0,0,4,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step13639 : Forces 14 118 10 [1,7,9,6,0,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 13 [(1,p 0xdb66a925d54d11ca40c51852882942),(1,p 0x1b54a5249a27962948)] ?_
  decide +kernel

theorem step13640 : Forces 14 118 10 [1,7,0,6,9,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 10001 [(81,p 0xdb66a926d54c931449883c618830c2),(732,p 0xdb66a925d54c8314398834518828c2),(81,p 0xdb66a925534c8314398834518828c2),(82,p 0xdaa52924d33c631431882c418820c2),(244,p 0x1ab5933c631818c6)] ?_
  decide +kernel

theorem step26312 : Forces 14 118 11 [1,7,0,6,0,9,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26313 : Forces 14 118 11 [1,7,10,6,0,9,0,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(741,p 0x6db35492aa92730f18a40c51852882942),(370,p 0xdaa52925531ce61a2948),(741,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step26314 : Forces 14 118 11 [1,7,0,6,10,9,0,0,4,0,0,2,3] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step48659 : Forces 14 118 12 [1,7,0,6,0,9,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step48660 : Forces 14 118 12 [1,7,11,6,0,9,10,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step48661 : Forces 14 118 12 [1,7,0,6,11,9,10,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86762 : Forces 14 118 13 [1,7,0,6,0,9,10,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86763 : Forces 14 118 13 [1,7,12,6,0,9,10,11,4,0,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step86764 : Forces 14 118 13 [1,7,0,6,12,9,10,11,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step86765 : Forces 14 118 13 [1,7,0,6,0,9,10,11,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step132840 : Forces 14 118 14 [1,7,0,6,0,9,10,11,4,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step132841 : Forces 14 118 14 [1,7,13,6,0,9,10,11,4,0,12,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step132842 : Forces 14 118 14 [1,7,0,6,13,9,10,11,4,0,12,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step132843 : Forces 14 118 14 [1,7,0,6,0,9,10,11,4,13,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step86766 : Forces 14 118 13 [1,7,0,6,0,9,10,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step132840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132841⟩, True.intro⟩, step132842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48662 : Forces 14 118 12 [1,7,0,6,0,9,10,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86763⟩, True.intro⟩, step86764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86765⟩, step86766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48663 : Forces 14 118 12 [1,7,0,6,0,9,10,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e250622394834518828c2),(257,p 0x366ad435692a520e25061e31482c418820c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step86767 : Forces 14 118 13 [1,7,0,6,0,9,10,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step86768 : Forces 14 118 13 [1,7,12,6,0,9,10,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step86769 : Forces 14 118 13 [1,7,0,6,12,9,10,0,4,0,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86770 : Forces 14 118 13 [1,7,0,6,0,9,10,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86771 : Forces 14 118 13 [1,7,0,6,0,9,10,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48664 : Forces 14 118 12 [1,7,0,6,0,9,10,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86768⟩, True.intro⟩, step86769⟩, True.intro⟩, True.intro⟩, step86770⟩, True.intro⟩, step86771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26315 : Forces 14 118 11 [1,7,0,6,0,9,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48660⟩, True.intro⟩, step48661⟩, True.intro⟩, True.intro⟩, step48662⟩, True.intro⟩, step48663⟩, step48664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48665 : Forces 14 118 12 [1,7,0,6,0,9,0,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step48666 : Forces 14 118 12 [1,7,11,6,0,9,0,10,4,0,0,2,3] [] Required := by
  refine priced 10000 [(357,p 0x36d9aa48d520a9273131ca40c51862883142),(119,p 0x36d9aa48d520a92731118a40c51852882942),(1191,p 0x6d5294914a4131ce61a2948),(238,p 0xd94a50739c294a)] ?_
  decide +kernel

theorem step48667 : Forces 14 118 12 [1,7,0,6,11,9,0,10,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86772 : Forces 14 118 13 [1,7,0,6,0,9,11,10,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86773 : Forces 14 118 13 [1,7,12,6,0,9,11,10,4,0,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step86774 : Forces 14 118 13 [1,7,0,6,12,9,11,10,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step86775 : Forces 14 118 13 [1,7,0,6,0,9,11,10,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step86776 : Forces 14 118 13 [1,7,0,6,0,9,11,10,4,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step48668 : Forces 14 118 12 [1,7,0,6,0,9,11,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86773⟩, True.intro⟩, step86774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86775⟩, step86776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48669 : Forces 14 118 12 [1,7,0,6,0,9,0,10,4,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48670 : Forces 14 118 12 [1,7,0,6,0,9,0,10,4,0,11,2,3] [] Required := by
  refine priced 10002 [(455,p 0x1b35491aa41524e622394834518828c2),(454,p 0x1b354914a41324e61e31482c418820c2),(2273,p 0xe738529418c6)] ?_
  decide +kernel

theorem step26316 : Forces 14 118 11 [1,7,0,6,0,9,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48666⟩, True.intro⟩, step48667⟩, True.intro⟩, step48668⟩, True.intro⟩, True.intro⟩, step48669⟩, step48670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26317 : Forces 14 118 11 [1,7,0,6,0,9,0,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step26318 : Forces 14 118 11 [1,7,0,6,0,9,0,0,4,0,10,2,3] [] Required := by
  refine priced 9999 [(230,p 0x366a9265524e622394834518828c2),(575,p 0x366a9255324e61e394834518828c2),(229,p 0x366a9255324e61e31482c418820c2),(345,p 0x98e738529418c6),(1150,p 0x2239ce)] ?_
  decide +kernel

theorem step13641 : Forces 14 118 10 [1,7,0,6,0,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26313⟩, True.intro⟩, step26314⟩, True.intro⟩, step26315⟩, step26316⟩, True.intro⟩, step26317⟩, step26318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26319 : Forces 14 118 11 [1,7,0,6,0,0,9,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26320 : Forces 14 118 11 [1,7,10,6,0,0,9,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf18a40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step26321 : Forces 14 118 11 [1,7,0,6,10,0,9,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(233,p 0x6db35492e520e4c9314398834518828c2),(348,p 0x6db35492e520e4c8314398834518828c2),(349,p 0x6db35492a4a0e4c831439882c518828c2),(233,p 0x36a94a49325071e318a24318818c2),(116,p 0x356b12840631818c6)] ?_
  decide +kernel

theorem step48671 : Forces 14 118 12 [1,7,0,6,0,10,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step48672 : Forces 14 118 12 [1,7,11,6,0,10,9,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step48673 : Forces 14 118 12 [1,7,0,6,11,10,9,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86777 : Forces 14 118 13 [1,7,0,6,0,10,9,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86778 : Forces 14 118 13 [1,7,12,6,0,10,9,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step86779 : Forces 14 118 13 [1,7,0,6,12,10,9,11,4,0,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step86780 : Forces 14 118 13 [1,7,0,6,0,10,9,11,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step132844 : Forces 14 118 14 [1,7,0,6,0,10,9,11,4,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step132845 : Forces 14 118 14 [1,7,13,6,0,10,9,11,4,0,12,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step132846 : Forces 14 118 14 [1,7,0,6,13,10,9,11,4,0,12,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step132847 : Forces 14 118 14 [1,7,0,6,0,10,9,11,4,13,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step86781 : Forces 14 118 13 [1,7,0,6,0,10,9,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step132844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132845⟩, True.intro⟩, step132846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48674 : Forces 14 118 12 [1,7,0,6,0,10,9,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86778⟩, True.intro⟩, step86779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86780⟩, step86781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48675 : Forces 14 118 12 [1,7,0,6,0,10,9,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e250622394834518828c2),(257,p 0x366ad435692a520e25061e31482c418820c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step86782 : Forces 14 118 13 [1,7,0,6,0,10,9,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step86783 : Forces 14 118 13 [1,7,12,6,0,10,9,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step86784 : Forces 14 118 13 [1,7,0,6,12,10,9,0,4,0,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86785 : Forces 14 118 13 [1,7,0,6,0,10,9,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86786 : Forces 14 118 13 [1,7,0,6,0,10,9,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48676 : Forces 14 118 12 [1,7,0,6,0,10,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86783⟩, True.intro⟩, step86784⟩, True.intro⟩, True.intro⟩, step86785⟩, True.intro⟩, step86786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26322 : Forces 14 118 11 [1,7,0,6,0,10,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48672⟩, True.intro⟩, step48673⟩, True.intro⟩, True.intro⟩, step48674⟩, True.intro⟩, step48675⟩, step48676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48677 : Forces 14 118 12 [1,7,0,6,0,0,9,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step48678 : Forces 14 118 12 [1,7,11,6,0,0,9,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step48679 : Forces 14 118 12 [1,7,0,6,11,0,9,10,4,0,0,2,3] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48b520528e4c931439882c518828c2),(1,p 0x6d529491e318a24318818c2)] ?_
  decide +kernel

theorem step86787 : Forces 14 118 13 [1,7,0,6,0,11,9,10,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86788 : Forces 14 118 13 [1,7,12,6,0,11,9,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step86789 : Forces 14 118 13 [1,7,0,6,12,11,9,10,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step86790 : Forces 14 118 13 [1,7,0,6,0,11,9,10,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step86791 : Forces 14 118 13 [1,7,0,6,0,11,9,10,4,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step48680 : Forces 14 118 12 [1,7,0,6,0,11,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86788⟩, True.intro⟩, step86789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86790⟩, step86791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48681 : Forces 14 118 12 [1,7,0,6,0,0,9,10,4,11,0,2,3] [] Required := by
  refine priced 10001 [(417,p 0x1b356a1ab48c5a09a2414834518828c2),(416,p 0xd9ab50c5a499e39482c418820c2),(417,p 0x6cc5a889a31482c418820c2)] ?_
  decide +kernel

theorem step48682 : Forces 14 118 12 [1,7,0,6,0,0,9,10,4,0,11,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b354918a40a51c9a239482c518828c2),(454,p 0x1b354914a40a51c99e31482c418820c2),(2727,p 0x34529418c6)] ?_
  decide +kernel

theorem step26323 : Forces 14 118 11 [1,7,0,6,0,0,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48678⟩, True.intro⟩, step48679⟩, step48680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48681⟩, step48682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26324 : Forces 14 118 11 [1,7,0,6,0,0,9,0,4,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step26325 : Forces 14 118 11 [1,7,0,6,0,0,9,0,4,0,10,2,3] [] Required := by
  refine priced 10002 [(213,p 0x366a925ca41c9a2394834518828c2),(638,p 0x366a9254941c99e39482c518828c2),(213,p 0x366a9254941c99e31482c418820c2),(638,p 0x4a1034529418c6),(638,p 0x8420318c)] ?_
  decide +kernel

theorem step13642 : Forces 14 118 10 [1,7,0,6,0,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26320⟩, True.intro⟩, step26321⟩, step26322⟩, True.intro⟩, step26323⟩, True.intro⟩, step26324⟩, step26325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26326 : Forces 14 118 11 [1,7,0,6,0,0,0,9,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step26327 : Forces 14 118 11 [1,7,10,6,0,0,0,9,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step26328 : Forces 14 118 11 [1,7,0,6,10,0,0,9,4,0,0,2,3] [] Required := by
  refine priced 40 [(1,p 0x6db35491aa4154c9314418834618830c2),(2,p 0x6db354918a4154c9314398834518828c2),(1,p 0x1b54a52499e318a24318818c2),(1,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step48683 : Forces 14 118 12 [1,7,0,6,0,10,0,9,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step48684 : Forces 14 118 12 [1,7,11,6,0,10,0,9,4,0,0,2,3] [] Required := by
  refine priced 10000 [(357,p 0x36d9aa48d520a9273131ca40c51862883142),(119,p 0x36d9aa48d520a92731118a40c51852882942),(1191,p 0x6d5294914a4131ce61a2948),(238,p 0xd94a50739c294a)] ?_
  decide +kernel

theorem step48685 : Forces 14 118 12 [1,7,0,6,11,10,0,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86792 : Forces 14 118 13 [1,7,0,6,0,10,11,9,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86793 : Forces 14 118 13 [1,7,12,6,0,10,11,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step86794 : Forces 14 118 13 [1,7,0,6,12,10,11,9,4,0,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step86795 : Forces 14 118 13 [1,7,0,6,0,10,11,9,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step173712 : Forces 14 118 16 [1,7,0,6,0,10,11,9,4,0,12,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173713 : Forces 14 118 16 [1,7,15,6,0,10,11,9,4,0,12,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step173714 : Forces 14 118 16 [1,7,0,6,15,10,11,9,4,0,12,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step173715 : Forces 14 118 16 [1,7,0,6,0,10,11,9,4,15,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step160650 : Forces 14 118 15 [1,7,0,6,0,10,11,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step173712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173713⟩, True.intro⟩, step173714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132848 : Forces 14 118 14 [1,7,0,6,0,10,11,9,4,0,12,2,3] [] Required := by
  refine advance 10 12 ?_ step160650
  decide +kernel

theorem step86796 : Forces 14 118 13 [1,7,0,6,0,10,11,9,4,0,12,2,3] [] Required := by
  refine advance 7 9 ?_ step132848
  decide +kernel

theorem step48686 : Forces 14 118 12 [1,7,0,6,0,10,11,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86793⟩, True.intro⟩, step86794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86795⟩, step86796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48687 : Forces 14 118 12 [1,7,0,6,0,10,0,9,4,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48688 : Forces 14 118 12 [1,7,0,6,0,10,0,9,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step26329 : Forces 14 118 11 [1,7,0,6,0,10,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48684⟩, True.intro⟩, step48685⟩, True.intro⟩, step48686⟩, True.intro⟩, True.intro⟩, step48687⟩, step48688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48689 : Forces 14 118 12 [1,7,0,6,0,0,10,9,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step48690 : Forces 14 118 12 [1,7,11,6,0,0,10,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step48691 : Forces 14 118 12 [1,7,0,6,11,0,10,9,4,0,0,2,3] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48b520528e4c931439882c518828c2),(1,p 0x6d529491e318a24318818c2)] ?_
  decide +kernel

theorem step86797 : Forces 14 118 13 [1,7,0,6,0,11,10,9,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86798 : Forces 14 118 13 [1,7,12,6,0,11,10,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step86799 : Forces 14 118 13 [1,7,0,6,12,11,10,9,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step86800 : Forces 14 118 13 [1,7,0,6,0,11,10,9,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step173716 : Forces 14 118 16 [1,7,0,6,0,11,10,9,4,0,12,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173717 : Forces 14 118 16 [1,7,15,6,0,11,10,9,4,0,12,2,3] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step173718 : Forces 14 118 16 [1,7,0,6,15,11,10,9,4,0,12,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step173719 : Forces 14 118 16 [1,7,0,6,0,11,10,9,4,15,12,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step160651 : Forces 14 118 15 [1,7,0,6,0,11,10,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step173716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173717⟩, True.intro⟩, step173718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132849 : Forces 14 118 14 [1,7,0,6,0,11,10,9,4,0,12,2,3] [] Required := by
  refine advance 10 12 ?_ step160651
  decide +kernel

theorem step86801 : Forces 14 118 13 [1,7,0,6,0,11,10,9,4,0,12,2,3] [] Required := by
  refine advance 7 9 ?_ step132849
  decide +kernel

theorem step48692 : Forces 14 118 12 [1,7,0,6,0,11,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86798⟩, True.intro⟩, step86799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86800⟩, step86801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48693 : Forces 14 118 12 [1,7,0,6,0,0,10,9,4,11,0,2,3] [] Required := by
  refine priced 10004 [(488,p 0x366ad435691ab40b59caa6414834518828c2),(732,p 0x6cc5a889a294824418820c2),(731,p 0x34529418c6)] ?_
  decide +kernel

theorem step48694 : Forces 14 118 12 [1,7,0,6,0,0,10,9,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step26330 : Forces 14 118 11 [1,7,0,6,0,0,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48690⟩, True.intro⟩, step48691⟩, step48692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48693⟩, step48694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26331 : Forces 14 118 11 [1,7,0,6,0,0,0,9,4,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x6cd5a86ad231682aaa2394834518828c2)] ?_
  decide +kernel

theorem step26332 : Forces 14 118 11 [1,7,0,6,0,0,0,9,4,0,10,2,3] [] Required := by
  refine priced 9998 [(417,p 0x366a9231482a9a239482c518828c2),(416,p 0x366a9231482a99e31482c518828c2),(2500,p 0xf34529418c6)] ?_
  decide +kernel

theorem step13643 : Forces 14 118 10 [1,7,0,6,0,0,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26327⟩, True.intro⟩, step26328⟩, step26329⟩, step26330⟩, True.intro⟩, True.intro⟩, step26331⟩, step26332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13644 : Forces 14 118 10 [1,7,0,6,0,0,0,0,4,9,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0xd9ab50d5a4baaaa2394834518828c2),(513,p 0xd9ab50d5a4baa9a2394834518828c2),(257,p 0xd9ab50d5a4aaa99e31482c418820c2)] ?_
  decide +kernel

theorem step13645 : Forces 14 118 10 [1,7,0,6,0,0,0,0,4,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524aa699e39482c518828c2),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step6455 : Forces 14 118 9 [1,7,0,6,0,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step13638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13639⟩, True.intro⟩, step13640⟩, step13641⟩, step13642⟩, step13643⟩, True.intro⟩, step13644⟩, step13645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2868 : Forces 14 118 8 [1,7,0,6,0,0,0,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6455
  decide +kernel

theorem step2869 : Forces 14 118 8 [1,0,7,6,0,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6cd524baa9a2394818a3162882),(288,p 0x1b6ca524aa689e314814a3122082),(385,p 0xdb6529255344f18a4122082),(288,p 0xdaa52924d13cd14a4122082),(96,p 0xd94a51344f18a50e1882)] ?_
  decide +kernel

theorem step2870 : Forces 14 118 8 [1,0,0,6,7,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6cd524daa992628831079a3082),(233,p 0x1b6cd524baa99062883106962882),(407,p 0x1b6cd524baa99062873106962882),(73,p 0x1b6cd524aa689062873106962882),(160,p 0x1b6cb524aa689062873105962882),(73,p 0x1b6cb524aa688e62873105962882),(102,p 0xd94a51344631848a1082),(58,p 0x6ad645118c60a1082),(102,p 0x6ad644f18c60a1082)] ?_
  decide +kernel

theorem step6456 : Forces 14 118 9 [1,0,0,6,0,7,0,0,4,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step26333 : Forces 14 118 11 [1,8,0,6,0,7,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26334 : Forces 14 118 11 [1,8,10,6,0,7,0,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(741,p 0x6db35492aa92730f18a40c51852882942),(370,p 0xdaa52925531ce61a2948),(741,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step26335 : Forces 14 118 11 [1,8,0,6,10,7,0,0,4,0,0,2,3] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step26336 : Forces 14 118 11 [1,8,0,6,0,7,10,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(159,p 0x6db354936520e29062649483c618830c2),(53,p 0x6db35492e520e250622394834518828c2),(53,p 0x6db35492a4a0e250622394834518828c2),(663,p 0x6db35492a4a0e25061e39482c418820c2),(372,p 0x6d52949264a0e21061a314824418820c2)] ?_
  decide +kernel

theorem step26337 : Forces 14 118 11 [1,8,0,6,0,7,0,10,4,0,0,2,3] [] Required := by
  refine priced 9999 [(113,p 0x6db35491aa41528e62649483c618830c2),(215,p 0x6db35491aa41524e626414834618830c2),(646,p 0x6db314914a41324e61e31482c418820c2),(226,p 0x36a94a49320e61a314824418820c2),(72,p 0x356b0e738529418c6)] ?_
  decide +kernel

theorem step26338 : Forces 14 118 11 [1,8,0,6,0,7,0,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step26339 : Forces 14 118 11 [1,8,0,6,0,7,0,0,4,0,10,2,3] [] Required := by
  refine priced 9999 [(230,p 0x366a9265524e622394834518828c2),(575,p 0x366a9255324e61e394834518828c2),(229,p 0x366a9255324e61e31482c418820c2),(345,p 0x98e738529418c6),(1150,p 0x2239ce)] ?_
  decide +kernel

theorem step13646 : Forces 14 118 10 [1,8,0,6,0,7,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26334⟩, True.intro⟩, step26335⟩, True.intro⟩, step26336⟩, step26337⟩, True.intro⟩, step26338⟩, step26339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6457 : Forces 14 118 9 [1,8,0,6,0,7,0,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13646
  decide +kernel

theorem step6458 : Forces 14 118 9 [1,0,8,6,0,7,0,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(476,p 0xdb66a925d524e622394818a3162882),(476,p 0xdb6629255324e61e314818a3122082),(477,p 0x6d5294926890730d14a4122082)] ?_
  decide +kernel

theorem step6459 : Forces 14 118 9 [1,0,0,6,8,7,0,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(76,p 0xdb66a9265524e612728739069a3082),(382,p 0xdb66a925d524e61272873906962882),(76,p 0xdb66a9255324e60e72873906962882),(229,p 0x6db35492a99273073945922082),(153,p 0x6db31492a99273073945922082),(382,p 0x36a94a4934c739848e1882),(76,p 0x36a94a4933c739848e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step6460 : Forces 14 118 9 [1,0,0,6,0,7,8,0,4,0,0,2,3] [] Required := by
  refine priced 10003 [(92,p 0xdb66a9264a41c520c4c929079a3082),(122,p 0xdb66a9254941c4a0c3c72906922082),(612,p 0xdb6629254941c4a0c3c72906922082),(122,p 0xdb6629254941c4a0c3c72904922082),(367,p 0xdb2529254941c4a0c3c62904922082),(61,p 0x6ad621080a1082)] ?_
  decide +kernel

theorem step6461 : Forces 14 118 9 [1,0,0,6,0,7,0,8,4,0,0,2,3] [] Required := by
  refine priced 9999 [(235,p 0xdb66a9235482a51cc4c929079a3082),(441,p 0xdb6629229482649cc3c62906922082),(442,p 0xdb65a9229482649cc3c62905922082),(29,p 0x6d729492641cc3462904922082),(147,p 0x356b0e738529438a1082)] ?_
  decide +kernel

theorem step6462 : Forces 14 118 9 [1,0,0,6,0,7,0,0,4,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0x6cd5a8aa641cc3c62904922082)] ?_
  decide +kernel

theorem step6463 : Forces 14 118 9 [1,0,0,6,0,7,0,0,4,0,8,2,3] [] Required := by
  refine priced 10001 [(235,p 0x6cd524daa49cc4c829079a3082),(236,p 0x6cd524aa649cc4472906922082),(353,p 0x6cc524aa649cc3c62906922082),(235,p 0x6cc524aa649cc3c62905922082),(59,p 0x54a5249a241cc3462904922082),(235,p 0x133c739838a1082),(941,p 0xa1082)] ?_
  decide +kernel

theorem step2871 : Forces 14 118 8 [1,0,0,6,0,7,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step6456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6457⟩, step6458⟩, True.intro⟩, step6459⟩, True.intro⟩, step6460⟩, step6461⟩, True.intro⟩, step6462⟩, step6463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2872 : Forces 14 118 8 [1,0,0,6,0,0,7,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(476,p 0x1b6cd524b9483934472906962882),(476,p 0x1b6cc524a9283933c72905922082),(477,p 0x1b54a524992838f34529048e1882)] ?_
  decide +kernel

theorem step2873 : Forces 14 118 8 [1,0,0,6,0,0,0,7,4,0,0,2,3] [] Required := by
  refine priced 10000 [(310,p 0x1b6cd5246a905534c82906962882),(310,p 0x1b6cd5246a905534472906962882),(233,p 0x1b64a52452904d13462904922082),(387,p 0xdaa52924d13462904922082),(78,p 0x1ab58f34529438a1082)] ?_
  decide +kernel

theorem step2874 : Forces 14 118 8 [1,0,0,6,0,0,0,0,4,7,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b5554c72906962882),(578,p 0x1b356a1ab4975534472906962882),(144,p 0x1b356a1ab4975534462906962882),(116,p 0x1b356a1ab4954d13c52904922082),(29,p 0x133c731838e1882),(433,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step2875 : Forces 14 118 8 [1,0,0,6,0,0,0,0,4,0,7,2,3] [] Required := by
  refine priced 10003 [(263,p 0xd9aa4994d34c72906962882),(790,p 0xd9aa4954d33c62905922082),(1579,p 0x44f34529438a1082)] ?_
  decide +kernel

theorem step1433 : Forces 14 118 7 [1,0,0,6,0,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step2867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2868⟩, step2869⟩, True.intro⟩, step2870⟩, step2871⟩, step2872⟩, step2873⟩, True.intro⟩, step2874⟩, step2875⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
