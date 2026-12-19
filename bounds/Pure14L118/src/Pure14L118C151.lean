import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13655 : Forces 14 118 10 [1,7,0,0,0,6,0,0,4,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step26354 : Forces 14 118 11 [1,7,9,0,0,6,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step48713 : Forces 14 118 12 [1,7,9,10,0,6,0,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step48714 : Forces 14 118 12 [1,7,9,10,11,6,0,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step48715 : Forces 14 118 12 [1,7,9,10,0,6,11,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step48716 : Forces 14 118 12 [1,7,9,10,0,6,0,11,4,0,0,2,3] [] Required := by
  refine priced 10001 [(385,p 0x36d9aa48d520a9473131ca40c51862883142),(384,p 0xdb6629229482649cc3c62902946),(385,p 0x36a94a4931ce61a2948),(384,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step48717 : Forces 14 118 12 [1,7,9,10,0,6,0,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692ea9273111ca40c51852882942),(257,p 0xd9ab50d5a4aaa49cc3c62902946),(256,p 0x2239ce)] ?_
  decide +kernel

theorem step48718 : Forces 14 118 12 [1,7,9,10,0,6,0,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26355 : Forces 14 118 11 [1,7,9,10,0,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48714⟩, True.intro⟩, step48715⟩, step48716⟩, True.intro⟩, step48717⟩, step48718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26356 : Forces 14 118 11 [1,7,9,0,10,6,0,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step26357 : Forces 14 118 11 [1,7,9,0,0,6,10,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step26358 : Forces 14 118 11 [1,7,9,0,0,6,0,10,4,0,0,2,3] [] Required := by
  refine priced 10004 [(538,p 0x6db35491aa41528e62678c41862083102),(107,p 0x6d5294914a4131ce61a58841842082102),(108,p 0x36a94a4931ce61a58841842082102),(860,p 0xdaa52924473986922106),(107,p 0x36a94a48739c5922106)] ?_
  decide +kernel

theorem step26359 : Forces 14 118 11 [1,7,9,0,0,6,0,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(167,p 0x6cd5a86ad26d528e62678c41862083102),(500,p 0x6cd5a86ad25d524e62278c41852082902),(333,p 0x6cd5a86ad255524e61e68a41842082102)] ?_
  decide +kernel

theorem step26360 : Forces 14 118 11 [1,7,9,0,0,6,0,0,4,0,10,2,3] [] Required := by
  refine priced 33 [(3,p 0x366a9255324e61e68c41842082102),(2,p 0x14a5134473986922106),(2,p 0x52944cf1ce61a2108),(2,p 0x14a5111ce71a2108)] ?_
  decide +kernel

theorem step13656 : Forces 14 118 10 [1,7,9,0,0,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26355⟩, step26356⟩, True.intro⟩, step26357⟩, step26358⟩, True.intro⟩, step26359⟩, step26360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26361 : Forces 14 118 11 [1,7,0,9,0,6,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step48719 : Forces 14 118 12 [1,7,10,9,0,6,0,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step48720 : Forces 14 118 12 [1,7,10,9,11,6,0,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48721 : Forces 14 118 12 [1,7,10,9,0,6,11,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step86808 : Forces 14 118 13 [1,7,10,9,0,6,0,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step86809 : Forces 14 118 13 [1,7,10,9,12,6,0,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step86810 : Forces 14 118 13 [1,7,10,9,0,6,12,11,4,0,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step86811 : Forces 14 118 13 [1,7,10,9,0,6,0,11,4,12,0,2,3] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step86812 : Forces 14 118 13 [1,7,10,9,0,6,0,11,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48722 : Forces 14 118 12 [1,7,10,9,0,6,0,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86809⟩, True.intro⟩, step86810⟩, True.intro⟩, True.intro⟩, step86811⟩, step86812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48723 : Forces 14 118 12 [1,7,10,9,0,6,0,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692ea9273111ca40c51852882942),(257,p 0xd9ab50d5a4aaa49cc3c62902946),(256,p 0x2239ce)] ?_
  decide +kernel

theorem step48724 : Forces 14 118 12 [1,7,10,9,0,6,0,0,4,0,11,2,3] [] Required := by
  refine priced 10000 [(769,p 0x6cd524aa649cc3c62902946),(769,p 0x2a52924cf1ce61a2948),(770,p 0x52944cf1ce61a2948),(769,p 0x14a5133c7398294a)] ?_
  decide +kernel

theorem step26362 : Forces 14 118 11 [1,7,10,9,0,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48720⟩, True.intro⟩, step48721⟩, step48722⟩, True.intro⟩, step48723⟩, step48724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26363 : Forces 14 118 11 [1,7,0,9,10,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step48725 : Forces 14 118 12 [1,7,0,9,0,6,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step86813 : Forces 14 118 13 [1,7,11,9,0,6,10,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step86814 : Forces 14 118 13 [1,7,11,9,12,6,10,0,4,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step86815 : Forces 14 118 13 [1,7,11,9,0,6,10,12,4,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step86816 : Forces 14 118 13 [1,7,11,9,0,6,10,0,4,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step86817 : Forces 14 118 13 [1,7,11,9,0,6,10,0,4,0,12,2,3] [] Required := by
  refine priced 10000 [(192,p 0xd9aa495250712830f1ca40c51852882942),(577,p 0x366a9254941c4a0c3c62902946),(1539,p 0xa94a49321071a2948)] ?_
  decide +kernel

theorem step48726 : Forces 14 118 12 [1,7,11,9,0,6,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86814⟩, True.intro⟩, True.intro⟩, step86815⟩, True.intro⟩, step86816⟩, step86817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48727 : Forces 14 118 12 [1,7,0,9,11,6,10,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86818 : Forces 14 118 13 [1,7,0,9,0,6,10,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86819 : Forces 14 118 13 [1,7,12,9,0,6,10,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step86820 : Forces 14 118 13 [1,7,0,9,12,6,10,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step86821 : Forces 14 118 13 [1,7,0,9,0,6,10,11,4,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step132855 : Forces 14 118 14 [1,7,0,9,0,6,10,11,4,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step132856 : Forces 14 118 14 [1,7,13,9,0,6,10,11,4,0,12,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step132857 : Forces 14 118 14 [1,7,0,9,13,6,10,11,4,0,12,2,3] [] Required := by
  refine priced 9998 [(833,p 0xd9aa48b520528e34518828c2),(417,p 0x2a529224318818c2)] ?_
  decide +kernel

theorem step132858 : Forces 14 118 14 [1,7,0,9,0,6,10,11,4,13,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step86822 : Forces 14 118 13 [1,7,0,9,0,6,10,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step132855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132856⟩, True.intro⟩, step132857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48728 : Forces 14 118 12 [1,7,0,9,0,6,10,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86819⟩, True.intro⟩, step86820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86821⟩, step86822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48729 : Forces 14 118 12 [1,7,0,9,0,6,10,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e250622394834518828c2),(257,p 0x366ad435692a520e25061e31482c418820c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step48730 : Forces 14 118 12 [1,7,0,9,0,6,10,0,4,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step26364 : Forces 14 118 11 [1,7,0,9,0,6,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48726⟩, True.intro⟩, step48727⟩, True.intro⟩, True.intro⟩, step48728⟩, True.intro⟩, step48729⟩, step48730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48731 : Forces 14 118 12 [1,7,0,9,0,6,0,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step86823 : Forces 14 118 13 [1,7,11,9,0,6,0,10,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step86824 : Forces 14 118 13 [1,7,11,9,12,6,0,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step86825 : Forces 14 118 13 [1,7,11,9,0,6,12,10,4,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step86826 : Forces 14 118 13 [1,7,11,9,0,6,0,10,4,12,0,2,3] [] Required := by
  refine priced 5002 [(278,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(185,p 0x366ad435692a49cc3c62902946),(185,p 0x39ce)] ?_
  decide +kernel

theorem step86827 : Forces 14 118 13 [1,7,11,9,0,6,0,10,4,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step48732 : Forces 14 118 12 [1,7,11,9,0,6,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86824⟩, True.intro⟩, step86825⟩, True.intro⟩, True.intro⟩, step86826⟩, step86827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48733 : Forces 14 118 12 [1,7,0,9,11,6,0,10,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86828 : Forces 14 118 13 [1,7,0,9,0,6,11,10,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86829 : Forces 14 118 13 [1,7,12,9,0,6,11,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step86830 : Forces 14 118 13 [1,7,0,9,12,6,11,10,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step86831 : Forces 14 118 13 [1,7,0,9,0,6,11,10,4,12,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step86832 : Forces 14 118 13 [1,7,0,9,0,6,11,10,4,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step48734 : Forces 14 118 12 [1,7,0,9,0,6,11,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86829⟩, True.intro⟩, step86830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86831⟩, step86832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48735 : Forces 14 118 12 [1,7,0,9,0,6,0,10,4,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48736 : Forces 14 118 12 [1,7,0,9,0,6,0,10,4,0,11,2,3] [] Required := by
  refine priced 10001 [(313,p 0x1b35491aa41528e626394834618830c2),(624,p 0x1b354914a41324e61e31482c418820c2),(1875,p 0xe738529418c6)] ?_
  decide +kernel

theorem step26365 : Forces 14 118 11 [1,7,0,9,0,6,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48732⟩, True.intro⟩, step48733⟩, True.intro⟩, step48734⟩, True.intro⟩, True.intro⟩, step48735⟩, step48736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26366 : Forces 14 118 11 [1,7,0,9,0,6,0,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step48737 : Forces 14 118 12 [1,7,0,9,0,6,0,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step48738 : Forces 14 118 12 [1,7,11,9,0,6,0,0,4,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x6cd524aa649cc3c62902946),(769,p 0x2a52924cf1ce61a2948),(770,p 0x52944cf1ce61a2948),(769,p 0x14a5133c7398294a)] ?_
  decide +kernel

theorem step48739 : Forces 14 118 12 [1,7,0,9,11,6,0,0,4,0,10,2,3] [] Required := by
  refine priced 10002 [(455,p 0x1b354936a92730939439c834618830c2),(454,p 0x1b35492a992730839439c834518828c2),(455,p 0x2239ce),(454,p 0x39ce)] ?_
  decide +kernel

theorem step48740 : Forces 14 118 12 [1,7,0,9,0,6,11,0,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step48741 : Forces 14 118 12 [1,7,0,9,0,6,0,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48742 : Forces 14 118 12 [1,7,0,9,0,6,0,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26367 : Forces 14 118 11 [1,7,0,9,0,6,0,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48738⟩, True.intro⟩, step48739⟩, True.intro⟩, step48740⟩, step48741⟩, True.intro⟩, step48742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13657 : Forces 14 118 10 [1,7,0,9,0,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26362⟩, True.intro⟩, step26363⟩, True.intro⟩, step26364⟩, step26365⟩, True.intro⟩, step26366⟩, step26367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13658 : Forces 14 118 10 [1,7,0,0,9,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 10004 [(435,p 0xdb66a9265524e612728f34518828c2),(435,p 0xdb66a9255324e612728f34518828c2),(434,p 0x6d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step26368 : Forces 14 118 11 [1,7,0,0,0,6,9,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step48743 : Forces 14 118 12 [1,7,10,0,0,6,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step86833 : Forces 14 118 13 [1,7,10,11,0,6,9,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step86834 : Forces 14 118 13 [1,7,10,11,12,6,9,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step86835 : Forces 14 118 13 [1,7,10,11,0,6,9,12,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step86836 : Forces 14 118 13 [1,7,10,11,0,6,9,0,4,12,0,2,3] [] Required := by
  refine priced 10001 [(769,p 0x1b356a1ab49529071283111ca40a51852882942),(385,p 0x6cd5a862d254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step86837 : Forces 14 118 13 [1,7,10,11,0,6,9,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48744 : Forces 14 118 12 [1,7,10,11,0,6,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86834⟩, True.intro⟩, True.intro⟩, step86835⟩, True.intro⟩, step86836⟩, step86837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48745 : Forces 14 118 12 [1,7,10,0,11,6,9,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48746 : Forces 14 118 12 [1,7,10,0,0,6,9,11,4,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step48747 : Forces 14 118 12 [1,7,10,0,0,6,9,0,4,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step48748 : Forces 14 118 12 [1,7,10,0,0,6,9,0,4,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0xa94a4894206922106)] ?_
  decide +kernel

theorem step26369 : Forces 14 118 11 [1,7,10,0,0,6,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48744⟩, step48745⟩, True.intro⟩, True.intro⟩, step48746⟩, True.intro⟩, step48747⟩, step48748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48749 : Forces 14 118 12 [1,7,0,10,0,6,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step86838 : Forces 14 118 13 [1,7,11,10,0,6,9,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step86839 : Forces 14 118 13 [1,7,11,10,12,6,9,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step86840 : Forces 14 118 13 [1,7,11,10,0,6,9,12,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step86841 : Forces 14 118 13 [1,7,11,10,0,6,9,0,4,12,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab49529071283111ca40e51852882942),(833,p 0x6cd5a86ad254a41c4a0c4472902946)] ?_
  decide +kernel

theorem step86842 : Forces 14 118 13 [1,7,11,10,0,6,9,0,4,0,12,2,3] [] Required := by
  refine priced 10000 [(192,p 0xd9aa495250712830f1ca40c51852882942),(577,p 0x366a9254941c4a0c3c62902946),(1539,p 0xa94a49321071a2948)] ?_
  decide +kernel

theorem step48750 : Forces 14 118 12 [1,7,11,10,0,6,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86839⟩, True.intro⟩, True.intro⟩, step86840⟩, True.intro⟩, step86841⟩, step86842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48751 : Forces 14 118 12 [1,7,0,10,11,6,9,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step48752 : Forces 14 118 12 [1,7,0,10,0,6,9,11,4,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step48753 : Forces 14 118 12 [1,7,0,10,0,6,9,0,4,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step48754 : Forces 14 118 12 [1,7,0,10,0,6,9,0,4,0,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step26370 : Forces 14 118 11 [1,7,0,10,0,6,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48750⟩, True.intro⟩, step48751⟩, True.intro⟩, True.intro⟩, step48752⟩, True.intro⟩, step48753⟩, step48754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26371 : Forces 14 118 11 [1,7,0,0,10,6,9,0,4,0,0,2,3] [] Required := by
  refine priced 10004 [(690,p 0x6db35492a520e250612828f34518828c2),(230,p 0x6db35492a4a0e250610828f2c418820c2),(229,p 0x1b54a52499083891c318818c2),(230,p 0x6d529491284091c318818c2),(115,p 0x36529421081218c6)] ?_
  decide +kernel

theorem step26372 : Forces 14 118 11 [1,7,0,0,0,6,9,10,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40a51c528c4cf34518828c2),(1111,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step26373 : Forces 14 118 11 [1,7,0,0,0,6,9,0,4,10,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step26374 : Forces 14 118 11 [1,7,0,0,0,6,9,0,4,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step13659 : Forces 14 118 10 [1,7,0,0,0,6,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26369⟩, step26370⟩, step26371⟩, True.intro⟩, True.intro⟩, step26372⟩, True.intro⟩, step26373⟩, step26374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26375 : Forces 14 118 11 [1,7,0,0,0,6,0,9,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step26376 : Forces 14 118 11 [1,7,10,0,0,6,0,9,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa41528e62678c41862083102),(1111,p 0xdaa52924473986922106)] ?_
  decide +kernel

theorem step48755 : Forces 14 118 12 [1,7,0,10,0,6,0,9,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step86843 : Forces 14 118 13 [1,7,11,10,0,6,0,9,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step86844 : Forces 14 118 13 [1,7,11,10,12,6,0,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step86845 : Forces 14 118 13 [1,7,11,10,0,6,12,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step86846 : Forces 14 118 13 [1,7,11,10,0,6,0,9,4,12,0,2,3] [] Required := by
  refine priced 5002 [(278,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(185,p 0x366ad435692a49cc3c62902946),(185,p 0x39ce)] ?_
  decide +kernel

theorem step173720 : Forces 14 118 16 [1,7,11,10,0,6,0,9,4,0,12,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step173721 : Forces 14 118 16 [1,7,11,10,15,6,0,9,4,0,12,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step173722 : Forces 14 118 16 [1,7,11,10,0,6,15,9,4,0,12,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step173723 : Forces 14 118 16 [1,7,11,10,0,6,0,9,4,15,12,2,3] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step160652 : Forces 14 118 15 [1,7,11,10,0,6,0,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step173720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173721⟩, True.intro⟩, step173722⟩, True.intro⟩, True.intro⟩, step173723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132859 : Forces 14 118 14 [1,7,11,10,0,6,0,9,4,0,12,2,3] [] Required := by
  refine advance 10 12 ?_ step160652
  decide +kernel

theorem step86847 : Forces 14 118 13 [1,7,11,10,0,6,0,9,4,0,12,2,3] [] Required := by
  refine advance 7 9 ?_ step132859
  decide +kernel

theorem step48756 : Forces 14 118 12 [1,7,11,10,0,6,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86844⟩, True.intro⟩, step86845⟩, True.intro⟩, True.intro⟩, step86846⟩, step86847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48757 : Forces 14 118 12 [1,7,0,10,11,6,0,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step48758 : Forces 14 118 12 [1,7,0,10,0,6,11,9,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x36d9aa48d520528e294626394834518828c2),(1111,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step48759 : Forces 14 118 12 [1,7,0,10,0,6,0,9,4,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48760 : Forces 14 118 12 [1,7,0,10,0,6,0,9,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step26377 : Forces 14 118 11 [1,7,0,10,0,6,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48756⟩, True.intro⟩, step48757⟩, True.intro⟩, step48758⟩, True.intro⟩, True.intro⟩, step48759⟩, step48760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26378 : Forces 14 118 11 [1,7,0,0,10,6,0,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x6db35491aa41524e612728f34618830c2),(370,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step26379 : Forces 14 118 11 [1,7,0,0,0,6,10,9,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40a51c528c4cf34518828c2),(1111,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step26380 : Forces 14 118 11 [1,7,0,0,0,6,0,9,4,10,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step26381 : Forces 14 118 11 [1,7,0,0,0,6,0,9,4,0,10,2,3] [] Required := by
  refine priced 9999 [(769,p 0x366a9235482a49cc44d2c418820c2),(3077,p 0x739c59218c6),(1539,p 0x59218c6)] ?_
  decide +kernel

theorem step13660 : Forces 14 118 10 [1,7,0,0,0,6,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26376⟩, step26377⟩, step26378⟩, True.intro⟩, step26379⟩, True.intro⟩, True.intro⟩, step26380⟩, step26381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13661 : Forces 14 118 10 [1,7,0,0,0,6,0,0,4,9,0,2,3] [] Required := by
  refine priced 9999 [(345,p 0xd9ab50d5a4caa51cc4cf34618830c2),(345,p 0xd9ab50d5a4aaa49cc44f34418820c2),(344,p 0xd9ab50d5a4aa649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step13662 : Forces 14 118 10 [1,7,0,0,0,6,0,0,4,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524aa649cc3cd2c418820c2),(1,p 0x44739c69218c6),(1,p 0x44739c59218c6)] ?_
  decide +kernel

theorem step6465 : Forces 14 118 9 [1,7,0,0,0,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step13655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13656⟩, step13657⟩, step13658⟩, True.intro⟩, step13659⟩, step13660⟩, True.intro⟩, step13661⟩, step13662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2886 : Forces 14 118 8 [1,7,0,0,0,6,0,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6465
  decide +kernel

theorem step2887 : Forces 14 118 8 [1,0,7,0,0,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 50 [(1,p 0x1b6cd524daa51cc4cf1c831a3082),(1,p 0x1b6cd524baa51cc4cf1c831a3082),(2,p 0x1b6cc524aa649cc3cd1483122082),(2,p 0x1b54a5249a239cc34910830e1882),(2,p 0x1b54a52499e39cc34910830e1882)] ?_
  decide +kernel

theorem step6466 : Forces 14 118 9 [1,0,0,7,0,6,0,0,4,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step26382 : Forces 14 118 11 [1,8,0,7,0,6,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26383 : Forces 14 118 11 [1,8,10,7,0,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(549,p 0x6db35492ea9273111ca40c51852882942),(110,p 0x6db35492a992730f1ca40c51852882942),(110,p 0x1b6cd524aa649cc3c62902946),(110,p 0x1b6cc524aa649cc3462902946),(550,p 0xdaa52924d31ce61a2948)] ?_
  decide +kernel

theorem step26384 : Forces 14 118 11 [1,8,0,7,10,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step26385 : Forces 14 118 11 [1,8,0,7,0,6,10,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(159,p 0x6db354936520e29062649483c618830c2),(53,p 0x6db35492e520e250622394834518828c2),(53,p 0x6db35492a4a0e250622394834518828c2),(663,p 0x6db35492a4a0e25061e39482c418820c2),(372,p 0x6d52949264a0e21061a314824418820c2)] ?_
  decide +kernel

theorem step26386 : Forces 14 118 11 [1,8,0,7,0,6,0,10,4,0,0,2,3] [] Required := by
  refine priced 9999 [(113,p 0x6db35491aa41528e62649483c618830c2),(215,p 0x6db35491aa41524e626414834618830c2),(646,p 0x6db314914a41324e61e31482c418820c2),(226,p 0x36a94a49320e61a314824418820c2),(72,p 0x356b0e738529418c6)] ?_
  decide +kernel

theorem step26387 : Forces 14 118 11 [1,8,0,7,0,6,0,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step26388 : Forces 14 118 11 [1,8,0,7,0,6,0,0,4,0,10,2,3] [] Required := by
  refine priced 10002 [(385,p 0x366a9255324e622394834518828c2),(384,p 0x366a9255324e61e39482c418820c2),(385,p 0x36629255324e61e31482c418820c2),(769,p 0x98e738529418c6)] ?_
  decide +kernel

theorem step13663 : Forces 14 118 10 [1,8,0,7,0,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26383⟩, True.intro⟩, step26384⟩, True.intro⟩, step26385⟩, step26386⟩, True.intro⟩, step26387⟩, step26388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6467 : Forces 14 118 9 [1,8,0,7,0,6,0,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13663
  decide +kernel

theorem step6468 : Forces 14 118 9 [1,0,8,7,0,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(476,p 0xdb66a925d524e622394818a3162882),(476,p 0xdb6629255324e61e314818a3122082),(477,p 0x6d5294926890730d14a4122082)] ?_
  decide +kernel

theorem step6469 : Forces 14 118 9 [1,0,0,7,8,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(76,p 0xdb66a9265524e612728739069a3082),(382,p 0xdb66a925d524e61272873906962882),(76,p 0xdb66a9255324e60e72873906962882),(229,p 0x6db35492a99273073945922082),(153,p 0x6db31492a99273073945922082),(382,p 0x36a94a4934c739848e1882),(76,p 0x36a94a4933c739848e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step6470 : Forces 14 118 9 [1,0,0,7,0,6,8,0,4,0,0,2,3] [] Required := by
  refine priced 10003 [(92,p 0xdb66a9264a41c520c4c929079a3082),(122,p 0xdb66a9254941c4a0c3c72906922082),(612,p 0xdb6629254941c4a0c3c72906922082),(122,p 0xdb6629254941c4a0c3c72904922082),(367,p 0xdb2529254941c4a0c3c62904922082),(61,p 0x6ad621080a1082)] ?_
  decide +kernel

theorem step6471 : Forces 14 118 9 [1,0,0,7,0,6,0,8,4,0,0,2,3] [] Required := by
  refine priced 9999 [(235,p 0xdb66a9235482a51cc4c929079a3082),(441,p 0xdb6629229482649cc3c62906922082),(442,p 0xdb65a9229482649cc3c62905922082),(29,p 0x6d729492641cc3462904922082),(147,p 0x356b0e738529438a1082)] ?_
  decide +kernel

theorem step6472 : Forces 14 118 9 [1,0,0,7,0,6,0,0,4,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0x6cd5a8aa641cc3c62904922082)] ?_
  decide +kernel

theorem step6473 : Forces 14 118 9 [1,0,0,7,0,6,0,0,4,0,8,2,3] [] Required := by
  refine priced 10001 [(235,p 0x6cd524daa49cc4c829079a3082),(236,p 0x6cd524aa649cc4472906922082),(353,p 0x6cc524aa649cc3c62906922082),(235,p 0x6cc524aa649cc3c62905922082),(59,p 0x54a5249a241cc3462904922082),(235,p 0x133c739838a1082),(941,p 0xa1082)] ?_
  decide +kernel

theorem step2888 : Forces 14 118 8 [1,0,0,7,0,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step6466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6467⟩, step6468⟩, True.intro⟩, step6469⟩, True.intro⟩, step6470⟩, step6471⟩, True.intro⟩, step6472⟩, step6473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2889 : Forces 14 118 8 [1,0,0,0,7,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 204 [(7,p 0x1b6cd524daa51cc24e51e69a3082),(3,p 0x1b6cd524baa49cc24e51e69a3082),(3,p 0x1b6cd524aaa49cc24e51e6962882),(3,p 0x1b6cd524aa649cc24e51e6962882),(8,p 0x1b54a52499e39cc1ce51238e1882)] ?_
  decide +kernel

end Pure14L118
