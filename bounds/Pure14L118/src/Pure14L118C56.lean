import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12764 : Forces 14 118 10 [1,5,0,8,0,0,0,0,2,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step12765 : Forces 14 118 10 [1,5,9,8,0,0,0,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(76,p 0xdb66a926554d31ca40c51862883142),(382,p 0xdb66a925d54d31ca40c51852882942),(76,p 0xdb66a925534cf1ca40c51852882942),(229,p 0x36d9aa4954d33c62902946),(153,p 0x36d98a4954d33c62902946),(382,p 0x1b54a5249a679a2948),(76,p 0x6d529492679e314a),(76,p 0x318c)] ?_
  decide +kernel

theorem step12766 : Forces 14 118 10 [1,5,0,8,9,0,0,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(154,p 0xdb66a925d54c9314398834518828c2),(615,p 0xdb66a925d54c8314398834518828c2),(154,p 0xdb66a925534c8314398834518828c2),(154,p 0x1b294a2699e318a24318818c2),(154,p 0x1ab5933c631818c6)] ?_
  decide +kernel

theorem step23945 : Forces 14 118 11 [1,5,0,8,0,9,0,0,2,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step23946 : Forces 14 118 11 [1,5,10,8,0,9,0,0,2,0,0,4,3] [] Required := by
  refine priced 10001 [(417,p 0x6db35492ea9473111ca40c51862883142),(416,p 0x1b6cc524aa649cc3c62903146),(834,p 0x36a94a493447398314a)] ?_
  decide +kernel

theorem step23947 : Forces 14 118 11 [1,5,0,8,10,9,0,0,2,0,0,4,3] [] Required := by
  refine priced 10004 [(93,p 0x6db35492ea94730939449c83c618830c2),(187,p 0x6db35492ea92730939441c834618830c2),(468,p 0x6db35492ea92730839439c834518828c2),(187,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step44714 : Forces 14 118 12 [1,5,0,8,0,9,10,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44715 : Forces 14 118 12 [1,5,11,8,0,9,10,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step44716 : Forces 14 118 12 [1,5,0,8,11,9,10,0,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step83428 : Forces 14 118 13 [1,5,0,8,0,9,10,11,2,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83429 : Forces 14 118 13 [1,5,12,8,0,9,10,11,2,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0xdae529229481a2948)] ?_
  decide +kernel

theorem step83430 : Forces 14 118 13 [1,5,0,8,12,9,10,11,2,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step83431 : Forces 14 118 13 [1,5,0,8,0,9,10,11,2,12,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step83432 : Forces 14 118 13 [1,5,0,8,0,9,10,11,2,0,12,4,3] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step44717 : Forces 14 118 12 [1,5,0,8,0,9,10,11,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step83428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83429⟩, True.intro⟩, step83430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83431⟩, step83432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44718 : Forces 14 118 12 [1,5,0,8,0,9,10,0,2,11,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x366ad435692e520e290622394834618830c2),(232,p 0x366ad435692e520e250622394834518828c2),(233,p 0x366ad435692a520e25061e39482c518828c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step83433 : Forces 14 118 13 [1,5,0,8,0,9,10,0,2,0,11,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83434 : Forces 14 118 13 [1,5,12,8,0,9,10,0,2,0,11,4,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step83435 : Forces 14 118 13 [1,5,0,8,12,9,10,0,2,0,11,4,3] [] Required := by
  refine priced 33 [(2,p 0x6cd524b9483894184a0a34518828c2),(1,p 0x366a9254941c4a0c2c518828c2),(1,p 0x152949264a0e24318818c2)] ?_
  decide +kernel

theorem step131138 : Forces 14 118 14 [1,5,0,8,0,9,10,12,2,0,11,4,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131139 : Forces 14 118 14 [1,5,13,8,0,9,10,12,2,0,11,4,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step131140 : Forces 14 118 14 [1,5,0,8,13,9,10,12,2,0,11,4,3] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step131141 : Forces 14 118 14 [1,5,0,8,0,9,10,12,2,13,11,4,3] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step83436 : Forces 14 118 13 [1,5,0,8,0,9,10,12,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step131138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131139⟩, True.intro⟩, step131140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83437 : Forces 14 118 13 [1,5,0,8,0,9,10,0,2,12,11,4,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44719 : Forces 14 118 12 [1,5,0,8,0,9,10,0,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step83433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83434⟩, True.intro⟩, step83435⟩, True.intro⟩, True.intro⟩, step83436⟩, True.intro⟩, step83437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23948 : Forces 14 118 11 [1,5,0,8,0,9,10,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44715⟩, True.intro⟩, step44716⟩, True.intro⟩, True.intro⟩, step44717⟩, True.intro⟩, step44718⟩, step44719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44720 : Forces 14 118 12 [1,5,0,8,0,9,0,10,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step44721 : Forces 14 118 12 [1,5,11,8,0,9,0,10,2,0,0,4,3] [] Required := by
  refine priced 10000 [(76,p 0x36d9aa48c520a9273131ca40c51862883142),(382,p 0x36d9aa48b520a9273131ca40c51852882942),(76,p 0x36d9aa48a520992730f1ca40c51852882942),(229,p 0xdb66a9229482649cc3c62902946),(153,p 0xdb6629229482649cc3c62902946),(382,p 0x36a94a4931ce61a2948),(76,p 0xdaa52923c7398314a)] ?_
  decide +kernel

theorem step44722 : Forces 14 118 12 [1,5,0,8,11,9,0,10,2,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step44723 : Forces 14 118 12 [1,5,0,8,0,9,11,10,2,0,0,4,3] [] Required := by
  refine priced 10005 [(439,p 0x36d9aa48d5205a8e294626494834618830c2),(614,p 0xdae5a9229481a314824418820c2),(175,p 0x6d529491a294824418820c2),(702,p 0x5ad6)] ?_
  decide +kernel

theorem step44724 : Forces 14 118 12 [1,5,0,8,0,9,0,10,2,11,0,4,3] [] Required := by
  refine priced 10003 [(80,p 0x366ad435691ab41524e626394834618830c2),(16,p 0x366ad4356916b41524e626394834618830c2),(605,p 0x366ad4356916b41524e622394834518828c2),(127,p 0x1b356a18b49324e61e31482c418820c2),(159,p 0x1b316a16b49324e61e294824418820c2),(32,p 0x1ab5931ce61a294824418820c2),(255,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step131142 : Forces 14 118 14 [1,5,0,8,0,9,0,10,2,0,11,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131143 : Forces 14 118 14 [1,5,13,8,0,9,0,10,2,0,11,4,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step131144 : Forces 14 118 14 [1,5,0,8,13,9,0,10,2,0,11,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939439c834618830c2),(370,p 0xa52839ce1c318818c2),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step159758 : Forces 14 118 15 [1,5,0,8,0,9,13,10,2,0,11,4,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159759 : Forces 14 118 15 [1,5,14,8,0,9,13,10,2,0,11,4,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step159760 : Forces 14 118 15 [1,5,0,8,14,9,13,10,2,0,11,4,3] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step159761 : Forces 14 118 15 [1,5,0,8,0,9,13,10,2,14,11,4,3] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step131145 : Forces 14 118 14 [1,5,0,8,0,9,13,10,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step159758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159759⟩, True.intro⟩, step159760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131146 : Forces 14 118 14 [1,5,0,8,0,9,0,10,2,13,11,4,3] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step83438 : Forces 14 118 13 [1,5,0,8,0,9,0,10,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step131142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131143⟩, True.intro⟩, step131144⟩, True.intro⟩, step131145⟩, True.intro⟩, True.intro⟩, step131146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44725 : Forces 14 118 12 [1,5,0,8,0,9,0,10,2,0,11,4,3] [] Required := by
  refine advance 7 9 ?_ step83438
  decide +kernel

theorem step23949 : Forces 14 118 11 [1,5,0,8,0,9,0,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44721⟩, True.intro⟩, step44722⟩, True.intro⟩, step44723⟩, True.intro⟩, True.intro⟩, step44724⟩, step44725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23950 : Forces 14 118 11 [1,5,0,8,0,9,0,0,2,10,0,4,3] [] Required := by
  refine priced 10000 [(857,p 0x6cd5a86ad25d524e622394834518828c2),(143,p 0x6cd5a86ad25d524e61a314824418820c2)] ?_
  decide +kernel

theorem step44726 : Forces 14 118 12 [1,5,0,8,0,9,0,0,2,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step44727 : Forces 14 118 12 [1,5,11,8,0,9,0,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44728 : Forces 14 118 12 [1,5,0,8,11,9,0,0,2,0,10,4,3] [] Required := by
  refine priced 21 [(1,p 0x1b354932a92730939441c834618830c2),(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step83439 : Forces 14 118 13 [1,5,0,8,0,9,11,0,2,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83440 : Forces 14 118 13 [1,5,12,8,0,9,11,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83441 : Forces 14 118 13 [1,5,0,8,12,9,11,0,2,0,10,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step83442 : Forces 14 118 13 [1,5,0,8,0,9,11,12,2,0,10,4,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step83443 : Forces 14 118 13 [1,5,0,8,0,9,11,0,2,12,10,4,3] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step44729 : Forces 14 118 12 [1,5,0,8,0,9,11,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step83439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83440⟩, True.intro⟩, step83441⟩, True.intro⟩, True.intro⟩, step83442⟩, True.intro⟩, step83443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44730 : Forces 14 118 12 [1,5,0,8,0,9,0,11,2,0,10,4,3] [] Required := by
  refine priced 10004 [(164,p 0x1b35491aa41524e626394834618830c2),(164,p 0x1b354918a41524e626394834518828c2),(656,p 0x1b354914a41324e61e31482c418820c2),(1803,p 0xe738529418c6)] ?_
  decide +kernel

theorem step44731 : Forces 14 118 12 [1,5,0,8,0,9,0,0,2,11,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23951 : Forces 14 118 11 [1,5,0,8,0,9,0,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step44726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44727⟩, True.intro⟩, step44728⟩, True.intro⟩, step44729⟩, step44730⟩, True.intro⟩, step44731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12767 : Forces 14 118 10 [1,5,0,8,0,9,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step23945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23946⟩, True.intro⟩, step23947⟩, True.intro⟩, step23948⟩, step23949⟩, True.intro⟩, step23950⟩, step23951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23952 : Forces 14 118 11 [1,5,0,8,0,0,9,0,2,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step23953 : Forces 14 118 11 [1,5,10,8,0,0,9,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(76,p 0x6db354932520e4d31ca40c51862883142),(382,p 0x6db35492e520e4d31ca40c51852882942),(76,p 0x6db35492a4a0e4cf1ca40c51852882942),(229,p 0x1b6cd524a9283933c62902946),(153,p 0x1b6cc524a9283933c62902946),(382,p 0xdaa52924c941c79a2948),(76,p 0xdaa529225081e314a),(76,p 0x318c)] ?_
  decide +kernel

theorem step23954 : Forces 14 118 11 [1,5,0,8,10,0,9,0,2,0,0,4,3] [] Required := by
  refine priced 34 [(1,p 0x6db35492e520e4c9314398834518828c2),(1,p 0x6db35492e520e4c8314398834518828c2),(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0x36a94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step44732 : Forces 14 118 12 [1,5,0,8,0,10,9,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44733 : Forces 14 118 12 [1,5,11,8,0,10,9,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step44734 : Forces 14 118 12 [1,5,0,8,11,10,9,0,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step83444 : Forces 14 118 13 [1,5,0,8,0,10,9,11,2,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83445 : Forces 14 118 13 [1,5,12,8,0,10,9,11,2,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step83446 : Forces 14 118 13 [1,5,0,8,12,10,9,11,2,0,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step83447 : Forces 14 118 13 [1,5,0,8,0,10,9,11,2,12,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step83448 : Forces 14 118 13 [1,5,0,8,0,10,9,11,2,0,12,4,3] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step44735 : Forces 14 118 12 [1,5,0,8,0,10,9,11,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step83444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83445⟩, True.intro⟩, step83446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83447⟩, step83448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44736 : Forces 14 118 12 [1,5,0,8,0,10,9,0,2,11,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x366ad435692e520e290622394834618830c2),(232,p 0x366ad435692e520e250622394834518828c2),(233,p 0x366ad435692a520e25061e39482c518828c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step83449 : Forces 14 118 13 [1,5,0,8,0,10,9,0,2,0,11,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83450 : Forces 14 118 13 [1,5,12,8,0,10,9,0,2,0,11,4,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step83451 : Forces 14 118 13 [1,5,0,8,12,10,9,0,2,0,11,4,3] [] Required := by
  refine priced 33 [(2,p 0x6cd524b9483894184a0a34518828c2),(1,p 0x366a9254941c4a0c2c518828c2),(1,p 0x152949264a0e24318818c2)] ?_
  decide +kernel

theorem step131147 : Forces 14 118 14 [1,5,0,8,0,10,9,12,2,0,11,4,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131148 : Forces 14 118 14 [1,5,13,8,0,10,9,12,2,0,11,4,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step131149 : Forces 14 118 14 [1,5,0,8,13,10,9,12,2,0,11,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step131150 : Forces 14 118 14 [1,5,0,8,0,10,9,12,2,13,11,4,3] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step83452 : Forces 14 118 13 [1,5,0,8,0,10,9,12,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step131147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131148⟩, True.intro⟩, step131149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83453 : Forces 14 118 13 [1,5,0,8,0,10,9,0,2,12,11,4,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44737 : Forces 14 118 12 [1,5,0,8,0,10,9,0,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step83449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83450⟩, True.intro⟩, step83451⟩, True.intro⟩, True.intro⟩, step83452⟩, True.intro⟩, step83453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23955 : Forces 14 118 11 [1,5,0,8,0,10,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44733⟩, True.intro⟩, step44734⟩, True.intro⟩, True.intro⟩, step44735⟩, True.intro⟩, step44736⟩, step44737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23956 : Forces 14 118 11 [1,5,0,8,0,0,9,10,2,0,0,4,3] [] Required := by
  refine priced 10000 [(714,p 0x6db354918a40a51c9a639482c518828c2),(357,p 0x1b54a52479a294824418820c2),(358,p 0x1b54a52479a294824318818c2)] ?_
  decide +kernel

theorem step23957 : Forces 14 118 11 [1,5,0,8,0,0,9,0,2,10,0,4,3] [] Required := by
  refine priced 80 [(7,p 0x6cd5a86ad25ca41c9a2394834518828c2),(1,p 0x6cd5a86ad25ca41c99a294824418820c2)] ?_
  decide +kernel

theorem step44738 : Forces 14 118 12 [1,5,0,8,0,0,9,0,2,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step44739 : Forces 14 118 12 [1,5,11,8,0,0,9,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44740 : Forces 14 118 12 [1,5,0,8,11,0,9,0,2,0,10,4,3] [] Required := by
  refine priced 33 [(2,p 0x1b35492e520e4c9314398834518828c2),(1,p 0x1b35492a4a0e4c731431882c518828c2),(1,p 0xa94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step83454 : Forces 14 118 13 [1,5,0,8,0,11,9,0,2,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83455 : Forces 14 118 13 [1,5,12,8,0,11,9,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83456 : Forces 14 118 13 [1,5,0,8,12,11,9,0,2,0,10,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step83457 : Forces 14 118 13 [1,5,0,8,0,11,9,12,2,0,10,4,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step83458 : Forces 14 118 13 [1,5,0,8,0,11,9,0,2,12,10,4,3] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step44741 : Forces 14 118 12 [1,5,0,8,0,11,9,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step83454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83455⟩, True.intro⟩, step83456⟩, True.intro⟩, True.intro⟩, step83457⟩, True.intro⟩, step83458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44742 : Forces 14 118 12 [1,5,0,8,0,0,9,11,2,0,10,4,3] [] Required := by
  refine priced 9998 [(769,p 0x1b354916a40a51c99e39482c518828c2),(769,p 0x54a52479a294824318818c2),(770,p 0x1a294a)] ?_
  decide +kernel

theorem step44743 : Forces 14 118 12 [1,5,0,8,0,0,9,0,2,11,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step23958 : Forces 14 118 11 [1,5,0,8,0,0,9,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step44738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44739⟩, True.intro⟩, step44740⟩, step44741⟩, True.intro⟩, step44742⟩, True.intro⟩, step44743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12768 : Forces 14 118 10 [1,5,0,8,0,0,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step23952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23953⟩, True.intro⟩, step23954⟩, step23955⟩, True.intro⟩, step23956⟩, True.intro⟩, step23957⟩, step23958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12769 : Forces 14 118 10 [1,5,0,8,0,0,0,9,2,0,0,4,3] [] Required := by
  refine priced 9997 [(595,p 0xdb66a9235482a9a6394834518828c2),(119,p 0xdb66a922d482a9a6394834518828c2),(476,p 0x6d529492679a294824418820c2),(239,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step12770 : Forces 14 118 10 [1,5,0,8,0,0,0,0,2,9,0,4,3] [] Required := by
  refine priced 1667 [(145,p 0xd9ab50d5a4baa9a2394834518828c2),(24,p 0xd9ab50d5a4aa679a294824418820c2)] ?_
  decide +kernel

theorem step12771 : Forces 14 118 10 [1,5,0,8,0,0,0,0,2,0,9,4,3] [] Required := by
  refine priced 10005 [(152,p 0x6cd524caa9a6394834518828c2),(606,p 0x6cd524aa699e39482c518828c2),(303,p 0x6cd524aa699e31482c418820c2),(909,p 0x4cf34529418c6),(454,p 0x1e318c)] ?_
  decide +kernel

theorem step6070 : Forces 14 118 9 [1,5,0,8,0,0,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step12764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12765⟩, True.intro⟩, step12766⟩, step12767⟩, step12768⟩, step12769⟩, True.intro⟩, step12770⟩, step12771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6071 : Forces 14 118 9 [1,5,0,0,8,0,0,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(571,p 0x1b6cd524baa992628f34518828c2),(286,p 0x1b6cd524aa698e628d2c518828c2),(572,p 0x1b54a5249a278c628b1c318818c2)] ?_
  decide +kernel

end Pure14L118
