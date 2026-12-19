import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12772 : Forces 14 118 10 [1,5,0,0,0,8,0,0,2,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23959 : Forces 14 118 11 [1,5,9,0,0,8,0,0,2,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step23960 : Forces 14 118 11 [1,5,9,10,0,8,0,0,2,0,0,4,3] [] Required := by
  refine priced 10001 [(417,p 0x6db35492ea9473111ca40c51862883142),(416,p 0x1b6cc524aa649cc3c62903146),(834,p 0x36a94a493447398314a)] ?_
  decide +kernel

theorem step23961 : Forces 14 118 11 [1,5,9,0,10,8,0,0,2,0,0,4,3] [] Required := by
  refine priced 9998 [(187,p 0x6db354936a94730939478e41862083102),(280,p 0x6db35492ea94730939478e41862083102),(187,p 0x6db35492e992730939478c41862083102),(1028,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step44744 : Forces 14 118 12 [1,5,9,0,0,8,10,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step44745 : Forces 14 118 12 [1,5,9,11,0,8,10,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step44746 : Forces 14 118 12 [1,5,9,0,11,8,10,0,2,0,0,4,3] [] Required := by
  refine priced 10004 [(267,p 0x36d9aa499290714830941478e41862083102),(133,p 0x36d9aa499290714830941478c41862083102),(267,p 0x36d9aa495290712830941478c41862083102),(1066,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step44747 : Forces 14 118 12 [1,5,9,0,0,8,10,11,2,0,0,4,3] [] Required := by
  refine priced 10002 [(513,p 0x36d9aa48d520528e29462678c41862083102),(256,p 0xdaa529229481a58841842082102),(1026,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step44748 : Forces 14 118 12 [1,5,9,0,0,8,10,0,2,11,0,4,3] [] Required := by
  refine priced 10001 [(667,p 0x366ad435692e520e25062278c41852082902),(333,p 0x366ad435692a520e25061e68a41842082102),(333,p 0x5ad62508162108)] ?_
  decide +kernel

theorem step44749 : Forces 14 118 12 [1,5,9,0,0,8,10,0,2,0,11,4,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step23962 : Forces 14 118 11 [1,5,9,0,0,8,10,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44745⟩, step44746⟩, True.intro⟩, True.intro⟩, step44747⟩, True.intro⟩, step44748⟩, step44749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23963 : Forces 14 118 11 [1,5,9,0,0,8,0,10,2,0,0,4,3] [] Required := by
  refine priced 9999 [(533,p 0x6db35491aa41528e62678c41862083102),(67,p 0x6d92d4914a41324e61a58841842082102),(200,p 0x36a94a4931ce61a58841842082102),(333,p 0xdaa52924c73986922106),(534,p 0xdaa52923c73986922106)] ?_
  decide +kernel

theorem step23964 : Forces 14 118 11 [1,5,9,0,0,8,0,0,2,10,0,4,3] [] Required := by
  refine priced 10003 [(256,p 0x6cd5a86ad265528e62678c41862083102),(257,p 0x6cd5a86ad25d528e62278c41862083102),(513,p 0x6cd5a862d255324e61e68841842082102),(256,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step23965 : Forces 14 118 11 [1,5,9,0,0,8,0,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12773 : Forces 14 118 10 [1,5,9,0,0,8,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step23959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23960⟩, step23961⟩, True.intro⟩, step23962⟩, step23963⟩, True.intro⟩, step23964⟩, step23965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23966 : Forces 14 118 11 [1,5,0,9,0,8,0,0,2,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step23967 : Forces 14 118 11 [1,5,10,9,0,8,0,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(76,p 0x6db354932a9273131ca40c51862883142),(382,p 0x6db35492ea9273131ca40c51852882942),(76,p 0x6db35492a992730f1ca40c51852882942),(229,p 0x1b6cd524aa649cc3c62902946),(153,p 0x1b6cc524aa649cc3c62902946),(382,p 0xdaa52924d31ce61a2948),(76,p 0x36a94a4933c7398314a)] ?_
  decide +kernel

theorem step23968 : Forces 14 118 11 [1,5,0,9,10,8,0,0,2,0,0,4,3] [] Required := by
  refine priced 10004 [(93,p 0x6db35492ea94730939449c83c618830c2),(187,p 0x6db35492ea92730939441c834618830c2),(468,p 0x6db35492ea92730839439c834518828c2),(187,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step44750 : Forces 14 118 12 [1,5,0,9,0,8,10,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44751 : Forces 14 118 12 [1,5,11,9,0,8,10,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step44752 : Forces 14 118 12 [1,5,0,9,11,8,10,0,2,0,0,4,3] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b9483894184a0a34618830c2),(2,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step44753 : Forces 14 118 12 [1,5,0,9,0,8,10,11,2,0,0,4,3] [] Required := by
  refine priced 10001 [(303,p 0x36d9aa48d5205a8e294626494834618830c2),(758,p 0xdb25a9229481e314824418820c2),(454,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step44754 : Forces 14 118 12 [1,5,0,9,0,8,10,0,2,11,0,4,3] [] Required := by
  refine priced 1667 [(145,p 0x366ad435692e520e250622394834518828c2),(24,p 0x366ad435692a520e25061a294824418820c2)] ?_
  decide +kernel

theorem step44755 : Forces 14 118 12 [1,5,0,9,0,8,10,0,2,0,11,4,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step23969 : Forces 14 118 11 [1,5,0,9,0,8,10,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44751⟩, True.intro⟩, step44752⟩, True.intro⟩, True.intro⟩, step44753⟩, True.intro⟩, step44754⟩, step44755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44756 : Forces 14 118 12 [1,5,0,9,0,8,0,10,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step44757 : Forces 14 118 12 [1,5,11,9,0,8,0,10,2,0,0,4,3] [] Required := by
  refine priced 10002 [(139,p 0x36d9aa48d520b9473131ca40c51862883142),(278,p 0x36d9aa48b520a9273131ca40c51862883142),(416,p 0xdb66a9229482649cc3c62902946),(556,p 0x36a94a4931ce61a2948)] ?_
  decide +kernel

theorem step44758 : Forces 14 118 12 [1,5,0,9,11,8,0,10,2,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step44759 : Forces 14 118 12 [1,5,0,9,0,8,11,10,2,0,0,4,3] [] Required := by
  refine priced 10001 [(303,p 0x36d9aa48d5205a8e294626494834618830c2),(758,p 0xdb25a9229481e314824418820c2),(454,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step44760 : Forces 14 118 12 [1,5,0,9,0,8,0,10,2,11,0,4,3] [] Required := by
  refine priced 10003 [(80,p 0x366ad435691ab41524e626394834618830c2),(16,p 0x366ad4356916b41524e626394834618830c2),(605,p 0x366ad4356916b41524e622394834518828c2),(127,p 0x1b356a18b49324e61e31482c418820c2),(159,p 0x1b316a16b49324e61e294824418820c2),(32,p 0x1ab5931ce61a294824418820c2),(255,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step131151 : Forces 14 118 14 [1,5,0,9,0,8,0,10,2,0,11,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131152 : Forces 14 118 14 [1,5,13,9,0,8,0,10,2,0,11,4,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step131153 : Forces 14 118 14 [1,5,0,9,13,8,0,10,2,0,11,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939439c834618830c2),(370,p 0xa52839ce1c318818c2),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step159762 : Forces 14 118 15 [1,5,0,9,0,8,13,10,2,0,11,4,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159763 : Forces 14 118 15 [1,5,14,9,0,8,13,10,2,0,11,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step159764 : Forces 14 118 15 [1,5,0,9,14,8,13,10,2,0,11,4,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step159765 : Forces 14 118 15 [1,5,0,9,0,8,13,10,2,14,11,4,3] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step131154 : Forces 14 118 14 [1,5,0,9,0,8,13,10,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step159762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159763⟩, True.intro⟩, step159764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131155 : Forces 14 118 14 [1,5,0,9,0,8,0,10,2,13,11,4,3] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step83459 : Forces 14 118 13 [1,5,0,9,0,8,0,10,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step131151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131152⟩, True.intro⟩, step131153⟩, True.intro⟩, step131154⟩, True.intro⟩, True.intro⟩, step131155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44761 : Forces 14 118 12 [1,5,0,9,0,8,0,10,2,0,11,4,3] [] Required := by
  refine advance 7 9 ?_ step83459
  decide +kernel

theorem step23970 : Forces 14 118 11 [1,5,0,9,0,8,0,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44757⟩, True.intro⟩, step44758⟩, True.intro⟩, step44759⟩, True.intro⟩, True.intro⟩, step44760⟩, step44761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23971 : Forces 14 118 11 [1,5,0,9,0,8,0,0,2,10,0,4,3] [] Required := by
  refine priced 10000 [(857,p 0x6cd5a86ad25d524e622394834518828c2),(143,p 0x6cd5a86ad25d524e61a314824418820c2)] ?_
  decide +kernel

theorem step44762 : Forces 14 118 12 [1,5,0,9,0,8,0,0,2,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step44763 : Forces 14 118 12 [1,5,11,9,0,8,0,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44764 : Forces 14 118 12 [1,5,0,9,11,8,0,0,2,0,10,4,3] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730939439c834518828c2)] ?_
  decide +kernel

theorem step83460 : Forces 14 118 13 [1,5,0,9,0,8,11,0,2,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83461 : Forces 14 118 13 [1,5,12,9,0,8,11,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83462 : Forces 14 118 13 [1,5,0,9,12,8,11,0,2,0,10,4,3] [] Required := by
  refine priced 10 [(1,p 0x6cd524b9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step83463 : Forces 14 118 13 [1,5,0,9,0,8,11,12,2,0,10,4,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step83464 : Forces 14 118 13 [1,5,0,9,0,8,11,0,2,12,10,4,3] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step44765 : Forces 14 118 12 [1,5,0,9,0,8,11,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step83460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83461⟩, True.intro⟩, step83462⟩, True.intro⟩, True.intro⟩, step83463⟩, True.intro⟩, step83464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44766 : Forces 14 118 12 [1,5,0,9,0,8,0,11,2,0,10,4,3] [] Required := by
  refine priced 10004 [(164,p 0x1b35491aa41524e626394834618830c2),(164,p 0x1b354918a41524e626394834518828c2),(656,p 0x1b354914a41324e61e31482c418820c2),(1803,p 0xe738529418c6)] ?_
  decide +kernel

theorem step44767 : Forces 14 118 12 [1,5,0,9,0,8,0,0,2,11,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23972 : Forces 14 118 11 [1,5,0,9,0,8,0,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step44762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44763⟩, True.intro⟩, step44764⟩, True.intro⟩, step44765⟩, step44766⟩, True.intro⟩, step44767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12774 : Forces 14 118 10 [1,5,0,9,0,8,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step23966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23967⟩, True.intro⟩, step23968⟩, True.intro⟩, step23969⟩, step23970⟩, True.intro⟩, step23971⟩, step23972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12775 : Forces 14 118 10 [1,5,0,0,9,8,0,0,2,0,0,4,3] [] Required := by
  refine priced 25 [(1,p 0xdb66a9265524e612728f34618830c2),(1,p 0xdb66a925d524e612728f34518828c2),(1,p 0x6d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step23973 : Forces 14 118 11 [1,5,0,0,0,8,9,0,2,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step44768 : Forces 14 118 12 [1,5,10,0,0,8,9,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step44769 : Forces 14 118 12 [1,5,10,11,0,8,9,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step44770 : Forces 14 118 12 [1,5,10,0,11,8,9,0,2,0,0,4,3] [] Required := by
  refine priced 10004 [(267,p 0x36d9aa499290714830941478e41862083102),(133,p 0x36d9aa499290714830941478c41862083102),(267,p 0x36d9aa495290712830941478c41862083102),(1066,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step44771 : Forces 14 118 12 [1,5,10,0,0,8,9,11,2,0,0,4,3] [] Required := by
  refine priced 10002 [(513,p 0x36d9aa48d520528e29462678c41862083102),(256,p 0xdaa529229481a58841842082102),(1026,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step44772 : Forces 14 118 12 [1,5,10,0,0,8,9,0,2,11,0,4,3] [] Required := by
  refine priced 10001 [(667,p 0x366ad435692e520e25062278c41852082902),(333,p 0x366ad435692a520e25061e68a41842082102),(333,p 0x5ad62508162108)] ?_
  decide +kernel

theorem step44773 : Forces 14 118 12 [1,5,10,0,0,8,9,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23974 : Forces 14 118 11 [1,5,10,0,0,8,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44769⟩, step44770⟩, True.intro⟩, True.intro⟩, step44771⟩, True.intro⟩, step44772⟩, step44773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44774 : Forces 14 118 12 [1,5,0,10,0,8,9,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44775 : Forces 14 118 12 [1,5,11,10,0,8,9,0,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step44776 : Forces 14 118 12 [1,5,0,10,11,8,9,0,2,0,0,4,3] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b9483894184a0a34618830c2),(2,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step44777 : Forces 14 118 12 [1,5,0,10,0,8,9,11,2,0,0,4,3] [] Required := by
  refine priced 10001 [(303,p 0x36d9aa48d5205a8e294626494834618830c2),(758,p 0xdb25a9229481e314824418820c2),(454,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step44778 : Forces 14 118 12 [1,5,0,10,0,8,9,0,2,11,0,4,3] [] Required := by
  refine priced 1667 [(145,p 0x366ad435692e520e250622394834518828c2),(24,p 0x366ad435692a520e25061a294824418820c2)] ?_
  decide +kernel

theorem step83465 : Forces 14 118 13 [1,5,0,10,0,8,9,0,2,0,11,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83466 : Forces 14 118 13 [1,5,12,10,0,8,9,0,2,0,11,4,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step83467 : Forces 14 118 13 [1,5,0,10,12,8,9,0,2,0,11,4,3] [] Required := by
  refine priced 20 [(1,p 0x6cd524b9483894184a0a34518828c2),(1,p 0x6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step131156 : Forces 14 118 14 [1,5,0,10,0,8,9,12,2,0,11,4,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131157 : Forces 14 118 14 [1,5,13,10,0,8,9,12,2,0,11,4,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step131158 : Forces 14 118 14 [1,5,0,10,13,8,9,12,2,0,11,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step131159 : Forces 14 118 14 [1,5,0,10,0,8,9,12,2,13,11,4,3] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step83468 : Forces 14 118 13 [1,5,0,10,0,8,9,12,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step131156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131157⟩, True.intro⟩, step131158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83469 : Forces 14 118 13 [1,5,0,10,0,8,9,0,2,12,11,4,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44779 : Forces 14 118 12 [1,5,0,10,0,8,9,0,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step83465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83466⟩, True.intro⟩, step83467⟩, True.intro⟩, True.intro⟩, step83468⟩, True.intro⟩, step83469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23975 : Forces 14 118 11 [1,5,0,10,0,8,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44775⟩, True.intro⟩, step44776⟩, True.intro⟩, True.intro⟩, step44777⟩, True.intro⟩, step44778⟩, step44779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23976 : Forces 14 118 11 [1,5,0,0,10,8,9,0,2,0,0,4,3] [] Required := by
  refine priced 10001 [(141,p 0x6db35492e520e250612828f34618830c2),(563,p 0x6db35492e520e250612828f34518828c2),(141,p 0x6db35492a520e250612828f34518828c2),(423,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step23977 : Forces 14 118 11 [1,5,0,0,0,8,9,10,2,0,0,4,3] [] Required := by
  refine priced 40 [(1,p 0x6db35491aa40c51c528c4d33c618830c2),(1,p 0x6db35491aa40b51c528c4d334618830c2),(1,p 0x1b54a52452903cb24418820c2),(3,p 0xdaa52922c91c318818c2),(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step23978 : Forces 14 118 11 [1,5,0,0,0,8,9,0,2,10,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41c520c4cf34618830c2),(527,p 0x6cd5a86ad254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step23979 : Forces 14 118 11 [1,5,0,0,0,8,9,0,2,0,10,4,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step12776 : Forces 14 118 10 [1,5,0,0,0,8,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step23973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23974⟩, step23975⟩, step23976⟩, True.intro⟩, True.intro⟩, step23977⟩, True.intro⟩, step23978⟩, step23979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12777 : Forces 14 118 10 [1,5,0,0,0,8,0,9,2,0,0,4,3] [] Required := by
  refine priced 10002 [(417,p 0xdb66a9235482a51cc4cf34618830c2),(139,p 0xdb66a9235482a49cc4cf34518828c2),(138,p 0xdb66a9229482649cc3cd2c418820c2),(556,p 0x6d529492639cc34b24318818c2),(278,p 0x5ad61ce71218c6),(139,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step12778 : Forces 14 118 10 [1,5,0,0,0,8,0,0,2,9,0,4,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a4caa51cc44f34618830c2),(1,p 0xd9ab50d5a4aaa51cc44f34418820c2),(1,p 0xd9ab50d5a4aa649cc3cd24418820c2),(1,p 0xc5ac89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step23980 : Forces 14 118 11 [1,5,0,0,0,8,0,0,2,0,9,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23981 : Forces 14 118 11 [1,5,10,0,0,8,0,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step44780 : Forces 14 118 12 [1,5,0,10,0,8,0,0,2,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step44781 : Forces 14 118 12 [1,5,11,10,0,8,0,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44782 : Forces 14 118 12 [1,5,0,10,11,8,0,0,2,0,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730939439c834518828c2)] ?_
  decide +kernel

theorem step83470 : Forces 14 118 13 [1,5,0,10,0,8,11,0,2,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83471 : Forces 14 118 13 [1,5,12,10,0,8,11,0,2,0,9,4,3] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c3c62902946),(1539,p 0x2a529225081a2948),(769,p 0x9420294a)] ?_
  decide +kernel

theorem step159766 : Forces 14 118 15 [1,5,0,10,12,8,11,0,2,0,9,4,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159767 : Forces 14 118 15 [1,5,14,10,12,8,11,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step159768 : Forces 14 118 15 [1,5,0,10,12,8,11,14,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step159769 : Forces 14 118 15 [1,5,0,10,12,8,11,0,2,14,9,4,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step131160 : Forces 14 118 14 [1,5,0,10,12,8,11,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step159766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159768⟩, True.intro⟩, step159769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83472 : Forces 14 118 13 [1,5,0,10,12,8,11,0,2,0,9,4,3] [] Required := by
  refine advance 10 12 ?_ step131160
  decide +kernel

theorem step83473 : Forces 14 118 13 [1,5,0,10,0,8,11,12,2,0,9,4,3] [] Required := by
  refine priced 9999 [(333,p 0x6cd5246290294726394834518828c2),(667,p 0x366a9229481e31482c418820c2),(2000,p 0x529418c6)] ?_
  decide +kernel

theorem step83474 : Forces 14 118 13 [1,5,0,10,0,8,11,0,2,12,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44783 : Forces 14 118 12 [1,5,0,10,0,8,11,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step83470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83471⟩, True.intro⟩, step83472⟩, True.intro⟩, True.intro⟩, step83473⟩, True.intro⟩, step83474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44784 : Forces 14 118 12 [1,5,0,10,0,8,0,11,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44785 : Forces 14 118 12 [1,5,0,10,0,8,0,0,2,11,9,4,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step23982 : Forces 14 118 11 [1,5,0,10,0,8,0,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step44780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44781⟩, True.intro⟩, step44782⟩, True.intro⟩, step44783⟩, step44784⟩, True.intro⟩, step44785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23983 : Forces 14 118 11 [1,5,0,0,10,8,0,0,2,0,9,4,3] [] Required := by
  refine priced 10004 [(217,p 0x366a9265524e612728f34518828c2),(653,p 0x366a925d324e612728f34518828c2),(434,p 0x1529492678e73091c318818c2)] ?_
  decide +kernel

theorem step44786 : Forces 14 118 12 [1,5,0,0,0,8,10,0,2,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step44787 : Forces 14 118 12 [1,5,11,0,0,8,10,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step83475 : Forces 14 118 13 [1,5,0,11,0,8,10,0,2,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83476 : Forces 14 118 13 [1,5,12,11,0,8,10,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step159770 : Forces 14 118 15 [1,5,0,11,12,8,10,0,2,0,9,4,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159771 : Forces 14 118 15 [1,5,14,11,12,8,10,0,2,0,9,4,3] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step159772 : Forces 14 118 15 [1,5,0,11,12,8,10,14,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step159773 : Forces 14 118 15 [1,5,0,11,12,8,10,0,2,14,9,4,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step131161 : Forces 14 118 14 [1,5,0,11,12,8,10,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step159770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159772⟩, True.intro⟩, step159773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83477 : Forces 14 118 13 [1,5,0,11,12,8,10,0,2,0,9,4,3] [] Required := by
  refine advance 10 12 ?_ step131161
  decide +kernel

theorem step83478 : Forces 14 118 13 [1,5,0,11,0,8,10,12,2,0,9,4,3] [] Required := by
  refine priced 9999 [(333,p 0x6cd5246290294726394834518828c2),(667,p 0x366a9229481e31482c418820c2),(2000,p 0x529418c6)] ?_
  decide +kernel

theorem step83479 : Forces 14 118 13 [1,5,0,11,0,8,10,0,2,12,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44788 : Forces 14 118 12 [1,5,0,11,0,8,10,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step83475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83476⟩, True.intro⟩, step83477⟩, True.intro⟩, True.intro⟩, step83478⟩, True.intro⟩, step83479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83480 : Forces 14 118 13 [1,5,0,0,11,8,10,0,2,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step83481 : Forces 14 118 13 [1,5,12,0,11,8,10,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step159774 : Forces 14 118 15 [1,5,0,12,11,8,10,0,2,0,9,4,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159775 : Forces 14 118 15 [1,5,14,12,11,8,10,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step159776 : Forces 14 118 15 [1,5,0,12,11,8,10,14,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step159777 : Forces 14 118 15 [1,5,0,12,11,8,10,0,2,14,9,4,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step131162 : Forces 14 118 14 [1,5,0,12,11,8,10,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step159774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159776⟩, True.intro⟩, step159777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83482 : Forces 14 118 13 [1,5,0,12,11,8,10,0,2,0,9,4,3] [] Required := by
  refine advance 10 12 ?_ step131162
  decide +kernel

theorem step83483 : Forces 14 118 13 [1,5,0,0,11,8,10,12,2,0,9,4,3] [] Required := by
  refine priced 9999 [(952,p 0x1b354914a40d24418820c2),(1429,p 0x14a5091c318818c2),(2381,p 0x2108)] ?_
  decide +kernel

theorem step83484 : Forces 14 118 13 [1,5,0,0,11,8,10,0,2,12,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step44789 : Forces 14 118 12 [1,5,0,0,11,8,10,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step83480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83481⟩, step83482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83483⟩, True.intro⟩, step83484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44790 : Forces 14 118 12 [1,5,0,0,0,8,10,11,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44791 : Forces 14 118 12 [1,5,0,0,0,8,10,0,2,11,9,4,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step23984 : Forces 14 118 11 [1,5,0,0,0,8,10,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step44786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44787⟩, step44788⟩, step44789⟩, True.intro⟩, True.intro⟩, step44790⟩, True.intro⟩, step44791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23985 : Forces 14 118 11 [1,5,0,0,0,8,0,10,2,0,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x366a922d482649cc3cd2c418820c2),(3,p 0x739c59218c6)] ?_
  decide +kernel

theorem step23986 : Forces 14 118 11 [1,5,0,0,0,8,0,0,2,10,9,4,3] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12779 : Forces 14 118 10 [1,5,0,0,0,8,0,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step23980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23981⟩, step23982⟩, step23983⟩, True.intro⟩, step23984⟩, step23985⟩, True.intro⟩, step23986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6072 : Forces 14 118 9 [1,5,0,0,0,8,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step12772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12773⟩, step12774⟩, step12775⟩, True.intro⟩, step12776⟩, step12777⟩, True.intro⟩, step12778⟩, step12779⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
