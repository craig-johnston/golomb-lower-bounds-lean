import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12780 : Forces 14 118 10 [1,5,0,0,0,0,8,0,2,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step23987 : Forces 14 118 11 [1,5,9,0,0,0,8,0,2,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step23988 : Forces 14 118 11 [1,5,9,10,0,0,8,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(76,p 0x6db354932520e4d31ca40c51862883142),(382,p 0x6db35492e520e4d31ca40c51852882942),(76,p 0x6db35492a4a0e4cf1ca40c51852882942),(229,p 0x1b6cd524a9283933c62902946),(153,p 0x1b6cc524a9283933c62902946),(382,p 0xdaa52924c941c79a2948),(76,p 0xdaa529225081e314a),(76,p 0x318c)] ?_
  decide +kernel

theorem step44792 : Forces 14 118 12 [1,5,9,0,10,0,8,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step44793 : Forces 14 118 12 [1,5,9,11,10,0,8,0,2,0,0,4,3] [] Required := by
  refine priced 10002 [(80,p 0x36d9aa49b290726498a1cc40c61863083182),(16,p 0x36d9aa497290726498a1cc40c61863083182),(605,p 0xdb66a925ca41c99062873103186),(127,p 0x6db31492a4a0e4c73143188),(159,p 0x36c96a493250726398a),(32,p 0x36a94a49325071e318a),(255,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step44794 : Forces 14 118 12 [1,5,9,0,10,11,8,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step44795 : Forces 14 118 12 [1,5,9,0,10,0,8,11,2,0,0,4,3] [] Required := by
  refine priced 9998 [(141,p 0x36d9aa48d5205a8e54931478c41852082902),(422,p 0x36d9aa48b520528e4c931478c41852082902),(141,p 0x36d9aa48b520528e4c831468a41852082902),(845,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step44796 : Forces 14 118 12 [1,5,9,0,10,0,8,0,2,11,0,4,3] [] Required := by
  refine priced 5002 [(435,p 0x366ad435692e520e4c831478c41852082902),(217,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step44797 : Forces 14 118 12 [1,5,9,0,10,0,8,0,2,0,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23989 : Forces 14 118 11 [1,5,9,0,10,0,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44793⟩, True.intro⟩, step44794⟩, True.intro⟩, step44795⟩, True.intro⟩, step44796⟩, step44797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44798 : Forces 14 118 12 [1,5,9,0,0,10,8,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step44799 : Forces 14 118 12 [1,5,9,11,0,10,8,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step44800 : Forces 14 118 12 [1,5,9,0,11,10,8,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step44801 : Forces 14 118 12 [1,5,9,0,0,10,8,11,2,0,0,4,3] [] Required := by
  refine priced 10002 [(513,p 0x36d9aa48d520528e29462678c41862083102),(256,p 0xdaa529229481a58841842082102),(1026,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step44802 : Forces 14 118 12 [1,5,9,0,0,10,8,0,2,11,0,4,3] [] Required := by
  refine priced 10001 [(667,p 0x366ad435692e520e25062278c41852082902),(333,p 0x366ad435692a520e25061e68a41842082102),(333,p 0x5ad62508162108)] ?_
  decide +kernel

theorem step44803 : Forces 14 118 12 [1,5,9,0,0,10,8,0,2,0,11,4,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step23990 : Forces 14 118 11 [1,5,9,0,0,10,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44799⟩, step44800⟩, True.intro⟩, True.intro⟩, step44801⟩, True.intro⟩, step44802⟩, step44803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23991 : Forces 14 118 11 [1,5,9,0,0,0,8,10,2,0,0,4,3] [] Required := by
  refine priced 10001 [(323,p 0x6db354918a40a51c9a678c41852082902),(322,p 0x6db354916a40a51c9a668a41852082902),(323,p 0x36b94a48a52099a58841842082102),(645,p 0x6d529491e6962106)] ?_
  decide +kernel

theorem step23992 : Forces 14 118 11 [1,5,9,0,0,0,8,0,2,10,0,4,3] [] Required := by
  refine priced 10000 [(846,p 0x6cd5a86ad25ca41c9a278c41852082902),(77,p 0x6cd5a86ad25ca41c99a58841842082102),(231,p 0x6ad64c841c79a2108),(77,p 0x2d6b1284063182108)] ?_
  decide +kernel

theorem step23993 : Forces 14 118 11 [1,5,9,0,0,0,8,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12781 : Forces 14 118 10 [1,5,9,0,0,0,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step23987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23988⟩, step23989⟩, step23990⟩, True.intro⟩, step23991⟩, True.intro⟩, step23992⟩, step23993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23994 : Forces 14 118 11 [1,5,0,9,0,0,8,0,2,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step23995 : Forces 14 118 11 [1,5,10,9,0,0,8,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(76,p 0x6db354932520e4d31ca40c51862883142),(382,p 0x6db35492e520e4d31ca40c51852882942),(76,p 0x6db35492a4a0e4cf1ca40c51852882942),(229,p 0x1b6cd524a9283933c62902946),(153,p 0x1b6cc524a9283933c62902946),(382,p 0xdaa52924c941c79a2948),(76,p 0xdaa529225081e314a),(76,p 0x318c)] ?_
  decide +kernel

theorem step23996 : Forces 14 118 11 [1,5,0,9,10,0,8,0,2,0,0,4,3] [] Required := by
  refine priced 34 [(1,p 0x6db35492e520e4c9314398834518828c2),(1,p 0x6db35492e520e4c8314398834518828c2),(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0x36a94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step44804 : Forces 14 118 12 [1,5,0,9,0,10,8,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44805 : Forces 14 118 12 [1,5,11,9,0,10,8,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step44806 : Forces 14 118 12 [1,5,0,9,11,10,8,0,2,0,0,4,3] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b9483894184a0a34618830c2),(2,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step44807 : Forces 14 118 12 [1,5,0,9,0,10,8,11,2,0,0,4,3] [] Required := by
  refine priced 10001 [(303,p 0x36d9aa48d5205a8e294626494834618830c2),(758,p 0xdb25a9229481e314824418820c2),(454,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step44808 : Forces 14 118 12 [1,5,0,9,0,10,8,0,2,11,0,4,3] [] Required := by
  refine priced 1667 [(145,p 0x366ad435692e520e250622394834518828c2),(24,p 0x366ad435692a520e25061a294824418820c2)] ?_
  decide +kernel

theorem step44809 : Forces 14 118 12 [1,5,0,9,0,10,8,0,2,0,11,4,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step23997 : Forces 14 118 11 [1,5,0,9,0,10,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44805⟩, True.intro⟩, step44806⟩, True.intro⟩, True.intro⟩, step44807⟩, True.intro⟩, step44808⟩, step44809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23998 : Forces 14 118 11 [1,5,0,9,0,0,8,10,2,0,0,4,3] [] Required := by
  refine priced 10000 [(714,p 0x6db354918a40a51c9a639482c518828c2),(357,p 0x1b54a52479a294824418820c2),(358,p 0x1b54a52479a294824318818c2)] ?_
  decide +kernel

theorem step23999 : Forces 14 118 11 [1,5,0,9,0,0,8,0,2,10,0,4,3] [] Required := by
  refine priced 80 [(7,p 0x6cd5a86ad25ca41c9a2394834518828c2),(1,p 0x6cd5a86ad25ca41c99a294824418820c2)] ?_
  decide +kernel

theorem step44810 : Forces 14 118 12 [1,5,0,9,0,0,8,0,2,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step44811 : Forces 14 118 12 [1,5,11,9,0,0,8,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44812 : Forces 14 118 12 [1,5,0,9,11,0,8,0,2,0,10,4,3] [] Required := by
  refine priced 33 [(2,p 0x1b35492e520e4c9314398834518828c2),(1,p 0x1b35492a4a0e4c731431882c518828c2),(1,p 0xa94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step83485 : Forces 14 118 13 [1,5,0,9,0,11,8,0,2,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83486 : Forces 14 118 13 [1,5,12,9,0,11,8,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83487 : Forces 14 118 13 [1,5,0,9,12,11,8,0,2,0,10,4,3] [] Required := by
  refine priced 33 [(2,p 0x6cd524b9483894184a0a34518828c2),(1,p 0x366a9254941c4a0c2c518828c2),(1,p 0x152949264a0e24318818c2)] ?_
  decide +kernel

theorem step83488 : Forces 14 118 13 [1,5,0,9,0,11,8,12,2,0,10,4,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step83489 : Forces 14 118 13 [1,5,0,9,0,11,8,0,2,12,10,4,3] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step44813 : Forces 14 118 12 [1,5,0,9,0,11,8,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step83485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83486⟩, True.intro⟩, step83487⟩, True.intro⟩, True.intro⟩, step83488⟩, True.intro⟩, step83489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44814 : Forces 14 118 12 [1,5,0,9,0,0,8,11,2,0,10,4,3] [] Required := by
  refine priced 9998 [(769,p 0x1b354916a40a51c99e39482c518828c2),(769,p 0x54a52479a294824318818c2),(770,p 0x1a294a)] ?_
  decide +kernel

theorem step44815 : Forces 14 118 12 [1,5,0,9,0,0,8,0,2,11,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step24000 : Forces 14 118 11 [1,5,0,9,0,0,8,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step44810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44811⟩, True.intro⟩, step44812⟩, step44813⟩, True.intro⟩, step44814⟩, True.intro⟩, step44815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12782 : Forces 14 118 10 [1,5,0,9,0,0,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step23994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23995⟩, True.intro⟩, step23996⟩, step23997⟩, True.intro⟩, step23998⟩, True.intro⟩, step23999⟩, step24000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24001 : Forces 14 118 11 [1,5,0,0,9,0,8,0,2,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44816 : Forces 14 118 12 [1,5,10,0,9,0,8,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step44817 : Forces 14 118 12 [1,5,10,11,9,0,8,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b94839324c50e620630c3184),(189,p 0x6db35492e520e4c83143988),(189,p 0x6db35492a4a0e4c73143188),(188,p 0x6db31492a4a0e4c73143188),(189,p 0x36a94a49325071e318a),(189,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step44818 : Forces 14 118 12 [1,5,10,0,9,11,8,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step44819 : Forces 14 118 12 [1,5,10,0,9,0,8,11,2,0,0,4,3] [] Required := by
  refine priced 9998 [(141,p 0x36d9aa48d5205a8e54931478c41852082902),(422,p 0x36d9aa48b520528e4c931478c41852082902),(141,p 0x36d9aa48b520528e4c831468a41852082902),(845,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step44820 : Forces 14 118 12 [1,5,10,0,9,0,8,0,2,11,0,4,3] [] Required := by
  refine priced 5002 [(435,p 0x366ad435692e520e4c831478c41852082902),(217,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step44821 : Forces 14 118 12 [1,5,10,0,9,0,8,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step24002 : Forces 14 118 11 [1,5,10,0,9,0,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44817⟩, True.intro⟩, step44818⟩, True.intro⟩, step44819⟩, True.intro⟩, step44820⟩, step44821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24003 : Forces 14 118 11 [1,5,0,10,9,0,8,0,2,0,0,4,3] [] Required := by
  refine priced 34 [(1,p 0x6db35492e520e4c9314398834518828c2),(1,p 0x6db35492e520e4c8314398834518828c2),(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0x36a94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step24004 : Forces 14 118 11 [1,5,0,0,9,10,8,0,2,0,0,4,3] [] Required := by
  refine priced 10001 [(141,p 0x6db35492e520e250612828f34618830c2),(563,p 0x6db35492e520e250612828f34518828c2),(141,p 0x6db35492a520e250612828f34518828c2),(423,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step24005 : Forces 14 118 11 [1,5,0,0,9,0,8,10,2,0,0,4,3] [] Required := by
  refine priced 5002 [(326,p 0x6db354916a40a51c992628f34518828c2),(109,p 0x6db354916a40a51c992628d2c518828c2),(217,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step24006 : Forces 14 118 11 [1,5,0,0,9,0,8,0,2,10,0,4,3] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad25ca41c990628f34518828c2),(217,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44822 : Forces 14 118 12 [1,5,0,0,9,0,8,0,2,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44823 : Forces 14 118 12 [1,5,11,0,9,0,8,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44824 : Forces 14 118 12 [1,5,0,11,9,0,8,0,2,0,10,4,3] [] Required := by
  refine priced 33 [(2,p 0x1b35492e520e4c9314398834518828c2),(1,p 0x1b35492a4a0e4c731431882c518828c2),(1,p 0xa94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step83490 : Forces 14 118 13 [1,5,0,0,9,11,8,0,2,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step83491 : Forces 14 118 13 [1,5,12,0,9,11,8,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83492 : Forces 14 118 13 [1,5,0,12,9,11,8,0,2,0,10,4,3] [] Required := by
  refine priced 20 [(1,p 0x6cd524b9483894184a0a34518828c2),(1,p 0x6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step83493 : Forces 14 118 13 [1,5,0,0,9,11,8,12,2,0,10,4,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step83494 : Forces 14 118 13 [1,5,0,0,9,11,8,0,2,12,10,4,3] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step44825 : Forces 14 118 12 [1,5,0,0,9,11,8,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step83490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83491⟩, step83492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83493⟩, True.intro⟩, step83494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44826 : Forces 14 118 12 [1,5,0,0,9,0,8,11,2,0,10,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step44827 : Forces 14 118 12 [1,5,0,0,9,0,8,0,2,11,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24007 : Forces 14 118 11 [1,5,0,0,9,0,8,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step44822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44823⟩, step44824⟩, True.intro⟩, step44825⟩, True.intro⟩, step44826⟩, True.intro⟩, step44827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12783 : Forces 14 118 10 [1,5,0,0,9,0,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step24001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24002⟩, step24003⟩, True.intro⟩, step24004⟩, True.intro⟩, step24005⟩, True.intro⟩, step24006⟩, step24007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24008 : Forces 14 118 11 [1,5,0,0,0,9,8,0,2,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step44828 : Forces 14 118 12 [1,5,10,0,0,9,8,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step44829 : Forces 14 118 12 [1,5,10,11,0,9,8,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step44830 : Forces 14 118 12 [1,5,10,0,11,9,8,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step44831 : Forces 14 118 12 [1,5,10,0,0,9,8,11,2,0,0,4,3] [] Required := by
  refine priced 10002 [(513,p 0x36d9aa48d520528e29462678c41862083102),(256,p 0xdaa529229481a58841842082102),(1026,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step44832 : Forces 14 118 12 [1,5,10,0,0,9,8,0,2,11,0,4,3] [] Required := by
  refine priced 10001 [(667,p 0x366ad435692e520e25062278c41852082902),(333,p 0x366ad435692a520e25061e68a41842082102),(333,p 0x5ad62508162108)] ?_
  decide +kernel

theorem step44833 : Forces 14 118 12 [1,5,10,0,0,9,8,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step24009 : Forces 14 118 11 [1,5,10,0,0,9,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44829⟩, step44830⟩, True.intro⟩, True.intro⟩, step44831⟩, True.intro⟩, step44832⟩, step44833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44834 : Forces 14 118 12 [1,5,0,10,0,9,8,0,2,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44835 : Forces 14 118 12 [1,5,11,10,0,9,8,0,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step44836 : Forces 14 118 12 [1,5,0,10,11,9,8,0,2,0,0,4,3] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b9483894184a0a34618830c2),(2,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step44837 : Forces 14 118 12 [1,5,0,10,0,9,8,11,2,0,0,4,3] [] Required := by
  refine priced 10001 [(303,p 0x36d9aa48d5205a8e294626494834618830c2),(758,p 0xdb25a9229481e314824418820c2),(454,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step44838 : Forces 14 118 12 [1,5,0,10,0,9,8,0,2,11,0,4,3] [] Required := by
  refine priced 1667 [(145,p 0x366ad435692e520e250622394834518828c2),(24,p 0x366ad435692a520e25061a294824418820c2)] ?_
  decide +kernel

theorem step83495 : Forces 14 118 13 [1,5,0,10,0,9,8,0,2,0,11,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83496 : Forces 14 118 13 [1,5,12,10,0,9,8,0,2,0,11,4,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step83497 : Forces 14 118 13 [1,5,0,10,12,9,8,0,2,0,11,4,3] [] Required := by
  refine priced 20 [(1,p 0x6cd524b9483894184a0a34518828c2),(1,p 0x6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step83498 : Forces 14 118 13 [1,5,0,10,0,9,8,12,2,0,11,4,3] [] Required := by
  refine priced 10003 [(556,p 0x6cd5245a9029472639482c518828c2),(277,p 0x36629229481e314824418820c2),(834,p 0x1529491a294824318818c2)] ?_
  decide +kernel

theorem step83499 : Forces 14 118 13 [1,5,0,10,0,9,8,0,2,12,11,4,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44839 : Forces 14 118 12 [1,5,0,10,0,9,8,0,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step83495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83496⟩, True.intro⟩, step83497⟩, True.intro⟩, True.intro⟩, step83498⟩, True.intro⟩, step83499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24010 : Forces 14 118 11 [1,5,0,10,0,9,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step44834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44835⟩, True.intro⟩, step44836⟩, True.intro⟩, True.intro⟩, step44837⟩, True.intro⟩, step44838⟩, step44839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24011 : Forces 14 118 11 [1,5,0,0,10,9,8,0,2,0,0,4,3] [] Required := by
  refine priced 10001 [(141,p 0x6db35492e520e250612828f34618830c2),(563,p 0x6db35492e520e250612828f34518828c2),(141,p 0x6db35492a520e250612828f34518828c2),(423,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step24012 : Forces 14 118 11 [1,5,0,0,0,9,8,10,2,0,0,4,3] [] Required := by
  refine priced 40 [(1,p 0x6db35491aa40c51c528c4d33c618830c2),(1,p 0x6db35491aa40b51c528c4d334618830c2),(1,p 0x1b54a52452903cb24418820c2),(3,p 0xdaa52922c91c318818c2),(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step24013 : Forces 14 118 11 [1,5,0,0,0,9,8,0,2,10,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41c520c4cf34618830c2),(527,p 0x6cd5a86ad254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step24014 : Forces 14 118 11 [1,5,0,0,0,9,8,0,2,0,10,4,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step12784 : Forces 14 118 10 [1,5,0,0,0,9,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step24008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24009⟩, step24010⟩, step24011⟩, True.intro⟩, True.intro⟩, step24012⟩, True.intro⟩, step24013⟩, step24014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12785 : Forces 14 118 10 [1,5,0,0,0,0,8,9,2,0,0,4,3] [] Required := by
  refine priced 9999 [(769,p 0xdb66a922d4814a3934cf2c518828c2),(385,p 0x36a94a49134b24418818c2),(384,p 0x36a94a48f2c91c318818c2),(385,p 0x2108)] ?_
  decide +kernel

theorem step12786 : Forces 14 118 10 [1,5,0,0,0,0,8,0,2,9,0,4,3] [] Required := by
  refine priced 10001 [(857,p 0xd9ab50d5a4a94839344f2c518828c2),(286,p 0xd9ab50c5a4a9483933cb24418820c2),(286,p 0x34529418c6),(285,p 0x631818c6)] ?_
  decide +kernel

theorem step24015 : Forces 14 118 11 [1,5,0,0,0,0,8,0,2,0,9,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step24016 : Forces 14 118 11 [1,5,10,0,0,0,8,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step44840 : Forces 14 118 12 [1,5,0,10,0,0,8,0,2,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step44841 : Forces 14 118 12 [1,5,11,10,0,0,8,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44842 : Forces 14 118 12 [1,5,0,10,11,0,8,0,2,0,9,4,3] [] Required := by
  refine priced 33 [(2,p 0x1b35492e520e4c9314398834518828c2),(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0xa94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step83500 : Forces 14 118 13 [1,5,0,10,0,11,8,0,2,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83501 : Forces 14 118 13 [1,5,12,10,0,11,8,0,2,0,9,4,3] [] Required := by
  refine priced 33 [(2,p 0xd9aa495250712830f1ca40a51852882942),(1,p 0x366a9254941c4a0c3c62902946),(3,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step159778 : Forces 14 118 15 [1,5,0,10,12,11,8,0,2,0,9,4,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159779 : Forces 14 118 15 [1,5,14,10,12,11,8,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step159780 : Forces 14 118 15 [1,5,0,10,12,11,8,14,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step159781 : Forces 14 118 15 [1,5,0,10,12,11,8,0,2,14,9,4,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step131163 : Forces 14 118 14 [1,5,0,10,12,11,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step159778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159780⟩, True.intro⟩, step159781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83502 : Forces 14 118 13 [1,5,0,10,12,11,8,0,2,0,9,4,3] [] Required := by
  refine advance 10 12 ?_ step131163
  decide +kernel

theorem step83503 : Forces 14 118 13 [1,5,0,10,0,11,8,12,2,0,9,4,3] [] Required := by
  refine priced 10003 [(556,p 0x6cd5245a9029472639482c518828c2),(277,p 0x36629229481e314824418820c2),(834,p 0x1529491a294824318818c2)] ?_
  decide +kernel

theorem step83504 : Forces 14 118 13 [1,5,0,10,0,11,8,0,2,12,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44843 : Forces 14 118 12 [1,5,0,10,0,11,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step83500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83501⟩, True.intro⟩, step83502⟩, True.intro⟩, True.intro⟩, step83503⟩, True.intro⟩, step83504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44844 : Forces 14 118 12 [1,5,0,10,0,0,8,11,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44845 : Forces 14 118 12 [1,5,0,10,0,0,8,0,2,11,9,4,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step24017 : Forces 14 118 11 [1,5,0,10,0,0,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step44840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44841⟩, True.intro⟩, step44842⟩, step44843⟩, True.intro⟩, step44844⟩, True.intro⟩, step44845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44846 : Forces 14 118 12 [1,5,0,0,10,0,8,0,2,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44847 : Forces 14 118 12 [1,5,11,0,10,0,8,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44848 : Forces 14 118 12 [1,5,0,11,10,0,8,0,2,0,9,4,3] [] Required := by
  refine priced 33 [(2,p 0x1b35492e520e4c9314398834518828c2),(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0xa94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step83505 : Forces 14 118 13 [1,5,0,0,10,11,8,0,2,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step83506 : Forces 14 118 13 [1,5,12,0,10,11,8,0,2,0,9,4,3] [] Required := by
  refine priced 10003 [(667,p 0x6cd524a92838941878a41852082902),(666,p 0xa94a4932507162106),(1334,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step83507 : Forces 14 118 13 [1,5,0,12,10,11,8,0,2,0,9,4,3] [] Required := by
  refine priced 33 [(2,p 0x6cd524b9483894184a0a34518828c2),(1,p 0x366a9254941c4a0c2c518828c2),(1,p 0x152949264a0e24318818c2)] ?_
  decide +kernel

theorem step83508 : Forces 14 118 13 [1,5,0,0,10,11,8,12,2,0,9,4,3] [] Required := by
  refine priced 9999 [(278,p 0x366a92314814a38f2c518828c2),(555,p 0x1b2d4914a40d24418820c2),(1389,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step83509 : Forces 14 118 13 [1,5,0,0,10,11,8,0,2,12,9,4,3] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step44849 : Forces 14 118 12 [1,5,0,0,10,11,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step83505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83506⟩, step83507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83508⟩, True.intro⟩, step83509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44850 : Forces 14 118 12 [1,5,0,0,10,0,8,11,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44851 : Forces 14 118 12 [1,5,0,0,10,0,8,0,2,11,9,4,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step24018 : Forces 14 118 11 [1,5,0,0,10,0,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step44846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44847⟩, step44848⟩, True.intro⟩, step44849⟩, True.intro⟩, step44850⟩, True.intro⟩, step44851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44852 : Forces 14 118 12 [1,5,0,0,0,10,8,0,2,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step44853 : Forces 14 118 12 [1,5,11,0,0,10,8,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step83510 : Forces 14 118 13 [1,5,0,11,0,10,8,0,2,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83511 : Forces 14 118 13 [1,5,12,11,0,10,8,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step159782 : Forces 14 118 15 [1,5,0,11,12,10,8,0,2,0,9,4,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159783 : Forces 14 118 15 [1,5,14,11,12,10,8,0,2,0,9,4,3] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step159784 : Forces 14 118 15 [1,5,0,11,12,10,8,14,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step159785 : Forces 14 118 15 [1,5,0,11,12,10,8,0,2,14,9,4,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step131164 : Forces 14 118 14 [1,5,0,11,12,10,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step159782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159784⟩, True.intro⟩, step159785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83512 : Forces 14 118 13 [1,5,0,11,12,10,8,0,2,0,9,4,3] [] Required := by
  refine advance 10 12 ?_ step131164
  decide +kernel

theorem step83513 : Forces 14 118 13 [1,5,0,11,0,10,8,12,2,0,9,4,3] [] Required := by
  refine priced 10003 [(556,p 0x6cd5245a9029472639482c518828c2),(277,p 0x36629229481e314824418820c2),(834,p 0x1529491a294824318818c2)] ?_
  decide +kernel

theorem step83514 : Forces 14 118 13 [1,5,0,11,0,10,8,0,2,12,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step44854 : Forces 14 118 12 [1,5,0,11,0,10,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step83510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83511⟩, True.intro⟩, step83512⟩, True.intro⟩, True.intro⟩, step83513⟩, True.intro⟩, step83514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83515 : Forces 14 118 13 [1,5,0,0,11,10,8,0,2,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step83516 : Forces 14 118 13 [1,5,12,0,11,10,8,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step159786 : Forces 14 118 15 [1,5,0,12,11,10,8,0,2,0,9,4,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step173319 : Forces 14 118 16 [1,5,14,12,11,10,8,0,2,0,9,4,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step173320 : Forces 14 118 16 [1,5,14,12,11,10,8,15,2,0,9,4,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step173321 : Forces 14 118 16 [1,5,14,12,11,10,8,0,2,15,9,4,3] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step159787 : Forces 14 118 15 [1,5,14,12,11,10,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step173319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173320⟩, True.intro⟩, step173321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159788 : Forces 14 118 15 [1,5,0,12,11,10,8,14,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step159789 : Forces 14 118 15 [1,5,0,12,11,10,8,0,2,14,9,4,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step131165 : Forces 14 118 14 [1,5,0,12,11,10,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step159786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159788⟩, True.intro⟩, step159789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83517 : Forces 14 118 13 [1,5,0,12,11,10,8,0,2,0,9,4,3] [] Required := by
  refine advance 10 12 ?_ step131165
  decide +kernel

theorem step83518 : Forces 14 118 13 [1,5,0,0,11,10,8,12,2,0,9,4,3] [] Required := by
  refine priced 9999 [(952,p 0x1b354914a40d24418820c2),(1429,p 0x14a5091c318818c2),(2381,p 0x2108)] ?_
  decide +kernel

theorem step83519 : Forces 14 118 13 [1,5,0,0,11,10,8,0,2,12,9,4,3] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step44855 : Forces 14 118 12 [1,5,0,0,11,10,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step83515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83516⟩, step83517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83518⟩, True.intro⟩, step83519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44856 : Forces 14 118 12 [1,5,0,0,0,10,8,11,2,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44857 : Forces 14 118 12 [1,5,0,0,0,10,8,0,2,11,9,4,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step24019 : Forces 14 118 11 [1,5,0,0,0,10,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step44852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44853⟩, step44854⟩, step44855⟩, True.intro⟩, True.intro⟩, step44856⟩, True.intro⟩, step44857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24020 : Forces 14 118 11 [1,5,0,0,0,0,8,10,2,0,9,4,3] [] Required := by
  refine priced 9999 [(476,p 0x366a92354816a3934cf2c518828c2),(238,p 0x1b314914a4133cd24418820c2),(1429,p 0x14a50d2c91c318818c2),(2143,p 0x6962108),(238,p 0x2108)] ?_
  decide +kernel

theorem step24021 : Forces 14 118 11 [1,5,0,0,0,0,8,0,2,10,9,4,3] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step12787 : Forces 14 118 10 [1,5,0,0,0,0,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step24015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24016⟩, step24017⟩, step24018⟩, step24019⟩, True.intro⟩, step24020⟩, True.intro⟩, step24021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6073 : Forces 14 118 9 [1,5,0,0,0,0,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step12780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12781⟩, step12782⟩, step12783⟩, step12784⟩, True.intro⟩, step12785⟩, True.intro⟩, step12786⟩, step12787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6074 : Forces 14 118 9 [1,5,0,0,0,0,0,8,2,0,0,4,3] [] Required := by
  refine priced 10003 [(667,p 0x1b6cd5246a905534cf34518828c2),(333,p 0xdaa52924cf34b24418820c2),(333,p 0xdaa52924cf34b24318818c2)] ?_
  decide +kernel

theorem step6075 : Forces 14 118 9 [1,5,0,0,0,0,0,0,2,8,0,4,3] [] Required := by
  refine priced 10001 [(135,p 0x1b356a1ab49955544f34518828c2),(676,p 0x1b356a1ab49755344f34518828c2),(135,p 0x1b356a1ab4975533cd2c418820c2),(135,p 0x1ab59344f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
