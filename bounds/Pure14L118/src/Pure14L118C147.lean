import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26263 : Forces 14 118 11 [1,6,9,0,0,0,8,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step26264 : Forces 14 118 11 [1,6,9,10,0,0,8,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf18a40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step48563 : Forces 14 118 12 [1,6,9,0,10,0,8,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step48564 : Forces 14 118 12 [1,6,9,11,10,0,8,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(76,p 0x36d9aa499290726498a1cc40c61863083182),(382,p 0xdb66a925ca41c99262873103186),(76,p 0xdb66a9254941c98e62873103186),(229,p 0x6db35492a4a0e4c73143188),(153,p 0x6db31492a4a0e4c73143188),(382,p 0x36a94a49325071e318a),(76,p 0xdaa529225081e318a),(76,p 0x318c)] ?_
  decide +kernel

theorem step86695 : Forces 14 118 13 [1,6,9,0,10,11,8,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86696 : Forces 14 118 13 [1,6,9,12,10,11,8,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step86697 : Forces 14 118 13 [1,6,9,0,10,11,8,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86698 : Forces 14 118 13 [1,6,9,0,10,11,8,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86699 : Forces 14 118 13 [1,6,9,0,10,11,8,0,4,0,12,2,3] [] Required := by
  refine priced 9998 [(588,p 0xd9aa495250712830841478c41852082902),(588,p 0xa94a4932107162106),(1765,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step48565 : Forces 14 118 12 [1,6,9,0,10,11,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86697⟩, True.intro⟩, step86698⟩, step86699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48566 : Forces 14 118 12 [1,6,9,0,10,0,8,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48567 : Forces 14 118 12 [1,6,9,0,10,0,8,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48568 : Forces 14 118 12 [1,6,9,0,10,0,8,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26265 : Forces 14 118 11 [1,6,9,0,10,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48564⟩, True.intro⟩, step48565⟩, True.intro⟩, step48566⟩, True.intro⟩, step48567⟩, step48568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48569 : Forces 14 118 12 [1,6,9,0,0,10,8,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step48570 : Forces 14 118 12 [1,6,9,11,0,10,8,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(625,p 0x36d9aa495290712830f1ca40c51852882942),(208,p 0xdb66a9254a41c4a0c3c62902946),(834,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step86700 : Forces 14 118 13 [1,6,9,0,11,10,8,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86701 : Forces 14 118 13 [1,6,9,12,11,10,8,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step86702 : Forces 14 118 13 [1,6,9,0,11,10,8,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86703 : Forces 14 118 13 [1,6,9,0,11,10,8,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86704 : Forces 14 118 13 [1,6,9,0,11,10,8,0,4,0,12,2,3] [] Required := by
  refine priced 9998 [(588,p 0xd9aa495250712830841478c41852082902),(588,p 0xa94a4932107162106),(1765,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step48571 : Forces 14 118 12 [1,6,9,0,11,10,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86702⟩, True.intro⟩, step86703⟩, step86704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48572 : Forces 14 118 12 [1,6,9,0,0,10,8,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48573 : Forces 14 118 12 [1,6,9,0,0,10,8,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48574 : Forces 14 118 12 [1,6,9,0,0,10,8,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26266 : Forces 14 118 11 [1,6,9,0,0,10,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48570⟩, step48571⟩, True.intro⟩, True.intro⟩, step48572⟩, True.intro⟩, step48573⟩, step48574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26267 : Forces 14 118 11 [1,6,9,0,0,0,8,10,4,0,0,2,3] [] Required := by
  refine priced 10001 [(370,p 0x6db354914a40a51c9a278a41852082902),(371,p 0x6db314914a40a51c9a268a41852082902),(740,p 0x6d529491e6962106),(741,p 0x1954a5247962108)] ?_
  decide +kernel

theorem step26268 : Forces 14 118 11 [1,6,9,0,0,0,8,0,4,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c9a278a41852082902),(370,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step26269 : Forces 14 118 11 [1,6,9,0,0,0,8,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13623 : Forces 14 118 10 [1,6,9,0,0,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26264⟩, step26265⟩, step26266⟩, True.intro⟩, step26267⟩, True.intro⟩, step26268⟩, step26269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26270 : Forces 14 118 11 [1,6,0,9,0,0,8,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26271 : Forces 14 118 11 [1,6,10,9,0,0,8,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf18a40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step48575 : Forces 14 118 12 [1,6,0,9,10,0,8,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step48576 : Forces 14 118 12 [1,6,11,9,10,0,8,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(76,p 0x36d9aa499290726498a1cc40c61863083182),(382,p 0xdb66a925ca41c99262873103186),(76,p 0xdb66a9254941c98e62873103186),(229,p 0x6db35492a4a0e4c73143188),(153,p 0x6db31492a4a0e4c73143188),(382,p 0x36a94a49325071e318a),(76,p 0xdaa529225081e318a),(76,p 0x318c)] ?_
  decide +kernel

theorem step48577 : Forces 14 118 12 [1,6,0,9,10,11,8,0,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step48578 : Forces 14 118 12 [1,6,0,9,10,0,8,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step48579 : Forces 14 118 12 [1,6,0,9,10,0,8,0,4,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step86705 : Forces 14 118 13 [1,6,0,9,10,0,8,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step86706 : Forces 14 118 13 [1,6,12,9,10,0,8,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step86707 : Forces 14 118 13 [1,6,0,9,10,12,8,0,4,0,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step86708 : Forces 14 118 13 [1,6,0,9,10,0,8,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86709 : Forces 14 118 13 [1,6,0,9,10,0,8,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48580 : Forces 14 118 12 [1,6,0,9,10,0,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86706⟩, True.intro⟩, True.intro⟩, step86707⟩, True.intro⟩, step86708⟩, True.intro⟩, step86709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26272 : Forces 14 118 11 [1,6,0,9,10,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48576⟩, True.intro⟩, True.intro⟩, step48577⟩, True.intro⟩, step48578⟩, True.intro⟩, step48579⟩, step48580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48581 : Forces 14 118 12 [1,6,0,9,0,10,8,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step48582 : Forces 14 118 12 [1,6,11,9,0,10,8,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step48583 : Forces 14 118 12 [1,6,0,9,11,10,8,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86710 : Forces 14 118 13 [1,6,0,9,0,10,8,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86711 : Forces 14 118 13 [1,6,12,9,0,10,8,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step86712 : Forces 14 118 13 [1,6,0,9,12,10,8,11,4,0,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step86713 : Forces 14 118 13 [1,6,0,9,0,10,8,11,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step132797 : Forces 14 118 14 [1,6,0,9,0,10,8,11,4,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step132798 : Forces 14 118 14 [1,6,13,9,0,10,8,11,4,0,12,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step132799 : Forces 14 118 14 [1,6,0,9,13,10,8,11,4,0,12,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step132800 : Forces 14 118 14 [1,6,0,9,0,10,8,11,4,13,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step86714 : Forces 14 118 13 [1,6,0,9,0,10,8,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step132797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132798⟩, True.intro⟩, step132799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48584 : Forces 14 118 12 [1,6,0,9,0,10,8,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86711⟩, True.intro⟩, step86712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86713⟩, step86714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48585 : Forces 14 118 12 [1,6,0,9,0,10,8,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e250622394834518828c2),(257,p 0x366ad435692a520e25061e31482c418820c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step86715 : Forces 14 118 13 [1,6,0,9,0,10,8,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step86716 : Forces 14 118 13 [1,6,12,9,0,10,8,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step160606 : Forces 14 118 15 [1,6,0,9,12,10,8,0,4,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160607 : Forces 14 118 15 [1,6,14,9,12,10,8,0,4,0,11,2,3] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step160608 : Forces 14 118 15 [1,6,0,9,12,10,8,14,4,0,11,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step160609 : Forces 14 118 15 [1,6,0,9,12,10,8,0,4,14,11,2,3] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step132801 : Forces 14 118 14 [1,6,0,9,12,10,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step160606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160608⟩, True.intro⟩, step160609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86717 : Forces 14 118 13 [1,6,0,9,12,10,8,0,4,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132801
  decide +kernel

theorem step86718 : Forces 14 118 13 [1,6,0,9,0,10,8,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86719 : Forces 14 118 13 [1,6,0,9,0,10,8,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48586 : Forces 14 118 12 [1,6,0,9,0,10,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86716⟩, True.intro⟩, step86717⟩, True.intro⟩, True.intro⟩, step86718⟩, True.intro⟩, step86719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26273 : Forces 14 118 11 [1,6,0,9,0,10,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48582⟩, True.intro⟩, step48583⟩, True.intro⟩, True.intro⟩, step48584⟩, True.intro⟩, step48585⟩, step48586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48587 : Forces 14 118 12 [1,6,0,9,0,0,8,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step48588 : Forces 14 118 12 [1,6,11,9,0,0,8,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step48589 : Forces 14 118 12 [1,6,0,9,11,0,8,10,4,0,0,2,3] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48b520528e4c931439882c518828c2),(1,p 0x6d529491e318a24318818c2)] ?_
  decide +kernel

theorem step86720 : Forces 14 118 13 [1,6,0,9,0,11,8,10,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86721 : Forces 14 118 13 [1,6,12,9,0,11,8,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step86722 : Forces 14 118 13 [1,6,0,9,12,11,8,10,4,0,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step86723 : Forces 14 118 13 [1,6,0,9,0,11,8,10,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step86724 : Forces 14 118 13 [1,6,0,9,0,11,8,10,4,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step48590 : Forces 14 118 12 [1,6,0,9,0,11,8,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86721⟩, True.intro⟩, step86722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86723⟩, step86724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48591 : Forces 14 118 12 [1,6,0,9,0,0,8,10,4,11,0,2,3] [] Required := by
  refine priced 9999 [(76,p 0x1b356a1ab48c5a09a6394834618830c2),(382,p 0x1b356a1ab48b5a09a6394834518828c2),(76,p 0xd9ab50d5a499e394834518828c2),(229,p 0xd9ab50d5a499e31482c418820c2),(153,p 0xd9ab50c5a499e31482c418820c2),(382,p 0xd5ac79a294824318818c2),(76,p 0x356b1e314a24318818c2),(76,p 0x318c)] ?_
  decide +kernel

theorem step48592 : Forces 14 118 12 [1,6,0,9,0,0,8,10,4,0,11,2,3] [] Required := by
  refine priced 10002 [(423,p 0x1b35491aa40a51c9a639482c518828c2),(422,p 0x1b354914a40a51c99e31482c418820c2),(141,p 0x54a52479a294824418820c2),(2394,p 0x34529418c6)] ?_
  decide +kernel

theorem step26274 : Forces 14 118 11 [1,6,0,9,0,0,8,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48588⟩, True.intro⟩, step48589⟩, step48590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48591⟩, step48592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26275 : Forces 14 118 11 [1,6,0,9,0,0,8,0,4,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step48593 : Forces 14 118 12 [1,6,0,9,0,0,8,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step48594 : Forces 14 118 12 [1,6,11,9,0,0,8,0,4,0,10,2,3] [] Required := by
  refine priced 10002 [(690,p 0x1b35492a4a0e4cf1ca40c51852882942),(344,p 0x2e52924c941c79a2948),(690,p 0x2e52924c941c7962948),(345,p 0x2a52924c841c7962948)] ?_
  decide +kernel

theorem step132802 : Forces 14 118 14 [1,6,0,9,11,0,8,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step132803 : Forces 14 118 14 [1,6,13,9,11,0,8,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step132804 : Forces 14 118 14 [1,6,0,9,11,13,8,0,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2)] ?_
  decide +kernel

theorem step160610 : Forces 14 118 15 [1,6,0,9,11,0,8,13,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160611 : Forces 14 118 15 [1,6,14,9,11,0,8,13,4,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step160612 : Forces 14 118 15 [1,6,0,9,11,14,8,13,4,0,10,2,3] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step160613 : Forces 14 118 15 [1,6,0,9,11,0,8,13,4,14,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step132805 : Forces 14 118 14 [1,6,0,9,11,0,8,13,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160611⟩, True.intro⟩, True.intro⟩, step160612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132806 : Forces 14 118 14 [1,6,0,9,11,0,8,0,4,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step86725 : Forces 14 118 13 [1,6,0,9,11,0,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132803⟩, True.intro⟩, True.intro⟩, step132804⟩, True.intro⟩, step132805⟩, True.intro⟩, step132806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48595 : Forces 14 118 12 [1,6,0,9,11,0,8,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86725
  decide +kernel

theorem step48596 : Forces 14 118 12 [1,6,0,9,0,11,8,0,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step48597 : Forces 14 118 12 [1,6,0,9,0,0,8,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48598 : Forces 14 118 12 [1,6,0,9,0,0,8,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26276 : Forces 14 118 11 [1,6,0,9,0,0,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48594⟩, True.intro⟩, step48595⟩, step48596⟩, True.intro⟩, step48597⟩, True.intro⟩, step48598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13624 : Forces 14 118 10 [1,6,0,9,0,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26271⟩, True.intro⟩, step26272⟩, step26273⟩, True.intro⟩, step26274⟩, True.intro⟩, step26275⟩, step26276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26277 : Forces 14 118 11 [1,6,0,0,9,0,8,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step48599 : Forces 14 118 12 [1,6,10,0,9,0,8,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step48600 : Forces 14 118 12 [1,6,10,11,9,0,8,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(351,p 0x1b6cd524a94839320c50e620630c3184),(175,p 0xdb66a9254a41c98e62873103186),(176,p 0x6db35492a520e4c73143188),(175,p 0x6db35492a4a0e4c73143188),(702,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step86726 : Forces 14 118 13 [1,6,10,0,9,11,8,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86727 : Forces 14 118 13 [1,6,10,12,9,11,8,0,4,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step86728 : Forces 14 118 13 [1,6,10,0,9,11,8,12,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step86729 : Forces 14 118 13 [1,6,10,0,9,11,8,0,4,12,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step86730 : Forces 14 118 13 [1,6,10,0,9,11,8,0,4,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48601 : Forces 14 118 12 [1,6,10,0,9,11,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86728⟩, True.intro⟩, step86729⟩, step86730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48602 : Forces 14 118 12 [1,6,10,0,9,0,8,11,4,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0x36d9aa48d520528e4c931478c41852082902),(238,p 0x36d9aa48a520528e4c931478c41852082902),(715,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step48603 : Forces 14 118 12 [1,6,10,0,9,0,8,0,4,11,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e4c831478a41852082902),(370,p 0x366ad435692a520e4c831468a41842082102)] ?_
  decide +kernel

theorem step48604 : Forces 14 118 12 [1,6,10,0,9,0,8,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26278 : Forces 14 118 11 [1,6,10,0,9,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48600⟩, True.intro⟩, step48601⟩, True.intro⟩, step48602⟩, True.intro⟩, step48603⟩, step48604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48605 : Forces 14 118 12 [1,6,0,10,9,0,8,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step48606 : Forces 14 118 12 [1,6,11,10,9,0,8,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(351,p 0x1b6cd524a94839320c50e620630c3184),(175,p 0xdb66a9254a41c98e62873103186),(176,p 0x6db35492a520e4c73143188),(175,p 0x6db35492a4a0e4c73143188),(702,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step48607 : Forces 14 118 12 [1,6,0,10,9,11,8,0,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step48608 : Forces 14 118 12 [1,6,0,10,9,0,8,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step48609 : Forces 14 118 12 [1,6,0,10,9,0,8,0,4,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step86731 : Forces 14 118 13 [1,6,0,10,9,0,8,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step86732 : Forces 14 118 13 [1,6,12,10,9,0,8,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step86733 : Forces 14 118 13 [1,6,0,10,9,12,8,0,4,0,11,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6cd524a9483894184a0a34518828c2),(339,p 0x6cd524a9483894184a0a2c518828c2),(339,p 0x6cd524a928389418420a2c518828c2),(169,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step86734 : Forces 14 118 13 [1,6,0,10,9,0,8,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86735 : Forces 14 118 13 [1,6,0,10,9,0,8,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48610 : Forces 14 118 12 [1,6,0,10,9,0,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86732⟩, True.intro⟩, True.intro⟩, step86733⟩, True.intro⟩, step86734⟩, True.intro⟩, step86735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26279 : Forces 14 118 11 [1,6,0,10,9,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48606⟩, True.intro⟩, True.intro⟩, step48607⟩, True.intro⟩, step48608⟩, True.intro⟩, step48609⟩, step48610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48611 : Forces 14 118 12 [1,6,0,0,9,10,8,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step48612 : Forces 14 118 12 [1,6,11,0,9,10,8,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step48613 : Forces 14 118 12 [1,6,0,11,9,10,8,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step48614 : Forces 14 118 12 [1,6,0,0,9,10,8,11,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step48615 : Forces 14 118 12 [1,6,0,0,9,10,8,0,4,11,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e250610828f34518828c2),(172,p 0x366ad435692a520e250610828d2c418820c2)] ?_
  decide +kernel

theorem step86736 : Forces 14 118 13 [1,6,0,0,9,10,8,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step86737 : Forces 14 118 13 [1,6,12,0,9,10,8,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step86738 : Forces 14 118 13 [1,6,0,12,9,10,8,0,4,0,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86739 : Forces 14 118 13 [1,6,0,0,9,10,8,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86740 : Forces 14 118 13 [1,6,0,0,9,10,8,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48616 : Forces 14 118 12 [1,6,0,0,9,10,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86737⟩, step86738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86739⟩, True.intro⟩, step86740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26280 : Forces 14 118 11 [1,6,0,0,9,10,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48612⟩, step48613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48614⟩, True.intro⟩, step48615⟩, step48616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26281 : Forces 14 118 11 [1,6,0,0,9,0,8,10,4,0,0,2,3] [] Required := by
  refine priced 10000 [(370,p 0x6db35491aa40a51c992628f34518828c2),(371,p 0x6db354914a40a51c992628f2c518828c2),(740,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step26282 : Forces 14 118 11 [1,6,0,0,9,0,8,0,4,10,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad254a41c990628f2c518828c2),(555,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step48617 : Forces 14 118 12 [1,6,0,0,9,0,8,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step132807 : Forces 14 118 14 [1,6,11,0,9,0,8,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step132808 : Forces 14 118 14 [1,6,11,13,9,0,8,0,4,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x1b35492a4a0e4c73143188),(1539,p 0xa94a49321071e318a)] ?_
  decide +kernel

theorem step160614 : Forces 14 118 15 [1,6,11,0,9,13,8,0,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step160615 : Forces 14 118 15 [1,6,11,14,9,13,8,0,4,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c),(1539,p 0x15294926420e)] ?_
  decide +kernel

theorem step160616 : Forces 14 118 15 [1,6,11,0,9,13,8,14,4,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step160617 : Forces 14 118 15 [1,6,11,0,9,13,8,0,4,14,10,2,3] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step132809 : Forces 14 118 14 [1,6,11,0,9,13,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160616⟩, True.intro⟩, step160617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132810 : Forces 14 118 14 [1,6,11,0,9,0,8,13,4,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step132811 : Forces 14 118 14 [1,6,11,0,9,0,8,0,4,13,10,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step86741 : Forces 14 118 13 [1,6,11,0,9,0,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132808⟩, True.intro⟩, step132809⟩, True.intro⟩, step132810⟩, True.intro⟩, step132811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48618 : Forces 14 118 12 [1,6,11,0,9,0,8,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86741
  decide +kernel

theorem step132812 : Forces 14 118 14 [1,6,0,11,9,0,8,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step132813 : Forces 14 118 14 [1,6,13,11,9,0,8,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step160618 : Forces 14 118 15 [1,6,0,11,9,13,8,0,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160619 : Forces 14 118 15 [1,6,14,11,9,13,8,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step160620 : Forces 14 118 15 [1,6,0,11,9,13,8,14,4,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step160621 : Forces 14 118 15 [1,6,0,11,9,13,8,0,4,14,10,2,3] [] Required := by
  refine collision 3 6 8 13 33 ?_
  decide +kernel

theorem step132814 : Forces 14 118 14 [1,6,0,11,9,13,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160620⟩, True.intro⟩, step160621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160622 : Forces 14 118 15 [1,6,0,11,9,0,8,13,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160623 : Forces 14 118 15 [1,6,14,11,9,0,8,13,4,0,10,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step180717 : Forces 14 118 17 [1,6,0,11,9,14,8,13,4,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180718 : Forces 14 118 17 [1,6,16,11,9,14,8,13,4,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step180719 : Forces 14 118 17 [1,6,0,11,9,14,8,13,4,16,10,2,3] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step173710 : Forces 14 118 16 [1,6,0,11,9,14,8,13,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step180717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160624 : Forces 14 118 15 [1,6,0,11,9,14,8,13,4,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173710
  decide +kernel

theorem step160625 : Forces 14 118 15 [1,6,0,11,9,0,8,13,4,14,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step132815 : Forces 14 118 14 [1,6,0,11,9,0,8,13,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160623⟩, True.intro⟩, True.intro⟩, step160624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132816 : Forces 14 118 14 [1,6,0,11,9,0,8,0,4,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step86742 : Forces 14 118 13 [1,6,0,11,9,0,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132813⟩, True.intro⟩, True.intro⟩, step132814⟩, True.intro⟩, step132815⟩, True.intro⟩, step132816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48619 : Forces 14 118 12 [1,6,0,11,9,0,8,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86742
  decide +kernel

theorem step132817 : Forces 14 118 14 [1,6,0,0,9,11,8,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step132818 : Forces 14 118 14 [1,6,13,0,9,11,8,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step160626 : Forces 14 118 15 [1,6,0,13,9,11,8,0,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160627 : Forces 14 118 15 [1,6,14,13,9,11,8,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step160628 : Forces 14 118 15 [1,6,0,13,9,11,8,14,4,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step160629 : Forces 14 118 15 [1,6,0,13,9,11,8,0,4,14,10,2,3] [] Required := by
  refine collision 3 6 8 13 33 ?_
  decide +kernel

theorem step132819 : Forces 14 118 14 [1,6,0,13,9,11,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160628⟩, True.intro⟩, step160629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132820 : Forces 14 118 14 [1,6,0,0,9,11,8,13,4,0,10,2,3] [] Required := by
  refine priced 9999 [(714,p 0x366a92314814a38f34518828c2),(715,p 0xa94a48b1c318818c2),(714,p 0x1218c6)] ?_
  decide +kernel

theorem step132821 : Forces 14 118 14 [1,6,0,0,9,11,8,0,4,13,10,2,3] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step86743 : Forces 14 118 13 [1,6,0,0,9,11,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132818⟩, step132819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132820⟩, True.intro⟩, step132821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48620 : Forces 14 118 12 [1,6,0,0,9,11,8,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86743
  decide +kernel

theorem step48621 : Forces 14 118 12 [1,6,0,0,9,0,8,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48622 : Forces 14 118 12 [1,6,0,0,9,0,8,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26283 : Forces 14 118 11 [1,6,0,0,9,0,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48618⟩, step48619⟩, True.intro⟩, step48620⟩, True.intro⟩, step48621⟩, True.intro⟩, step48622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13625 : Forces 14 118 10 [1,6,0,0,9,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26278⟩, step26279⟩, True.intro⟩, step26280⟩, True.intro⟩, step26281⟩, True.intro⟩, step26282⟩, step26283⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
