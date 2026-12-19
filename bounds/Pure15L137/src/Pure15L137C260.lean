import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6962 : Forces 15 137 11 [1,6,8,0,0,4,0,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e62278c41852082902),(2,p 0x3ae96b51755320e61e68841842082102),(2,p 0xe96b5954d11ce61a2108)] ?_
  decide +kernel

theorem step6963 : Forces 15 137 11 [1,6,8,10,0,4,0,0,0,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5154d11ce61a2948)] ?_
  decide +kernel

theorem step6964 : Forces 15 137 11 [1,6,8,0,10,4,0,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step6965 : Forces 15 137 11 [1,6,8,0,0,4,10,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step15772 : Forces 15 137 12 [1,6,8,0,0,4,0,10,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step15773 : Forces 15 137 12 [1,6,8,11,0,4,0,10,0,9,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x1d64b5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step15774 : Forces 15 137 12 [1,6,8,0,11,4,0,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step15775 : Forces 15 137 12 [1,6,8,0,0,4,11,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step15776 : Forces 15 137 12 [1,6,8,0,0,4,0,10,11,9,0,0,3,2] [] Required := by
  refine priced 9997 [(247,p 0xeba72d4396916b41728e62678c41862083102),(370,p 0xeba72d4396916b41528e62278c41862083102),(124,p 0x3ab96b51120e61a48841842082102),(740,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step27610 : Forces 15 137 13 [1,6,8,0,0,4,0,10,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step27611 : Forces 15 137 13 [1,6,8,12,0,4,0,10,0,9,11,0,3,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step27612 : Forces 15 137 13 [1,6,8,0,12,4,0,10,0,9,11,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x74e62c73145cb4a0a92730839468c41852082902),(477,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step27613 : Forces 15 137 13 [1,6,8,0,0,4,12,10,0,9,11,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x74e62c73145cb4a0524e25262278c41862083102),(1905,p 0x73185494a06922106)] ?_
  decide +kernel

theorem step27614 : Forces 15 137 13 [1,6,8,0,0,4,0,10,12,9,11,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x3a7316398a1cc49728e62678c41862083102),(333,p 0xe9cc59120e61a48841842082102)] ?_
  decide +kernel

theorem step27615 : Forces 15 137 13 [1,6,8,0,0,4,0,10,0,9,11,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15777 : Forces 15 137 12 [1,6,8,0,0,4,0,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step27610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27611⟩, step27612⟩, True.intro⟩, step27613⟩, True.intro⟩, step27614⟩, True.intro⟩, True.intro⟩, step27615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15778 : Forces 15 137 12 [1,6,8,0,0,4,0,10,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6966 : Forces 15 137 11 [1,6,8,0,0,4,0,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step15772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15773⟩, step15774⟩, True.intro⟩, step15775⟩, True.intro⟩, step15776⟩, True.intro⟩, step15777⟩, step15778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6967 : Forces 15 137 11 [1,6,8,0,0,4,0,0,10,9,0,0,3,2] [] Required := by
  refine priced 10003 [(145,p 0x1d74e5a872d25d728e62678e41862083102),(435,p 0x1d74e5a872d25d528e62278c41862083102),(145,p 0x1d74b5a85ad255324e61e68841842082102),(724,p 0x3ab96b5134473986922106)] ?_
  decide +kernel

theorem step15779 : Forces 15 137 12 [1,6,8,0,0,4,0,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195d524e62278c41852082902),(2,p 0xe9cc59755320e61e68841842082102),(2,p 0x1cc6154d11ce61a2108)] ?_
  decide +kernel

theorem step15780 : Forces 15 137 12 [1,6,8,11,0,4,0,0,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step15781 : Forces 15 137 12 [1,6,8,0,11,4,0,0,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step15782 : Forces 15 137 12 [1,6,8,0,0,4,11,0,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step27616 : Forces 15 137 13 [1,6,8,0,0,4,0,11,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step27617 : Forces 15 137 13 [1,6,8,12,0,4,0,11,0,9,10,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x74e62c73145cb4a0a9473111ca40c51862883142),(527,p 0x74e62cb94941120e61a3148),(526,p 0x1d318b2a4a50448398314a)] ?_
  decide +kernel

theorem step27618 : Forces 15 137 13 [1,6,8,0,12,4,0,11,0,9,10,0,3,2] [] Required := by
  refine priced 9999 [(536,p 0x74e62c731474b4a0a94730839478c41862083102),(178,p 0x74e62c731464b4a0a94730839478c41862083102),(715,p 0xd6304a523c73982108),(357,p 0x631825291e39cc)] ?_
  decide +kernel

theorem step34832 : Forces 15 137 14 [1,6,8,0,0,4,12,11,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step34833 : Forces 15 137 14 [1,6,8,13,0,4,12,11,0,9,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step34834 : Forces 15 137 14 [1,6,8,0,13,4,12,11,0,9,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step34835 : Forces 15 137 14 [1,6,8,0,0,4,12,11,13,9,10,0,3,2] [] Required := by
  refine priced 10004 [(541,p 0x74e62c731439892678c41862083102),(270,p 0x3a7316318a1e68841842082102),(270,p 0x1d398b1e58841842082102)] ?_
  decide +kernel

theorem step34836 : Forces 15 137 14 [1,6,8,0,0,4,12,11,0,9,10,13,3,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step27619 : Forces 15 137 13 [1,6,8,0,0,4,12,11,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step34832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34833⟩, step34834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34835⟩, True.intro⟩, True.intro⟩, step34836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27620 : Forces 15 137 13 [1,6,8,0,0,4,0,11,12,9,10,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x3a7316398a1cc49728e62678c41862083102),(333,p 0xe9cc59120e61a48841842082102)] ?_
  decide +kernel

theorem step27621 : Forces 15 137 13 [1,6,8,0,0,4,0,11,0,9,10,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15783 : Forces 15 137 12 [1,6,8,0,0,4,0,11,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step27616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27617⟩, step27618⟩, True.intro⟩, step27619⟩, True.intro⟩, step27620⟩, True.intro⟩, True.intro⟩, step27621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15784 : Forces 15 137 12 [1,6,8,0,0,4,0,0,11,9,10,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0xe9cc58e62873126572ce62678e41862083102),(209,p 0xe9cc58e62873125d728e62678c41862083102),(166,p 0xe9cc58e62873125d524e62278c41862083102),(125,p 0x74e62c631455320e61e68841842082102),(167,p 0x74e62c631455320e61e58841842082102),(125,p 0x3a731655320e61e58841842082102)] ?_
  decide +kernel

theorem step15785 : Forces 15 137 12 [1,6,8,0,0,4,0,0,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6968 : Forces 15 137 11 [1,6,8,0,0,4,0,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step15779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15780⟩, step15781⟩, True.intro⟩, step15782⟩, step15783⟩, step15784⟩, True.intro⟩, True.intro⟩, step15785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6969 : Forces 15 137 11 [1,6,8,0,0,4,0,0,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step2875 : Forces 15 137 10 [1,6,8,0,0,4,0,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step6962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6963⟩, step6964⟩, True.intro⟩, step6965⟩, step6966⟩, step6967⟩, True.intro⟩, step6968⟩, step6969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6970 : Forces 15 137 11 [1,6,8,0,0,4,0,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595d524e62278c41852082902),(2,p 0x3a73165d755320e61e68841842082102),(2,p 0x73185554d11ce61a2108)] ?_
  decide +kernel

theorem step6971 : Forces 15 137 11 [1,6,8,10,0,4,0,0,0,0,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acaea9273111ca40c51852882942),(1,p 0x3a73165d755320e61e3148)] ?_
  decide +kernel

theorem step6972 : Forces 15 137 11 [1,6,8,0,10,4,0,0,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step6973 : Forces 15 137 11 [1,6,8,0,0,4,10,0,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step15786 : Forces 15 137 12 [1,6,8,0,0,4,0,10,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step15787 : Forces 15 137 12 [1,6,8,11,0,4,0,10,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0xe9cc59d64b4a0a9273111ca40c51862883142),(1072,p 0x1d398b2eb94941320e61e3148)] ?_
  decide +kernel

theorem step15788 : Forces 15 137 12 [1,6,8,0,11,4,0,10,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step15789 : Forces 15 137 12 [1,6,8,0,0,4,11,10,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step27622 : Forces 15 137 13 [1,6,8,0,0,4,0,10,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27623 : Forces 15 137 13 [1,6,8,12,0,4,0,10,11,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step34837 : Forces 15 137 14 [1,6,8,0,12,4,0,10,11,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34838 : Forces 15 137 14 [1,6,8,13,12,4,0,10,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step34839 : Forces 15 137 14 [1,6,8,0,12,4,13,10,11,0,9,0,3,2] [] Required := by
  refine priced 10003 [(625,p 0xe9cc59d314916a40a51c78c41862083102),(313,p 0x3a73165cb52468841842082102),(1875,p 0xc6305294)] ?_
  decide +kernel

theorem step34840 : Forces 15 137 14 [1,6,8,0,12,4,0,10,11,13,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34841 : Forces 15 137 14 [1,6,8,0,12,4,0,10,11,0,9,13,3,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step27624 : Forces 15 137 13 [1,6,8,0,12,4,0,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step34837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34838⟩, True.intro⟩, True.intro⟩, step34839⟩, True.intro⟩, True.intro⟩, step34840⟩, True.intro⟩, step34841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27625 : Forces 15 137 13 [1,6,8,0,0,4,12,10,11,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27626 : Forces 15 137 13 [1,6,8,0,0,4,0,10,11,12,9,0,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step27627 : Forces 15 137 13 [1,6,8,0,0,4,0,10,11,0,9,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15790 : Forces 15 137 12 [1,6,8,0,0,4,0,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step27622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27623⟩, step27624⟩, True.intro⟩, step27625⟩, True.intro⟩, True.intro⟩, step27626⟩, True.intro⟩, step27627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27628 : Forces 15 137 13 [1,6,8,0,0,4,0,10,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step27629 : Forces 15 137 13 [1,6,8,12,0,4,0,10,0,11,9,0,3,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step27630 : Forces 15 137 13 [1,6,8,0,12,4,0,10,0,11,9,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x74e62c731474b4a0a94730939478c41862083102),(125,p 0x74e62c73145cb4a0a92730839478c41862083102),(709,p 0x74e62c73145cb4a0992730839468c41842082102),(291,p 0x25291e39cc)] ?_
  decide +kernel

theorem step34842 : Forces 15 137 14 [1,6,8,0,0,4,12,10,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step34843 : Forces 15 137 14 [1,6,8,13,0,4,12,10,0,11,9,0,3,2] [] Required := by
  refine priced 10003 [(444,p 0x3a7316398a325a502d271493111ca40c51862883142),(223,p 0x3a7316398a2e5a5029271293111ca40c51852882942),(889,p 0x3a63165494a0314a)] ?_
  decide +kernel

theorem step34844 : Forces 15 137 14 [1,6,8,0,13,4,12,10,0,11,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step34845 : Forces 15 137 14 [1,6,8,0,0,4,12,10,13,11,9,0,3,2] [] Required := by
  refine priced 10004 [(541,p 0x74e62c731439892678c41862083102),(270,p 0x3a7316318a1e68841842082102),(270,p 0x1d398b1e58841842082102)] ?_
  decide +kernel

theorem step34846 : Forces 15 137 14 [1,6,8,0,0,4,12,10,0,11,9,13,3,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step27631 : Forces 15 137 13 [1,6,8,0,0,4,12,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step34842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34843⟩, step34844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34845⟩, True.intro⟩, True.intro⟩, step34846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27632 : Forces 15 137 13 [1,6,8,0,0,4,0,10,12,11,9,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x3a7316398a1cc49728e62678c41862083102),(256,p 0x1d398b1cc51324e61e68a41842082102),(257,p 0xe9cc59320e61e68841842082102)] ?_
  decide +kernel

theorem step27633 : Forces 15 137 13 [1,6,8,0,0,4,0,10,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15791 : Forces 15 137 12 [1,6,8,0,0,4,0,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step27628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27629⟩, step27630⟩, True.intro⟩, step27631⟩, True.intro⟩, step27632⟩, True.intro⟩, True.intro⟩, step27633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15792 : Forces 15 137 12 [1,6,8,0,0,4,0,10,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6974 : Forces 15 137 11 [1,6,8,0,0,4,0,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step15786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15787⟩, step15788⟩, True.intro⟩, step15789⟩, True.intro⟩, step15790⟩, step15791⟩, True.intro⟩, step15792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15793 : Forces 15 137 12 [1,6,8,0,0,4,0,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step15794 : Forces 15 137 12 [1,6,8,11,0,4,0,0,10,0,9,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0xe9cc59d35492ea9473111ca40c51862883142),(869,p 0x1d398b2e5a9255320e61e3148)] ?_
  decide +kernel

theorem step15795 : Forces 15 137 12 [1,6,8,0,11,4,0,0,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step15796 : Forces 15 137 12 [1,6,8,0,0,4,11,0,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step27634 : Forces 15 137 13 [1,6,8,0,0,4,0,11,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27635 : Forces 15 137 13 [1,6,8,12,0,4,0,11,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step34847 : Forces 15 137 14 [1,6,8,0,12,4,0,11,10,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34848 : Forces 15 137 14 [1,6,8,13,12,4,0,11,10,0,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step34849 : Forces 15 137 14 [1,6,8,0,12,4,13,11,10,0,9,0,3,2] [] Required := by
  refine priced 10003 [(625,p 0xe9cc59d314916a40a51c78c41862083102),(313,p 0x3a73165cb52468841842082102),(1875,p 0xc6305294)] ?_
  decide +kernel

theorem step34850 : Forces 15 137 14 [1,6,8,0,12,4,0,11,10,13,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34851 : Forces 15 137 14 [1,6,8,0,12,4,0,11,10,0,9,13,3,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step27636 : Forces 15 137 13 [1,6,8,0,12,4,0,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step34847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34848⟩, True.intro⟩, True.intro⟩, step34849⟩, True.intro⟩, True.intro⟩, step34850⟩, True.intro⟩, step34851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27637 : Forces 15 137 13 [1,6,8,0,0,4,12,11,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27638 : Forces 15 137 13 [1,6,8,0,0,4,0,11,10,12,9,0,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step27639 : Forces 15 137 13 [1,6,8,0,0,4,0,11,10,0,9,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15797 : Forces 15 137 12 [1,6,8,0,0,4,0,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step27634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27635⟩, step27636⟩, True.intro⟩, step27637⟩, True.intro⟩, True.intro⟩, step27638⟩, True.intro⟩, step27639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15798 : Forces 15 137 12 [1,6,8,0,0,4,0,0,10,11,9,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0xe9cc58e62873126572ce62678e41862083102),(209,p 0xe9cc58e62873125d728e62678c41862083102),(166,p 0xe9cc58e62873125d524e62278c41862083102),(125,p 0x74e62c631455320e61e68841842082102),(167,p 0x74e62c631455320e61e58841842082102),(125,p 0x3a731655320e61e58841842082102)] ?_
  decide +kernel

theorem step15799 : Forces 15 137 12 [1,6,8,0,0,4,0,0,10,0,9,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6975 : Forces 15 137 11 [1,6,8,0,0,4,0,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step15793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15794⟩, step15795⟩, True.intro⟩, step15796⟩, step15797⟩, True.intro⟩, step15798⟩, True.intro⟩, step15799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15800 : Forces 15 137 12 [1,6,8,0,0,4,0,0,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195d524e62278c41852082902),(2,p 0xe9cc59755320e61e68841842082102),(2,p 0x1cc6154d11ce61a2108)] ?_
  decide +kernel

theorem step15801 : Forces 15 137 12 [1,6,8,11,0,4,0,0,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step15802 : Forces 15 137 12 [1,6,8,0,11,4,0,0,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step15803 : Forces 15 137 12 [1,6,8,0,0,4,11,0,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step27640 : Forces 15 137 13 [1,6,8,0,0,4,0,11,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step27641 : Forces 15 137 13 [1,6,8,12,0,4,0,11,0,10,9,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x74e62c73145cb4a0a9473111ca40c51862883142),(527,p 0x74e62cb94941120e61a3148),(526,p 0x1d318b2a4a50448398314a)] ?_
  decide +kernel

theorem step27642 : Forces 15 137 13 [1,6,8,0,12,4,0,11,0,10,9,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x74e62c731474b4a0a94730939478c41862083102),(125,p 0x74e62c73145cb4a0a92730839478c41862083102),(709,p 0x74e62c73145cb4a0992730839468c41842082102),(291,p 0x25291e39cc)] ?_
  decide +kernel

theorem step34852 : Forces 15 137 14 [1,6,8,0,0,4,12,11,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step34853 : Forces 15 137 14 [1,6,8,13,0,4,12,11,0,10,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step34854 : Forces 15 137 14 [1,6,8,0,13,4,12,11,0,10,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step34855 : Forces 15 137 14 [1,6,8,0,0,4,12,11,13,10,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step34856 : Forces 15 137 14 [1,6,8,0,0,4,12,11,0,10,9,13,3,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step27643 : Forces 15 137 13 [1,6,8,0,0,4,12,11,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step34852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34853⟩, step34854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34855⟩, True.intro⟩, True.intro⟩, step34856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27644 : Forces 15 137 13 [1,6,8,0,0,4,0,11,12,10,9,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x3a7316398a1cc49728e62678c41862083102),(256,p 0x1d398b1cc51324e61e68a41842082102),(257,p 0xe9cc59320e61e68841842082102)] ?_
  decide +kernel

theorem step27645 : Forces 15 137 13 [1,6,8,0,0,4,0,11,0,10,9,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15804 : Forces 15 137 12 [1,6,8,0,0,4,0,11,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step27640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27641⟩, step27642⟩, True.intro⟩, step27643⟩, True.intro⟩, step27644⟩, True.intro⟩, True.intro⟩, step27645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15805 : Forces 15 137 12 [1,6,8,0,0,4,0,0,11,10,9,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0xe9cc58e62873126572ce62678e41862083102),(209,p 0xe9cc58e62873125d728e62678c41862083102),(166,p 0xe9cc58e62873125d524e62278c41862083102),(125,p 0x74e62c631455320e61e68841842082102),(167,p 0x74e62c631455320e61e58841842082102),(125,p 0x3a731655320e61e58841842082102)] ?_
  decide +kernel

theorem step15806 : Forces 15 137 12 [1,6,8,0,0,4,0,0,0,10,9,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6976 : Forces 15 137 11 [1,6,8,0,0,4,0,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step15800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15801⟩, step15802⟩, True.intro⟩, step15803⟩, step15804⟩, step15805⟩, True.intro⟩, True.intro⟩, step15806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6977 : Forces 15 137 11 [1,6,8,0,0,4,0,0,0,0,9,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step2876 : Forces 15 137 10 [1,6,8,0,0,4,0,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step6970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6971⟩, step6972⟩, True.intro⟩, step6973⟩, step6974⟩, step6975⟩, step6976⟩, True.intro⟩, step6977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2877 : Forces 15 137 10 [1,6,8,0,0,4,0,0,0,0,0,9,3,2] [] Required := by
  refine collision 1 3 11 14 14 ?_
  decide +kernel

theorem step1616 : Forces 15 137 9 [1,6,0,8,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x75d75d5d528e622414834618830c2),(416,p 0x75d5d755320e61e314824418820c2),(417,p 0x75d5d555320e61e314824418820c2)] ?_
  decide +kernel

theorem step1617 : Forces 15 137 9 [1,6,0,0,8,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(694,p 0x75d75b5d524e612728f34618830c2),(139,p 0x75d5d54d120e60e728b1c318818c2),(139,p 0x7595d54d120e60e728b1c318818c2),(139,p 0x7595d54d11ce60e728b1c318818c2),(139,p 0x3abaaaa688e73091c318818c2)] ?_
  decide +kernel

theorem step2878 : Forces 15 137 10 [1,6,0,0,0,4,8,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c4a0c44f34518828c2),(2,p 0x75d5d754941c420c3cd24418820c2),(2,p 0x3abaaaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step6978 : Forces 15 137 11 [1,6,9,0,0,4,8,0,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e25062278c41852082902),(2,p 0x3aeaebaa4a0e21061e68841842082102),(2,p 0x1d5d555321071a2108)] ?_
  decide +kernel

theorem step6979 : Forces 15 137 11 [1,6,9,10,0,4,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(83,p 0x1d75d7572d0714831320a40e51872883942),(33,p 0x1d75d5d72d0714831320a40e51872883942),(82,p 0x1d75d5d529071283111ca40e51872883942),(1221,p 0x3aeaebaa4a0e21061e3148),(66,p 0x1d75755321071e3148),(17,p 0x7575554c841c314a),(66,p 0x1d5d5548420314a)] ?_
  decide +kernel

theorem step6980 : Forces 15 137 11 [1,6,9,0,10,4,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(431,p 0x1d75d7572d0714830a41488e41872083902),(191,p 0x1d75d5d7290712830941478e41862083102),(239,p 0x3abaa9a2420e),(718,p 0xeaeaa64210),(239,p 0xcaeaa64210)] ?_
  decide +kernel

theorem step6981 : Forces 15 137 11 [1,6,9,0,0,4,8,10,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(116,p 0x1d75d74b4a05a4e2d262688e41872083902),(173,p 0x1d75d5cb4a0524e29262278c41862083102),(751,p 0xebabae525025271e68841842082102),(636,p 0x1d6575494a07922106)] ?_
  decide +kernel

theorem step6982 : Forces 15 137 11 [1,6,9,0,0,4,8,0,10,0,0,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x1d75d39492e5a0e29062678e41862083102),(454,p 0x1d7572d492a4a0e25061e68841842082102),(909,p 0xdae52942108162108)] ?_
  decide +kernel

theorem step15807 : Forces 15 137 12 [1,6,9,0,0,4,8,0,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e25062278c41852082902),(2,p 0x1d74b5a8baa4a0e21061e68841842082102),(2,p 0x3a5ad655321071a2108)] ?_
  decide +kernel

theorem step15808 : Forces 15 137 12 [1,6,9,11,0,4,8,0,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(133,p 0xeba72d45d729071483111ca40e51862883142),(1200,p 0x1d74b5a8aa6420e21061e3148),(534,p 0x1d5cb5a8aa6420e21061e2948),(1600,p 0x2d6b264210),(1866,p 0x4a52)] ?_
  decide +kernel

theorem step15809 : Forces 15 137 12 [1,6,9,0,11,4,8,0,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15810 : Forces 15 137 12 [1,6,9,0,0,4,8,11,0,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xeae5ad45494a07922106),(3334,p 0xb5ac2108)] ?_
  decide +kernel

theorem step15811 : Forces 15 137 12 [1,6,9,0,0,4,8,0,11,10,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xeba72d439692e5a0e29062678e41862083102),(416,p 0xeba5ad42d692a4a0e25061e68841842082102),(834,p 0xeae5ad444841c6922106)] ?_
  decide +kernel

theorem step34857 : Forces 15 137 14 [1,6,9,0,0,4,8,0,0,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xe9cc58e628cae520e25062278c41852082902),(2,p 0x74e62cbaa4a0e21061e68841842082102),(2,p 0x731855321071a2108)] ?_
  decide +kernel

theorem step34858 : Forces 15 137 14 [1,6,9,13,0,4,8,0,0,10,11,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x74e62c73147572d0716831320a40e51872883942),(1000,p 0x74e62caa6420e21061e2948),(1000,p 0x264210)] ?_
  decide +kernel

theorem step34859 : Forces 15 137 14 [1,6,9,0,13,4,8,0,0,10,11,0,3,2] [] Required := by
  refine priced 10007 [(556,p 0x74e62c7314757290714830941478e41872083902),(555,p 0x1cc6154c841c2108),(556,p 0x73184c84202108)] ?_
  decide +kernel

theorem step34860 : Forces 15 137 14 [1,6,9,0,0,4,8,13,0,10,11,0,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step34861 : Forces 15 137 14 [1,6,9,0,0,4,8,0,13,10,11,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x74e62c731439892e5a0e29062678e41862083102),(1,p 0x3a7316358a2a4a0e25061e68841842082102)] ?_
  decide +kernel

theorem step34862 : Forces 15 137 14 [1,6,9,0,0,4,8,0,0,10,11,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step27646 : Forces 15 137 13 [1,6,9,0,0,4,8,0,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step34857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34858⟩, step34859⟩, True.intro⟩, True.intro⟩, step34860⟩, step34861⟩, True.intro⟩, True.intro⟩, step34862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15812 : Forces 15 137 12 [1,6,9,0,0,4,8,0,0,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step27646
  decide +kernel

theorem step15813 : Forces 15 137 12 [1,6,9,0,0,4,8,0,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step6983 : Forces 15 137 11 [1,6,9,0,0,4,8,0,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step15807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15808⟩, step15809⟩, True.intro⟩, True.intro⟩, step15810⟩, step15811⟩, True.intro⟩, step15812⟩, step15813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6984 : Forces 15 137 11 [1,6,9,0,0,4,8,0,0,0,10,0,3,2] [] Required := by
  refine priced 10003 [(286,p 0x1d398b3aeae5a0e2d062688e41872083902),(57,p 0x1d398b3aeae5a0e29062678e41862083102),(743,p 0x1d398b2eba64a0e21061e58841842082102),(228,p 0x74c62cbaa99083884187922106),(172,p 0x1cc6174d121071a2108)] ?_
  decide +kernel

theorem step6985 : Forces 15 137 11 [1,6,9,0,0,4,8,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2879 : Forces 15 137 10 [1,6,9,0,0,4,8,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step6978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6979⟩, step6980⟩, True.intro⟩, True.intro⟩, step6981⟩, step6982⟩, step6983⟩, step6984⟩, step6985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2880 : Forces 15 137 10 [1,6,0,9,0,4,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(274,p 0x3aebaeae520e29062641483c618830c2),(60,p 0x3aebabaa4a0e25062239482c418820c2),(92,p 0x3aeb2baa4a0e25061e394824418820c2),(30,p 0x3aeaebaa4a0e25061e394824418820c2),(669,p 0x3aeaebaa4a0e21061e314824418820c2),(121,p 0x3aeaeaaa4a0e21061e314824418820c2),(91,p 0x3aeaeaa6420e21061e314824418820c2),(61,p 0xc6305294)] ?_
  decide +kernel

theorem step2881 : Forces 15 137 10 [1,6,0,0,9,4,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(192,p 0x3aebaeae5a0e29061282913c718838c2),(193,p 0x3aebacae520e250612829134618830c2),(192,p 0x3aebacae520e250612828f34518828c2),(961,p 0xeb2baa990838b1c318818c2)] ?_
  decide +kernel

theorem step2882 : Forces 15 137 10 [1,6,0,0,0,4,8,9,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x3aebab96940a49c524c44f2c518828c2),(238,p 0x3aebab96940a49c4a4c44f2c518828c2),(238,p 0x3aeaea94940949c4a4c44d24418820c2),(238,p 0x1d75754a4a04a4e3cb24418820c2),(239,p 0xeaeba64a503491c318818c2)] ?_
  decide +kernel

theorem step2883 : Forces 15 137 10 [1,6,0,0,0,4,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 10006 [(426,p 0x3aeba72925ca41c520c4cf3c618830c2),(425,p 0x3aeb25a9254941c4a0c3cd24418820c2),(213,p 0x3aeae5a9254941c420c3cd24418820c2),(213,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step6986 : Forces 15 137 11 [1,6,0,0,0,4,8,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step15814 : Forces 15 137 12 [1,6,10,0,0,4,8,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e25062278c41852082902),(2,p 0x1d74b5a8baa4a0e21061e68841842082102),(2,p 0x3a5ad655321071a2108)] ?_
  decide +kernel

theorem step15815 : Forces 15 137 12 [1,6,10,11,0,4,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(326,p 0xeba72d465729071483111ca40e51862883142),(978,p 0x1d74b5a8baa4a0e21061e3148),(73,p 0x1d74b5a8aa6420e21061e3148),(36,p 0x7572d6a2a9908388418314a),(109,p 0x3a5ad6548420294a)] ?_
  decide +kernel

theorem step15816 : Forces 15 137 12 [1,6,10,0,11,4,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0xeba72d47572d0714830a41488e41862083102),(488,p 0xeba72d4657290712830841478c41852082902),(244,p 0x3ab96b51544841c2908),(244,p 0x3ab96b51544841c2108),(243,p 0xe96b59344841c2108)] ?_
  decide +kernel

theorem step15817 : Forces 15 137 12 [1,6,10,0,0,4,8,11,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0xeba72d474b4a05a4e2d262688e41872083902),(417,p 0xeba72d45cb4a0524e29262278c41842082102),(1250,p 0x3ab96b50a4a46922106),(208,p 0x2108)] ?_
  decide +kernel

theorem step15818 : Forces 15 137 12 [1,6,10,0,0,4,8,0,11,9,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xeba72d439692e5a0e29062678e41862083102),(416,p 0xeba5ad42d692a4a0e25061e68841842082102),(834,p 0xeae5ad444841c6922106)] ?_
  decide +kernel

theorem step15819 : Forces 15 137 12 [1,6,10,0,0,4,8,0,0,9,11,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0xe9cc58e628eae5a0e2d062688e41872083902),(334,p 0xe9cc58e628baa4a0e25062268a41842082102),(333,p 0xe9cc58e628baa4a0e25061e68841842082102)] ?_
  decide +kernel

theorem step15820 : Forces 15 137 12 [1,6,10,0,0,4,8,0,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step6987 : Forces 15 137 11 [1,6,10,0,0,4,8,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step15814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15815⟩, step15816⟩, True.intro⟩, True.intro⟩, step15817⟩, step15818⟩, True.intro⟩, step15819⟩, step15820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6988 : Forces 15 137 11 [1,6,0,10,0,4,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x1d74e5a8eae520e29062241483c618830c2),(1,p 0x1d74c5a8baa4a0e25061e314824418820c2),(1,p 0x1d74b5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step6989 : Forces 15 137 11 [1,6,0,0,10,4,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 5002 [(345,p 0x1d74e5a8eae520e290612828f3c618830c2),(172,p 0xeb25ad44d121071083091c318818c2)] ?_
  decide +kernel

theorem step6990 : Forces 15 137 11 [1,6,0,0,0,4,8,10,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(57,p 0x1d74e5a8e96940b49c5a4c4d144718838c2),(142,p 0x1d74e5a8b96940a49c524c44f34518828c2),(369,p 0x1d74e5a8b94940a49c524c44f34518828c2),(142,p 0x1d74e5a8b94940a49c524c44d24418820c2),(114,p 0x1d74e5a8b94940949c4a4c44d24418820c2),(142,p 0x1d74d5a8b94940949c4a4c44d24418820c2),(57,p 0xeba5ad45ca4a04a4e3cd24418820c2),(312,p 0x7572d6a2a4a5034924318818c2)] ?_
  decide +kernel

theorem step6991 : Forces 15 137 11 [1,6,0,0,0,4,8,0,10,9,0,0,3,2] [] Required := by
  refine priced 10000 [(115,p 0x1d74e5a872d25cb41c520c4d13c618830c2),(160,p 0x1d74e5a872d25ca41c520c4d13c618830c2),(115,p 0x1d74e5a872d25ca41c520c4cf3c618830c2),(23,p 0x1d74e5a872d25ca41c520c44f3c618830c2),(573,p 0x1d74c5a85ad254941c4a0c3cd24418820c2),(161,p 0x7572d6a26420e34924318818c2),(183,p 0x74b5ac42103491c318818c2)] ?_
  decide +kernel

theorem step6992 : Forces 15 137 11 [1,6,0,0,0,4,8,0,0,9,10,0,3,2] [] Required := by
  refine priced 9999 [(167,p 0x1d398b1cc51d5cb41c5a0c4d13c718838c2),(166,p 0x1d398b1cc51d5cb41c5a0c4d13c618830c2),(334,p 0x1d398b1cc51754941c4a0c44f2c418820c2),(333,p 0x1d398b1cc51754941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step6993 : Forces 15 137 11 [1,6,0,0,0,4,8,0,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c842059218c6)] ?_
  decide +kernel

theorem step2884 : Forces 15 137 10 [1,6,0,0,0,4,8,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step6986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6987⟩, step6988⟩, step6989⟩, True.intro⟩, True.intro⟩, step6990⟩, step6991⟩, True.intro⟩, step6992⟩, step6993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2885 : Forces 15 137 10 [1,6,0,0,0,4,8,0,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(118,p 0x3a731675d5cb41c5a0c4d13c718838c2),(235,p 0x3a731675d5cb41c5a0c4d13c618830c2),(235,p 0x3a731675754941c4a0c44d24418820c2),(236,p 0x3a73166574c941c420c3cd24418820c2),(235,p 0x3a73165d74c941c420c3cd24418820c2),(117,p 0x3a6b165d54c841c420c3c924318818c2)] ?_
  decide +kernel

theorem step2886 : Forces 15 137 10 [1,6,0,0,0,4,8,0,0,0,0,9,3,2] [] Required := by
  refine collision 5 7 11 13 12 ?_
  decide +kernel

theorem step1618 : Forces 15 137 9 [1,6,0,0,0,4,8,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2879⟩, step2880⟩, step2881⟩, True.intro⟩, True.intro⟩, step2882⟩, step2883⟩, step2884⟩, step2885⟩, step2886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2887 : Forces 15 137 10 [1,6,0,0,0,4,0,8,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f34518828c2),(2,p 0x75d5d729282641cc3cd24418820c2),(2,p 0x75755525282239cc3491c318818c2)] ?_
  decide +kernel

end Pure15L137
