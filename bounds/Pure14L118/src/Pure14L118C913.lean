import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4874 : Forces 14 118 8 [1,0,0,0,0,0,0,4,6,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520aa689e6962882),(2,p 0x36d94a48a5209a279a4922082),(2,p 0x6ca52889e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21556 : Forces 14 118 10 [1,7,0,0,0,0,0,4,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step76946 : Forces 14 118 12 [1,7,9,0,0,0,0,4,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a278c41852082902),(2,p 0xdb6529229482689e68841842082102),(2,p 0x1b294a2279a2108)] ?_
  decide +kernel

theorem step76947 : Forces 14 118 12 [1,7,9,11,0,0,0,4,6,0,0,3,2] [] Required := by
  refine priced 4999 [(185,p 0x6db35491aa4154d118a40c51852882942),(741,p 0xdaa529229482679a2948),(185,p 0x6d529492269a2948)] ?_
  decide +kernel

theorem step76948 : Forces 14 118 12 [1,7,9,0,11,0,0,4,6,0,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x6db35491aa4154c931468c41852082902),(555,p 0x6d5294914a4133c631458841842082102),(556,p 0xdaa52924cf18c5162106)] ?_
  decide +kernel

theorem step124870 : Forces 14 118 13 [1,7,9,0,0,11,0,4,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step124871 : Forces 14 118 13 [1,7,9,12,0,11,0,4,6,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520a92731118a40c51852882942),(1458,p 0x6d5294914a4131ce61a2948),(208,p 0xd94a50839c294a)] ?_
  decide +kernel

theorem step156746 : Forces 14 118 14 [1,7,9,0,12,11,0,4,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step171856 : Forces 14 118 15 [1,7,9,13,12,11,0,4,6,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171857 : Forces 14 118 15 [1,7,9,13,12,11,14,4,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step171858 : Forces 14 118 15 [1,7,9,13,12,11,0,4,6,14,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939441c8)] ?_
  decide +kernel

theorem step171859 : Forces 14 118 15 [1,7,9,13,12,11,0,4,6,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step156747 : Forces 14 118 14 [1,7,9,13,12,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step171856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171857⟩, True.intro⟩, True.intro⟩, step171858⟩, step171859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156748 : Forces 14 118 14 [1,7,9,0,12,11,13,4,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step156749 : Forces 14 118 14 [1,7,9,0,12,11,0,4,6,13,0,3,2] [] Required := by
  refine collision 4 6 7 10 23 ?_
  decide +kernel

theorem step156750 : Forces 14 118 14 [1,7,9,0,12,11,0,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124872 : Forces 14 118 13 [1,7,9,0,12,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step156746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156747⟩, True.intro⟩, True.intro⟩, step156748⟩, True.intro⟩, True.intro⟩, step156749⟩, step156750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124873 : Forces 14 118 13 [1,7,9,0,0,11,12,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124874 : Forces 14 118 13 [1,7,9,0,0,11,0,4,6,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e62678c41852082902)] ?_
  decide +kernel

theorem step124875 : Forces 14 118 13 [1,7,9,0,0,11,0,4,6,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76949 : Forces 14 118 12 [1,7,9,0,0,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step124870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124871⟩, step124872⟩, True.intro⟩, step124873⟩, True.intro⟩, True.intro⟩, step124874⟩, step124875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76950 : Forces 14 118 12 [1,7,9,0,0,0,11,4,6,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5286962108)] ?_
  decide +kernel

theorem step76951 : Forces 14 118 12 [1,7,9,0,0,0,0,4,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step76952 : Forces 14 118 12 [1,7,9,0,0,0,0,4,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40175 : Forces 14 118 11 [1,7,9,0,0,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step76946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76947⟩, step76948⟩, step76949⟩, step76950⟩, True.intro⟩, True.intro⟩, step76951⟩, step76952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21557 : Forces 14 118 10 [1,7,9,0,0,0,0,4,6,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step40175
  decide +kernel

theorem step76953 : Forces 14 118 12 [1,7,0,9,0,0,0,4,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step76954 : Forces 14 118 12 [1,7,11,9,0,0,0,4,6,0,0,3,2] [] Required := by
  refine priced 4999 [(185,p 0x6db35491aa4154d118a40c51852882942),(741,p 0xdaa529229482679a2948),(185,p 0x6d529492269a2948)] ?_
  decide +kernel

theorem step76955 : Forces 14 118 12 [1,7,0,9,11,0,0,4,6,0,0,3,2] [] Required := by
  refine priced 10003 [(370,p 0x6db35491aa4154c9314418834618830c2),(371,p 0x6db35491aa4154c9314398834518828c2),(370,p 0x1b294a26318c24318818c2),(370,p 0x3c631818c6)] ?_
  decide +kernel

theorem step124876 : Forces 14 118 13 [1,7,0,9,0,11,0,4,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step156751 : Forces 14 118 14 [1,7,12,9,0,11,0,4,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step156752 : Forces 14 118 14 [1,7,12,9,13,11,0,4,6,0,0,3,2] [] Required := by
  refine priced 5001 [(345,p 0x36d9aa48d520a92730939441c8),(172,p 0xdaa529229482641cc)] ?_
  decide +kernel

theorem step156753 : Forces 14 118 14 [1,7,12,9,0,11,13,4,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step156754 : Forces 14 118 14 [1,7,12,9,0,11,0,4,6,13,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step171860 : Forces 14 118 15 [1,7,12,9,0,11,0,4,6,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step179928 : Forces 14 118 16 [1,7,12,9,14,11,0,4,6,0,13,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step179929 : Forces 14 118 16 [1,7,12,9,14,11,15,4,6,0,13,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step179930 : Forces 14 118 16 [1,7,12,9,14,11,0,4,6,15,13,3,2] [] Required := by
  refine collision 1 4 9 11 28 ?_
  decide +kernel

theorem step171861 : Forces 14 118 15 [1,7,12,9,14,11,0,4,6,0,13,3,2] [] Required := by
  refine splitGap ?_ step179928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179929⟩, True.intro⟩, True.intro⟩, step179930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171862 : Forces 14 118 15 [1,7,12,9,0,11,14,4,6,0,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step171863 : Forces 14 118 15 [1,7,12,9,0,11,0,4,6,14,13,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step156755 : Forces 14 118 14 [1,7,12,9,0,11,0,4,6,0,13,3,2] [] Required := by
  refine splitGap ?_ step171860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171861⟩, True.intro⟩, step171862⟩, True.intro⟩, True.intro⟩, step171863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124877 : Forces 14 118 13 [1,7,12,9,0,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step156751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156752⟩, True.intro⟩, step156753⟩, True.intro⟩, True.intro⟩, step156754⟩, step156755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124878 : Forces 14 118 13 [1,7,0,9,12,11,0,4,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step124879 : Forces 14 118 13 [1,7,0,9,0,11,12,4,6,0,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x36d9aa48d520528e294626414834518828c2),(370,p 0xdaa529229481a294824418820c2),(555,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step124880 : Forces 14 118 13 [1,7,0,9,0,11,0,4,6,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e626394834518828c2)] ?_
  decide +kernel

theorem step124881 : Forces 14 118 13 [1,7,0,9,0,11,0,4,6,0,12,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35491aa41524e626394834518828c2),(333,p 0x17294914a41320e61a294824418820c2),(1000,p 0xe738529418c6)] ?_
  decide +kernel

theorem step76956 : Forces 14 118 12 [1,7,0,9,0,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step124876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124877⟩, True.intro⟩, step124878⟩, True.intro⟩, step124879⟩, True.intro⟩, True.intro⟩, step124880⟩, step124881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76957 : Forces 14 118 12 [1,7,0,9,0,0,11,4,6,0,0,3,2] [] Required := by
  refine priced 10001 [(139,p 0x6db35491aa40b51caa6414834518828c2),(474,p 0x6db35491aa40a51c9a6414834518828c2),(557,p 0x36a94a48a52089a294824418820c2),(83,p 0x6ca528696294824318818c2),(195,p 0x6ad634529418c6)] ?_
  decide +kernel

theorem step76958 : Forces 14 118 12 [1,7,0,9,0,0,0,4,6,11,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0x6cd5a86ad235682eaa2394834518828c2),(566,p 0x6cd5a86ad22d682a9a2394834518828c2),(188,p 0x6cd5a86ad22d682a9a231482c518828c2),(378,p 0x3c631818c6)] ?_
  decide +kernel

theorem step76959 : Forces 14 118 12 [1,7,0,9,0,0,0,4,6,0,11,3,2] [] Required := by
  refine priced 13 [(1,p 0x366a9235482a9a6394834518828c2),(1,p 0x1134529418c6)] ?_
  decide +kernel

theorem step40176 : Forces 14 118 11 [1,7,0,9,0,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step76953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76954⟩, True.intro⟩, step76955⟩, step76956⟩, step76957⟩, True.intro⟩, True.intro⟩, step76958⟩, step76959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21558 : Forces 14 118 10 [1,7,0,9,0,0,0,4,6,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step40176
  decide +kernel

theorem step21559 : Forces 14 118 10 [1,7,0,0,9,0,0,4,6,0,0,3,2] [] Required := by
  refine priced 10003 [(222,p 0xdb66a9235482a992629134618830c2),(445,p 0xdb66a9235482a992628f34518828c2),(222,p 0x6d529492688c628b24318818c2),(444,p 0x6d529492668c628b24318818c2),(223,p 0x631818c6)] ?_
  decide +kernel

theorem step76960 : Forces 14 118 12 [1,7,0,0,0,9,0,4,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step124882 : Forces 14 118 13 [1,7,11,0,0,9,0,4,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step156756 : Forces 14 118 14 [1,7,11,12,0,9,0,4,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step171864 : Forces 14 118 15 [1,7,11,12,13,9,0,4,6,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171865 : Forces 14 118 15 [1,7,11,12,13,9,14,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171866 : Forces 14 118 15 [1,7,11,12,13,9,0,4,6,14,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939441c8)] ?_
  decide +kernel

theorem step171867 : Forces 14 118 15 [1,7,11,12,13,9,0,4,6,0,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step156757 : Forces 14 118 14 [1,7,11,12,13,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step171864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171865⟩, True.intro⟩, True.intro⟩, step171866⟩, step171867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156758 : Forces 14 118 14 [1,7,11,12,0,9,13,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step156759 : Forces 14 118 14 [1,7,11,12,0,9,0,4,6,13,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step156760 : Forces 14 118 14 [1,7,11,12,0,9,0,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step124883 : Forces 14 118 13 [1,7,11,12,0,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step156756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156757⟩, True.intro⟩, step156758⟩, True.intro⟩, True.intro⟩, step156759⟩, step156760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156761 : Forces 14 118 14 [1,7,11,0,12,9,0,4,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step156762 : Forces 14 118 14 [1,7,11,13,12,9,0,4,6,0,0,3,2] [] Required := by
  refine priced 10002 [(682,p 0x36d9aa48d520a94730939441c8),(227,p 0x6d529492641cc)] ?_
  decide +kernel

theorem step156763 : Forces 14 118 14 [1,7,11,0,12,9,13,4,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step156764 : Forces 14 118 14 [1,7,11,0,12,9,0,4,6,13,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step156765 : Forces 14 118 14 [1,7,11,0,12,9,0,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step124884 : Forces 14 118 13 [1,7,11,0,12,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step156761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156762⟩, True.intro⟩, True.intro⟩, step156763⟩, True.intro⟩, True.intro⟩, step156764⟩, step156765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124885 : Forces 14 118 13 [1,7,11,0,0,9,12,4,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a48a5206962106)] ?_
  decide +kernel

theorem step124886 : Forces 14 118 13 [1,7,11,0,0,9,0,4,6,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step124887 : Forces 14 118 13 [1,7,11,0,0,9,0,4,6,0,12,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa41524e62668c41852082902),(3,p 0x529420e7162108),(2,p 0x162108)] ?_
  decide +kernel

theorem step76961 : Forces 14 118 12 [1,7,11,0,0,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step124882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124883⟩, step124884⟩, True.intro⟩, step124885⟩, True.intro⟩, True.intro⟩, step124886⟩, step124887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124888 : Forces 14 118 13 [1,7,0,11,0,9,0,4,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step156766 : Forces 14 118 14 [1,7,12,11,0,9,0,4,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step156767 : Forces 14 118 14 [1,7,12,11,13,9,0,4,6,0,0,3,2] [] Required := by
  refine priced 10002 [(682,p 0x36d9aa48d520a94730939441c8),(227,p 0x6d529492641cc)] ?_
  decide +kernel

theorem step156768 : Forces 14 118 14 [1,7,12,11,0,9,13,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step156769 : Forces 14 118 14 [1,7,12,11,0,9,0,4,6,13,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step171868 : Forces 14 118 15 [1,7,12,11,0,9,0,4,6,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step171869 : Forces 14 118 15 [1,7,12,11,14,9,0,4,6,0,13,3,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step171870 : Forces 14 118 15 [1,7,12,11,0,9,14,4,6,0,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step171871 : Forces 14 118 15 [1,7,12,11,0,9,0,4,6,14,13,3,2] [] Required := by
  refine collision 1 4 9 12 30 ?_
  decide +kernel

theorem step156770 : Forces 14 118 14 [1,7,12,11,0,9,0,4,6,0,13,3,2] [] Required := by
  refine splitGap ?_ step171868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171869⟩, True.intro⟩, step171870⟩, True.intro⟩, True.intro⟩, step171871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124889 : Forces 14 118 13 [1,7,12,11,0,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step156766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156767⟩, True.intro⟩, step156768⟩, True.intro⟩, True.intro⟩, step156769⟩, step156770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124890 : Forces 14 118 13 [1,7,0,11,12,9,0,4,6,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520a94730939441c834618830c2),(715,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step124891 : Forces 14 118 13 [1,7,0,11,0,9,12,4,6,0,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x36d9aa48d520528e294626414834518828c2),(370,p 0xdaa529229481a294824418820c2),(555,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step124892 : Forces 14 118 13 [1,7,0,11,0,9,0,4,6,12,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x366ad435691ab41528e626414834518828c2),(166,p 0x366ad435691ab41524e61e31482c418820c2)] ?_
  decide +kernel

theorem step156771 : Forces 14 118 14 [1,7,0,11,0,9,0,4,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step171872 : Forces 14 118 15 [1,7,13,11,0,9,0,4,6,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step171873 : Forces 14 118 15 [1,7,13,11,14,9,0,4,6,0,12,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520a92730939439c8),(1539,p 0x39ce)] ?_
  decide +kernel

theorem step171874 : Forces 14 118 15 [1,7,13,11,0,9,14,4,6,0,12,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step171875 : Forces 14 118 15 [1,7,13,11,0,9,0,4,6,14,12,3,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step156772 : Forces 14 118 14 [1,7,13,11,0,9,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step171872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171873⟩, True.intro⟩, step171874⟩, True.intro⟩, True.intro⟩, step171875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156773 : Forces 14 118 14 [1,7,0,11,13,9,0,4,6,0,12,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834518828c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step156774 : Forces 14 118 14 [1,7,0,11,0,9,13,4,6,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step156775 : Forces 14 118 14 [1,7,0,11,0,9,0,4,6,13,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step124893 : Forces 14 118 13 [1,7,0,11,0,9,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step156771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156772⟩, True.intro⟩, step156773⟩, True.intro⟩, step156774⟩, True.intro⟩, True.intro⟩, step156775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76962 : Forces 14 118 12 [1,7,0,11,0,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step124888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124889⟩, True.intro⟩, step124890⟩, True.intro⟩, step124891⟩, True.intro⟩, True.intro⟩, step124892⟩, step124893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76963 : Forces 14 118 12 [1,7,0,0,11,9,0,4,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612729134618830c2),(666,p 0x1b294a1073891c318818c2)] ?_
  decide +kernel

theorem step76964 : Forces 14 118 12 [1,7,0,0,0,9,11,4,6,0,0,3,2] [] Required := by
  refine priced 9998 [(86,p 0x6db35491aa40b51c528c4d33c618830c2),(345,p 0x6db35491aa40b51c528c4cf34518828c2),(86,p 0x6db35491aa40a51c528c4cf34518828c2),(86,p 0x1b54a524529034b24418818c2),(1035,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step76965 : Forces 14 118 12 [1,7,0,0,0,9,0,4,6,11,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a86ad235682e51cc4cf34518828c2)] ?_
  decide +kernel

theorem step76966 : Forces 14 118 12 [1,7,0,0,0,9,0,4,6,0,11,3,2] [] Required := by
  refine priced 10003 [(81,p 0x366a9235482e51cc4cd34518828c2),(569,p 0x366a9235482a49cc4cd34518828c2),(82,p 0x366a9235482a49cc44d2c418820c2),(325,p 0xa52841ce2c91c318818c2),(1951,p 0x739c59218c6)] ?_
  decide +kernel

theorem step40177 : Forces 14 118 11 [1,7,0,0,0,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step76960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76961⟩, step76962⟩, step76963⟩, True.intro⟩, step76964⟩, True.intro⟩, True.intro⟩, step76965⟩, step76966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21560 : Forces 14 118 10 [1,7,0,0,0,9,0,4,6,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step40177
  decide +kernel

theorem step21561 : Forces 14 118 10 [1,7,0,0,0,0,9,4,6,0,0,3,2] [] Required := by
  refine priced 10001 [(175,p 0xdb66a92354818a3954d134518828c2),(176,p 0xdb66a922d4814a3934cf2c518828c2),(351,p 0xdb66a92294814a39344f2c518828c2),(526,p 0x36a94a49134b24318818c2),(351,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step21562 : Forces 14 118 10 [1,7,0,0,0,0,0,4,6,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step21563 : Forces 14 118 10 [1,7,0,0,0,0,0,4,6,0,9,3,2] [] Required := by
  refine priced 10003 [(370,p 0x6cd5246a905d344d2c518828c2),(371,p 0x6cd5246a905533cd2c518828c2),(3333,p 0x79a59218c6)] ?_
  decide +kernel

theorem step11569 : Forces 14 118 9 [1,7,0,0,0,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step21556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21557⟩, step21558⟩, step21559⟩, step21560⟩, step21561⟩, True.intro⟩, True.intro⟩, step21562⟩, step21563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4875 : Forces 14 118 8 [1,7,0,0,0,0,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11569
  decide +kernel

theorem step4876 : Forces 14 118 8 [1,0,7,0,0,0,0,4,6,0,0,3,2] [] Required := by
  refine priced 10000 [(244,p 0x1b6cd5246a905554cf18831a3082),(81,p 0x1b6cd5246a905534cf18831a3082),(244,p 0x1b6cd5246a905534cd1883162882),(285,p 0x1b54a52452904d134b1083122082),(40,p 0x1b54a52452904d134b10830e1882),(326,p 0x1b54a52452904cf34b10830e1882),(406,p 0x36529444d34910830e1882)] ?_
  decide +kernel

theorem step4877 : Forces 14 118 8 [1,0,0,7,0,0,0,4,6,0,0,3,2] [] Required := by
  refine priced 10003 [(546,p 0x1b6cd5246a905534c82906962882),(144,p 0x1b6cd5246a905534472906962882),(287,p 0x1b54a52452904d13452904922082),(172,p 0x36529444d2c529048e1882),(115,p 0x1ab59134529438a1082),(575,p 0x631838a1082)] ?_
  decide +kernel

theorem step4878 : Forces 14 118 8 [1,0,0,0,7,0,0,4,6,0,0,3,2] [] Required := by
  refine priced 10003 [(370,p 0x1b6cd5246a9055324c52269a3082),(371,p 0x1b6cd5246a9055324c51e6962882),(370,p 0x36529444d18c51638e1882),(741,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4879 : Forces 14 118 8 [1,0,0,0,0,7,0,4,6,0,0,3,2] [] Required := by
  refine priced 10005 [(363,p 0x1b6cd5246a9054a3989a269a3082),(311,p 0x1b6cd5246a9054a39899e6962882),(155,p 0xdaa52924c839869248e1882),(259,p 0x36529444739869248e1882),(674,p 0x2d6b1238a1082),(207,p 0x38a1082)] ?_
  decide +kernel

theorem step4880 : Forces 14 118 8 [1,0,0,0,0,0,7,4,6,0,0,3,2] [] Required := by
  refine priced 10002 [(58,p 0x1b6cd5246a9035472aaa689e3882),(410,p 0x1b6cd5246a9035472a9a26962882),(731,p 0x6d529492269648e1882),(263,p 0x6d529491e59248e1882),(994,p 0x59238a1082),(29,p 0x10840a1082)] ?_
  decide +kernel

theorem step4881 : Forces 14 118 8 [1,0,0,0,0,0,0,4,6,7,0,3,2] [] Required := by
  refine priced 10001 [(81,p 0x1b356a1ab48d5a0aaa89e6962882),(725,p 0x1b356a1ab48b5a0aa689e6962882),(81,p 0x1b356a1ab48b5a0aa679a5922082),(323,p 0xd5ac89e69238e1882),(242,p 0xf18c61238a1082)] ?_
  decide +kernel

theorem step4882 : Forces 14 118 8 [1,0,0,0,0,0,0,4,6,0,7,3,2] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step2091 : Forces 14 118 7 [1,0,0,0,0,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step4874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4875⟩, step4876⟩, step4877⟩, step4878⟩, step4879⟩, step4880⟩, True.intro⟩, True.intro⟩, step4881⟩, step4882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4883 : Forces 14 118 8 [1,0,0,0,0,0,0,4,0,6,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0aa689e6962882),(2,p 0x366ad454a4a09a279a4922082),(2,p 0x6ad64c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
