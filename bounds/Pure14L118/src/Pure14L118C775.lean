import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10819 : Forces 14 118 9 [1,0,0,4,0,0,0,6,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a905534472906962882),(2,p 0x1b6ca52452904d13c62904922082),(2,p 0xd94a5113c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37763 : Forces 14 118 11 [1,8,0,4,0,0,0,6,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step37764 : Forces 14 118 11 [1,8,10,4,0,0,0,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6db2d4914a41344d18a40c51852882942),(527,p 0x1b6ca52452904d13452902946),(526,p 0x1b54a52452904d13452902946),(526,p 0x1b54a52452904cf2c52902946)] ?_
  decide +kernel

theorem step37765 : Forces 14 118 11 [1,8,0,4,10,0,0,6,7,0,0,3,2] [] Required := by
  refine priced 9997 [(192,p 0x6db35491aa4154c9314418834618830c2),(513,p 0x6db354916a4154c8314418834518828c2),(64,p 0x6db354916a4154c8314398834518828c2),(128,p 0x6db294914a41344631431882c518828c2),(385,p 0x36529444631820c6)] ?_
  decide +kernel

theorem step71160 : Forces 14 118 12 [1,8,0,4,0,10,0,6,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71161 : Forces 14 118 12 [1,8,11,4,0,10,0,6,7,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step71162 : Forces 14 118 12 [1,8,0,4,11,10,0,6,7,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117872 : Forces 14 118 13 [1,8,0,4,0,10,11,6,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117873 : Forces 14 118 13 [1,8,12,4,0,10,11,6,7,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step117874 : Forces 14 118 13 [1,8,0,4,12,10,11,6,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step117875 : Forces 14 118 13 [1,8,0,4,0,10,11,6,7,12,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad2316822414834518828c2),(1,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step117876 : Forces 14 118 13 [1,8,0,4,0,10,11,6,7,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71163 : Forces 14 118 12 [1,8,0,4,0,10,11,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step117872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117873⟩, True.intro⟩, step117874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117875⟩, step117876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71164 : Forces 14 118 12 [1,8,0,4,0,10,0,6,7,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step117877 : Forces 14 118 13 [1,8,0,4,0,10,0,6,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117878 : Forces 14 118 13 [1,8,12,4,0,10,0,6,7,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117879 : Forces 14 118 13 [1,8,0,4,12,10,0,6,7,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step178596 : Forces 14 118 16 [1,8,0,4,0,10,12,6,7,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178597 : Forces 14 118 16 [1,8,15,4,0,10,12,6,7,0,11,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step178598 : Forces 14 118 16 [1,8,0,4,15,10,12,6,7,0,11,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step178599 : Forces 14 118 16 [1,8,0,4,0,10,12,6,7,15,11,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step169600 : Forces 14 118 15 [1,8,0,4,0,10,12,6,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step178596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178597⟩, True.intro⟩, step178598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152575 : Forces 14 118 14 [1,8,0,4,0,10,12,6,7,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169600
  decide +kernel

theorem step117880 : Forces 14 118 13 [1,8,0,4,0,10,12,6,7,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step152575
  decide +kernel

theorem step117881 : Forces 14 118 13 [1,8,0,4,0,10,0,6,7,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71165 : Forces 14 118 12 [1,8,0,4,0,10,0,6,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step117877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117878⟩, True.intro⟩, step117879⟩, True.intro⟩, step117880⟩, True.intro⟩, True.intro⟩, step117881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37766 : Forces 14 118 11 [1,8,0,4,0,10,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step71160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71161⟩, True.intro⟩, step71162⟩, True.intro⟩, step71163⟩, True.intro⟩, True.intro⟩, step71164⟩, step71165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71166 : Forces 14 118 12 [1,8,0,4,0,0,10,6,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71167 : Forces 14 118 12 [1,8,11,4,0,0,10,6,7,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step71168 : Forces 14 118 12 [1,8,0,4,11,0,10,6,7,0,0,3,2] [] Required := by
  refine priced 10002 [(157,p 0x36d9aa48c520528e4c9314418834518828c2),(709,p 0x36d9aa48b520528e4c8314398834518828c2),(158,p 0xdaa529244631431882c418820c2),(236,p 0x1ab58631818c6)] ?_
  decide +kernel

theorem step117882 : Forces 14 118 13 [1,8,0,4,0,11,10,6,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117883 : Forces 14 118 13 [1,8,12,4,0,11,10,6,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step117884 : Forces 14 118 13 [1,8,0,4,12,11,10,6,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step117885 : Forces 14 118 13 [1,8,0,4,0,11,10,6,7,12,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad2316822414834518828c2),(1,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step169601 : Forces 14 118 15 [1,8,0,4,0,11,10,6,7,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169602 : Forces 14 118 15 [1,8,14,4,0,11,10,6,7,0,12,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step169603 : Forces 14 118 15 [1,8,0,4,14,11,10,6,7,0,12,3,2] [] Required := by
  refine priced 10001 [(893,p 0xd9aa48b520528e34518828c2),(178,p 0x529424418820c2)] ?_
  decide +kernel

theorem step169604 : Forces 14 118 15 [1,8,0,4,0,11,10,6,7,14,12,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step152576 : Forces 14 118 14 [1,8,0,4,0,11,10,6,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step169601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169602⟩, True.intro⟩, step169603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117886 : Forces 14 118 13 [1,8,0,4,0,11,10,6,7,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step152576
  decide +kernel

theorem step71169 : Forces 14 118 12 [1,8,0,4,0,11,10,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step117882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117883⟩, True.intro⟩, step117884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117885⟩, step117886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71170 : Forces 14 118 12 [1,8,0,4,0,0,10,6,7,11,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x1b356a1ab48d5a0aa2414834518828c2),(1,p 0x1b356a1ab48b5a0aa2414834518828c2),(2,p 0x6cd5a889a31482c418820c2)] ?_
  decide +kernel

theorem step71171 : Forces 14 118 12 [1,8,0,4,0,0,10,6,7,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step37767 : Forces 14 118 11 [1,8,0,4,0,0,10,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step71166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71167⟩, True.intro⟩, step71168⟩, step71169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71170⟩, step71171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37768 : Forces 14 118 11 [1,8,0,4,0,0,0,6,7,10,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad231682aaa2394834518828c2),(370,p 0x1b316a2689a31482c418820c2)] ?_
  decide +kernel

theorem step37769 : Forces 14 118 11 [1,8,0,4,0,0,0,6,7,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step20354 : Forces 14 118 10 [1,8,0,4,0,0,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step37763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37764⟩, True.intro⟩, step37765⟩, step37766⟩, step37767⟩, True.intro⟩, True.intro⟩, step37768⟩, step37769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10820 : Forces 14 118 9 [1,8,0,4,0,0,0,6,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20354
  decide +kernel

theorem step10821 : Forces 14 118 9 [1,0,8,4,0,0,0,6,7,0,0,3,2] [] Required := by
  refine priced 10003 [(560,p 0xdb66a922d482a9a2394818a3162882),(130,p 0xdb66a922d482a99e314818a3162882),(517,p 0xdae529229482689a294814a3122082),(259,p 0x36529444f18a50e1882),(86,p 0xd94a50d14a50e1882)] ?_
  decide +kernel

theorem step10822 : Forces 14 118 9 [1,0,0,4,8,0,0,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(139,p 0xdb66a9235482a992628931079a3082),(8,p 0xdb66a9231482a990628831069a3082),(726,p 0xdb66a922d482a99062873106962882),(8,p 0xdb66a922d482699062873106962882),(31,p 0xd94a5133463145922082),(270,p 0x6ad644631848a1082)] ?_
  decide +kernel

theorem step20355 : Forces 14 118 10 [1,0,0,4,0,8,0,6,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step71172 : Forces 14 118 12 [1,9,0,4,0,8,0,6,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71173 : Forces 14 118 12 [1,9,11,4,0,8,0,6,7,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step71174 : Forces 14 118 12 [1,9,0,4,11,8,0,6,7,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step71175 : Forces 14 118 12 [1,9,0,4,0,8,11,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x36d9aa48d520528e29462649483c618830c2),(263,p 0xdb6529229481e31482c418820c2),(790,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step71176 : Forces 14 118 12 [1,9,0,4,0,8,0,6,7,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step117887 : Forces 14 118 13 [1,9,0,4,0,8,0,6,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117888 : Forces 14 118 13 [1,9,12,4,0,8,0,6,7,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117889 : Forces 14 118 13 [1,9,0,4,12,8,0,6,7,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step117890 : Forces 14 118 13 [1,9,0,4,0,8,12,6,7,0,11,3,2] [] Required := by
  refine priced 9999 [(261,p 0xd9aa48d520528e29462649483c618830c2),(869,p 0x365a9229481e31482c418820c2),(87,p 0x1729491a314824418820c2)] ?_
  decide +kernel

theorem step117891 : Forces 14 118 13 [1,9,0,4,0,8,0,6,7,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71177 : Forces 14 118 12 [1,9,0,4,0,8,0,6,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step117887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117888⟩, True.intro⟩, step117889⟩, True.intro⟩, step117890⟩, True.intro⟩, True.intro⟩, step117891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37770 : Forces 14 118 11 [1,9,0,4,0,8,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step71172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71173⟩, True.intro⟩, step71174⟩, True.intro⟩, step71175⟩, True.intro⟩, True.intro⟩, step71176⟩, step71177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20356 : Forces 14 118 10 [1,9,0,4,0,8,0,6,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37770
  decide +kernel

theorem step20357 : Forces 14 118 10 [1,0,9,4,0,8,0,6,7,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step20358 : Forces 14 118 10 [1,0,0,4,9,8,0,6,7,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step20359 : Forces 14 118 10 [1,0,0,4,0,8,9,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x6db35491aa40a51c528c4c929089a3082),(1053,p 0x1b6ca52452903c62904922082)] ?_
  decide +kernel

theorem step20360 : Forces 14 118 10 [1,0,0,4,0,8,0,6,7,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x6cd5a86ad231682a49cc4482906962882),(416,p 0x366ad431692649cc3c72905922082),(417,p 0x1b316a2641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step20361 : Forces 14 118 10 [1,0,0,4,0,8,0,6,7,0,9,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step10823 : Forces 14 118 9 [1,0,0,4,0,8,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step20355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20356⟩, step20357⟩, True.intro⟩, step20358⟩, True.intro⟩, step20359⟩, True.intro⟩, True.intro⟩, step20360⟩, step20361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10824 : Forces 14 118 9 [1,0,0,4,0,0,8,6,7,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step10825 : Forces 14 118 9 [1,0,0,4,0,0,0,6,7,8,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0xd9ab50d5a462d05534482906962882),(416,p 0x6cd5a862d24d33c72905922082),(417,p 0x3662d44d13462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step10826 : Forces 14 118 9 [1,0,0,4,0,0,0,6,7,0,8,3,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step4624 : Forces 14 118 8 [1,0,0,4,0,0,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step10819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10820⟩, step10821⟩, True.intro⟩, step10822⟩, step10823⟩, step10824⟩, True.intro⟩, True.intro⟩, step10825⟩, step10826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4625 : Forces 14 118 8 [1,0,0,4,0,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a365a505534472906962882),(1,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step4626 : Forces 14 118 8 [1,0,0,4,0,0,0,6,0,0,7,3,2] [] Required := by
  refine priced 10000 [(446,p 0xdb66a505534482906962882),(358,p 0xdaa4a504d13462905922082),(446,p 0xdaa4a504d13462904922082),(89,p 0xaa64a5044f34529048a1082),(90,p 0xaa64a5044d2c529048a1082),(625,p 0x4a523cd14a50a1082)] ?_
  decide +kernel

theorem step4627 : Forces 14 118 8 [1,0,0,4,0,0,0,0,6,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa4975534472906962882),(2,p 0x36d94a4954d13c62904922082),(2,p 0x3652944d13c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20362 : Forces 14 118 10 [1,7,0,4,0,0,0,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step20363 : Forces 14 118 10 [1,7,9,4,0,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(196,p 0xdb66a925554d31ca40e51862883142),(502,p 0xdb66a925534cf18a40a51852882942),(391,p 0x36a94a4934cf3452902946),(531,p 0x6d529492679e294a),(391,p 0x65529492679e294a),(168,p 0x5d529492679a294a),(391,p 0x294a2679a294a),(167,p 0x294a1e318c)] ?_
  decide +kernel

theorem step20364 : Forces 14 118 10 [1,7,0,4,9,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 9996 [(65,p 0xdb66a925d54c931449883c618830c2),(523,p 0xdb66a925d54c8314398834518828c2),(392,p 0xdb66a925534c7314398834518828c2),(196,p 0xd5ac89e318c)] ?_
  decide +kernel

theorem step37771 : Forces 14 118 11 [1,7,0,4,0,9,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step37772 : Forces 14 118 11 [1,7,10,4,0,9,0,0,6,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35492aa92730f1ca40c51852882942),(833,p 0x1b6ca524aa641cc3462902946),(417,p 0xdaa52924d120e61a3148)] ?_
  decide +kernel

theorem step37773 : Forces 14 118 11 [1,7,0,4,10,9,0,0,6,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step71178 : Forces 14 118 12 [1,7,0,4,0,9,10,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step71179 : Forces 14 118 12 [1,7,11,4,0,9,10,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step71180 : Forces 14 118 12 [1,7,0,4,11,9,10,0,6,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x36d9aa49729071283094144a083c618830c2),(2,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step117892 : Forces 14 118 13 [1,7,0,4,0,9,10,11,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117893 : Forces 14 118 13 [1,7,12,4,0,9,10,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step117894 : Forces 14 118 13 [1,7,0,4,12,9,10,11,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step117895 : Forces 14 118 13 [1,7,0,4,0,9,10,11,6,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step117896 : Forces 14 118 13 [1,7,0,4,0,9,10,11,6,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71181 : Forces 14 118 12 [1,7,0,4,0,9,10,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step117892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117893⟩, True.intro⟩, step117894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117895⟩, step117896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71182 : Forces 14 118 12 [1,7,0,4,0,9,10,0,6,11,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x366ad435692a520e25061e394834518828c2),(208,p 0x366ad435692a520e25061e39482c418820c2),(625,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step117897 : Forces 14 118 13 [1,7,0,4,0,9,10,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117898 : Forces 14 118 13 [1,7,12,4,0,9,10,0,6,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117899 : Forces 14 118 13 [1,7,0,4,12,9,10,0,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152577 : Forces 14 118 14 [1,7,0,4,0,9,10,12,6,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152578 : Forces 14 118 14 [1,7,13,4,0,9,10,12,6,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x1729491a3148),(1,p 0x172949162948),(1,p 0x152949162948)] ?_
  decide +kernel

theorem step152579 : Forces 14 118 14 [1,7,0,4,13,9,10,12,6,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step152580 : Forces 14 118 14 [1,7,0,4,0,9,10,12,6,13,11,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step117900 : Forces 14 118 13 [1,7,0,4,0,9,10,12,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step152577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152578⟩, True.intro⟩, step152579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117901 : Forces 14 118 13 [1,7,0,4,0,9,10,0,6,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step71183 : Forces 14 118 12 [1,7,0,4,0,9,10,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step117897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117898⟩, True.intro⟩, step117899⟩, True.intro⟩, True.intro⟩, step117900⟩, True.intro⟩, step117901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37774 : Forces 14 118 11 [1,7,0,4,0,9,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71179⟩, True.intro⟩, step71180⟩, True.intro⟩, True.intro⟩, step71181⟩, True.intro⟩, step71182⟩, step71183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71184 : Forces 14 118 12 [1,7,0,4,0,9,0,10,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71185 : Forces 14 118 12 [1,7,11,4,0,9,0,10,6,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step71186 : Forces 14 118 12 [1,7,0,4,11,9,0,10,6,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117902 : Forces 14 118 13 [1,7,0,4,0,9,11,10,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117903 : Forces 14 118 13 [1,7,12,4,0,9,11,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step117904 : Forces 14 118 13 [1,7,0,4,12,9,11,10,6,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step117905 : Forces 14 118 13 [1,7,0,4,0,9,11,10,6,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step152581 : Forces 14 118 14 [1,7,0,4,0,9,11,10,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152582 : Forces 14 118 14 [1,7,13,4,0,9,11,10,6,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152583 : Forces 14 118 14 [1,7,0,4,13,9,11,10,6,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152584 : Forces 14 118 14 [1,7,0,4,0,9,11,10,6,13,12,3,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step117906 : Forces 14 118 13 [1,7,0,4,0,9,11,10,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step152581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152582⟩, True.intro⟩, step152583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71187 : Forces 14 118 12 [1,7,0,4,0,9,11,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step117902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117903⟩, True.intro⟩, step117904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117905⟩, step117906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71188 : Forces 14 118 12 [1,7,0,4,0,9,0,10,6,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step71189 : Forces 14 118 12 [1,7,0,4,0,9,0,10,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37775 : Forces 14 118 11 [1,7,0,4,0,9,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71185⟩, True.intro⟩, step71186⟩, True.intro⟩, step71187⟩, True.intro⟩, True.intro⟩, step71188⟩, step71189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37776 : Forces 14 118 11 [1,7,0,4,0,9,0,0,6,10,0,3,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a86ad26d528e622414834618830c2),(445,p 0x6cd5a86ad255524e61e394834518828c2),(222,p 0x6cd5a86ad255524e61e39482c418820c2),(222,p 0x366ad455320e61a314824418820c2),(222,p 0x2239ce)] ?_
  decide +kernel

theorem step71190 : Forces 14 118 12 [1,7,0,4,0,9,0,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step71191 : Forces 14 118 12 [1,7,11,4,0,9,0,0,6,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step71192 : Forces 14 118 12 [1,7,0,4,11,9,0,0,6,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117907 : Forces 14 118 13 [1,7,0,4,0,9,11,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117908 : Forces 14 118 13 [1,7,12,4,0,9,11,0,6,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step117909 : Forces 14 118 13 [1,7,0,4,12,9,11,0,6,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a34518828c2),(1,p 0xa5284210),(1,p 0x4210)] ?_
  decide +kernel

theorem step169605 : Forces 14 118 15 [1,7,0,4,0,9,11,12,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169606 : Forces 14 118 15 [1,7,14,4,0,9,11,12,6,0,10,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step169607 : Forces 14 118 15 [1,7,0,4,14,9,11,12,6,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169608 : Forces 14 118 15 [1,7,0,4,0,9,11,12,6,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152585 : Forces 14 118 14 [1,7,0,4,0,9,11,12,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step169605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169606⟩, True.intro⟩, step169607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117910 : Forces 14 118 13 [1,7,0,4,0,9,11,12,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152585
  decide +kernel

theorem step117911 : Forces 14 118 13 [1,7,0,4,0,9,11,0,6,12,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step71193 : Forces 14 118 12 [1,7,0,4,0,9,11,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step117907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117908⟩, True.intro⟩, step117909⟩, True.intro⟩, True.intro⟩, step117910⟩, True.intro⟩, step117911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117912 : Forces 14 118 13 [1,7,0,4,0,9,0,11,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117913 : Forces 14 118 13 [1,7,12,4,0,9,0,11,6,0,10,3,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce61a2948)] ?_
  decide +kernel

theorem step117914 : Forces 14 118 13 [1,7,0,4,12,9,0,11,6,0,10,3,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step169609 : Forces 14 118 15 [1,7,0,4,0,9,12,11,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169610 : Forces 14 118 15 [1,7,14,4,0,9,12,11,6,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step169611 : Forces 14 118 15 [1,7,0,4,14,9,12,11,6,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step169612 : Forces 14 118 15 [1,7,0,4,0,9,12,11,6,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152586 : Forces 14 118 14 [1,7,0,4,0,9,12,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step169609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169610⟩, True.intro⟩, step169611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117915 : Forces 14 118 13 [1,7,0,4,0,9,12,11,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152586
  decide +kernel

theorem step117916 : Forces 14 118 13 [1,7,0,4,0,9,0,11,6,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71194 : Forces 14 118 12 [1,7,0,4,0,9,0,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step117912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117913⟩, True.intro⟩, step117914⟩, True.intro⟩, step117915⟩, True.intro⟩, True.intro⟩, step117916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71195 : Forces 14 118 12 [1,7,0,4,0,9,0,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step37777 : Forces 14 118 11 [1,7,0,4,0,9,0,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step71190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71191⟩, True.intro⟩, step71192⟩, True.intro⟩, step71193⟩, step71194⟩, True.intro⟩, step71195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20365 : Forces 14 118 10 [1,7,0,4,0,9,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step37771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37772⟩, True.intro⟩, step37773⟩, True.intro⟩, step37774⟩, step37775⟩, True.intro⟩, step37776⟩, step37777⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
