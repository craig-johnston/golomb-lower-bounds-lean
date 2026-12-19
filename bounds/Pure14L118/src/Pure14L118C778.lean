import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10844 : Forces 14 118 9 [1,0,0,4,0,0,0,7,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a905534472906962882),(2,p 0x1b6ca52452904d13c62904922082),(2,p 0xd94a5113c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37814 : Forces 14 118 11 [1,8,0,4,0,0,0,7,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step37815 : Forces 14 118 11 [1,8,10,4,0,0,0,7,6,0,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6db2d4914a41344d18a40c51852882942),(527,p 0x1b6ca52452904d13452902946),(526,p 0x1b54a52452904d13452902946),(526,p 0x1b54a52452904cf2c52902946)] ?_
  decide +kernel

theorem step37816 : Forces 14 118 11 [1,8,0,4,10,0,0,7,6,0,0,3,2] [] Required := by
  refine priced 10003 [(103,p 0x6db35491aa4154c931449883c618830c2),(769,p 0x6db354916a4154c8314398834518828c2),(102,p 0x36a94a4933c631431882c418820c2),(257,p 0x6ad63c631818c6)] ?_
  decide +kernel

theorem step71286 : Forces 14 118 12 [1,8,0,4,0,10,0,7,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71287 : Forces 14 118 12 [1,8,11,4,0,10,0,7,6,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step71288 : Forces 14 118 12 [1,8,0,4,11,10,0,7,6,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step118011 : Forces 14 118 13 [1,8,0,4,0,10,11,7,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step118012 : Forces 14 118 13 [1,8,12,4,0,10,11,7,6,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step118013 : Forces 14 118 13 [1,8,0,4,12,10,11,7,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step118014 : Forces 14 118 13 [1,8,0,4,0,10,11,7,6,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step169637 : Forces 14 118 15 [1,8,0,4,0,10,11,7,6,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169638 : Forces 14 118 15 [1,8,14,4,0,10,11,7,6,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step169639 : Forces 14 118 15 [1,8,0,4,14,10,11,7,6,0,12,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step169640 : Forces 14 118 15 [1,8,0,4,0,10,11,7,6,14,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step152640 : Forces 14 118 14 [1,8,0,4,0,10,11,7,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step169637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169638⟩, True.intro⟩, step169639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118015 : Forces 14 118 13 [1,8,0,4,0,10,11,7,6,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step152640
  decide +kernel

theorem step71289 : Forces 14 118 12 [1,8,0,4,0,10,11,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step118011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118012⟩, True.intro⟩, step118013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118014⟩, step118015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71290 : Forces 14 118 12 [1,8,0,4,0,10,0,7,6,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step118016 : Forces 14 118 13 [1,8,0,4,0,10,0,7,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step118017 : Forces 14 118 13 [1,8,12,4,0,10,0,7,6,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step118018 : Forces 14 118 13 [1,8,0,4,12,10,0,7,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step178616 : Forces 14 118 16 [1,8,0,4,0,10,12,7,6,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178617 : Forces 14 118 16 [1,8,15,4,0,10,12,7,6,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step178618 : Forces 14 118 16 [1,8,0,4,15,10,12,7,6,0,11,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step178619 : Forces 14 118 16 [1,8,0,4,0,10,12,7,6,15,11,3,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step169641 : Forces 14 118 15 [1,8,0,4,0,10,12,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step178616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178617⟩, True.intro⟩, step178618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152641 : Forces 14 118 14 [1,8,0,4,0,10,12,7,6,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169641
  decide +kernel

theorem step118019 : Forces 14 118 13 [1,8,0,4,0,10,12,7,6,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step152641
  decide +kernel

theorem step118020 : Forces 14 118 13 [1,8,0,4,0,10,0,7,6,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71291 : Forces 14 118 12 [1,8,0,4,0,10,0,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step118016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118017⟩, True.intro⟩, step118018⟩, True.intro⟩, step118019⟩, True.intro⟩, True.intro⟩, step118020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37817 : Forces 14 118 11 [1,8,0,4,0,10,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71287⟩, True.intro⟩, step71288⟩, True.intro⟩, step71289⟩, True.intro⟩, True.intro⟩, step71290⟩, step71291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71292 : Forces 14 118 12 [1,8,0,4,0,0,10,7,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71293 : Forces 14 118 12 [1,8,11,4,0,0,10,7,6,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step71294 : Forces 14 118 12 [1,8,0,4,11,0,10,7,6,0,0,3,2] [] Required := by
  refine priced 10002 [(157,p 0x36d9aa48c520528e4c9314418834518828c2),(709,p 0x36d9aa48b520528e4c8314398834518828c2),(158,p 0xdaa529244631431882c418820c2),(236,p 0x1ab58631818c6)] ?_
  decide +kernel

theorem step118021 : Forces 14 118 13 [1,8,0,4,0,11,10,7,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step118022 : Forces 14 118 13 [1,8,12,4,0,11,10,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step118023 : Forces 14 118 13 [1,8,0,4,12,11,10,7,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step118024 : Forces 14 118 13 [1,8,0,4,0,11,10,7,6,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step118025 : Forces 14 118 13 [1,8,0,4,0,11,10,7,6,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71295 : Forces 14 118 12 [1,8,0,4,0,11,10,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step118021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118022⟩, True.intro⟩, step118023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118024⟩, step118025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71296 : Forces 14 118 12 [1,8,0,4,0,0,10,7,6,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step118026 : Forces 14 118 13 [1,8,0,4,0,0,10,7,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step118027 : Forces 14 118 13 [1,8,12,4,0,0,10,7,6,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step118028 : Forces 14 118 13 [1,8,0,4,12,0,10,7,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step178620 : Forces 14 118 16 [1,8,0,4,0,12,10,7,6,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178621 : Forces 14 118 16 [1,8,15,4,0,12,10,7,6,0,11,3,2] [] Required := by
  refine collision 1 3 6 9 23 ?_
  decide +kernel

theorem step178622 : Forces 14 118 16 [1,8,0,4,15,12,10,7,6,0,11,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520528e34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step178623 : Forces 14 118 16 [1,8,0,4,0,12,10,7,6,15,11,3,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step169642 : Forces 14 118 15 [1,8,0,4,0,12,10,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step178620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178621⟩, True.intro⟩, step178622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152642 : Forces 14 118 14 [1,8,0,4,0,12,10,7,6,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169642
  decide +kernel

theorem step118029 : Forces 14 118 13 [1,8,0,4,0,12,10,7,6,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step152642
  decide +kernel

theorem step118030 : Forces 14 118 13 [1,8,0,4,0,0,10,7,6,12,11,3,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step71297 : Forces 14 118 12 [1,8,0,4,0,0,10,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step118026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118027⟩, True.intro⟩, step118028⟩, step118029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37818 : Forces 14 118 11 [1,8,0,4,0,0,10,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71293⟩, True.intro⟩, step71294⟩, step71295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71296⟩, step71297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37819 : Forces 14 118 11 [1,8,0,4,0,0,0,7,6,10,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad231682aaa2394834518828c2),(370,p 0x1b316a2689a31482c418820c2)] ?_
  decide +kernel

theorem step37820 : Forces 14 118 11 [1,8,0,4,0,0,0,7,6,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step20379 : Forces 14 118 10 [1,8,0,4,0,0,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step37814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37815⟩, True.intro⟩, step37816⟩, step37817⟩, step37818⟩, True.intro⟩, True.intro⟩, step37819⟩, step37820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10845 : Forces 14 118 9 [1,8,0,4,0,0,0,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20379
  decide +kernel

theorem step10846 : Forces 14 118 9 [1,0,8,4,0,0,0,7,6,0,0,3,2] [] Required := by
  refine priced 10003 [(560,p 0xdb66a922d482a9a2394818a3162882),(130,p 0xdb66a922d482a99e314818a3162882),(517,p 0xdae529229482689a294814a3122082),(259,p 0x36529444f18a50e1882),(86,p 0xd94a50d14a50e1882)] ?_
  decide +kernel

theorem step10847 : Forces 14 118 9 [1,0,0,4,8,0,0,7,6,0,0,3,2] [] Required := by
  refine priced 10000 [(139,p 0xdb66a9235482a992628931079a3082),(8,p 0xdb66a9231482a990628831069a3082),(726,p 0xdb66a922d482a99062873106962882),(8,p 0xdb66a922d482699062873106962882),(31,p 0xd94a5133463145922082),(270,p 0x6ad644631848a1082)] ?_
  decide +kernel

theorem step20380 : Forces 14 118 10 [1,0,0,4,0,8,0,7,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step71298 : Forces 14 118 12 [1,9,0,4,0,8,0,7,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71299 : Forces 14 118 12 [1,9,11,4,0,8,0,7,6,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step71300 : Forces 14 118 12 [1,9,0,4,11,8,0,7,6,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step71301 : Forces 14 118 12 [1,9,0,4,0,8,11,7,6,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x36d9aa48d5205a8e29462649483c618830c2),(2,p 0xdb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step71302 : Forces 14 118 12 [1,9,0,4,0,8,0,7,6,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step118031 : Forces 14 118 13 [1,9,0,4,0,8,0,7,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step118032 : Forces 14 118 13 [1,9,12,4,0,8,0,7,6,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step118033 : Forces 14 118 13 [1,9,0,4,12,8,0,7,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118034 : Forces 14 118 13 [1,9,0,4,0,8,12,7,6,0,11,3,2] [] Required := by
  refine priced 9999 [(345,p 0xd9aa48d5205a8e29462649483c618830c2),(689,p 0x365a9229481e31482c418820c2),(690,p 0x18c6)] ?_
  decide +kernel

theorem step118035 : Forces 14 118 13 [1,9,0,4,0,8,0,7,6,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71303 : Forces 14 118 12 [1,9,0,4,0,8,0,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step118031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118032⟩, True.intro⟩, step118033⟩, True.intro⟩, step118034⟩, True.intro⟩, True.intro⟩, step118035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37821 : Forces 14 118 11 [1,9,0,4,0,8,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71299⟩, True.intro⟩, step71300⟩, True.intro⟩, step71301⟩, True.intro⟩, True.intro⟩, step71302⟩, step71303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20381 : Forces 14 118 10 [1,9,0,4,0,8,0,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37821
  decide +kernel

theorem step20382 : Forces 14 118 10 [1,0,9,4,0,8,0,7,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step20383 : Forces 14 118 10 [1,0,0,4,9,8,0,7,6,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step20384 : Forces 14 118 10 [1,0,0,4,0,8,9,7,6,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x6db35491aa40a51c528c4c929089a3082),(1053,p 0x1b6ca52452903c62904922082)] ?_
  decide +kernel

theorem step20385 : Forces 14 118 10 [1,0,0,4,0,8,0,7,6,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x6cd5a86ad231682a49cc4482906962882),(416,p 0x366ad431692649cc3c72905922082),(417,p 0x1b316a2641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step20386 : Forces 14 118 10 [1,0,0,4,0,8,0,7,6,0,9,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step10848 : Forces 14 118 9 [1,0,0,4,0,8,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step20380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20381⟩, step20382⟩, True.intro⟩, step20383⟩, True.intro⟩, step20384⟩, True.intro⟩, True.intro⟩, step20385⟩, step20386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10849 : Forces 14 118 9 [1,0,0,4,0,0,8,7,6,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step10850 : Forces 14 118 9 [1,0,0,4,0,0,0,7,6,8,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0xd9ab50d5a462d05534482906962882),(416,p 0x6cd5a862d24d33c72905922082),(417,p 0x3662d44d13462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step10851 : Forces 14 118 9 [1,0,0,4,0,0,0,7,6,0,8,3,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step4633 : Forces 14 118 8 [1,0,0,4,0,0,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step10844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10845⟩, step10846⟩, True.intro⟩, step10847⟩, step10848⟩, step10849⟩, True.intro⟩, True.intro⟩, step10850⟩, step10851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4634 : Forces 14 118 8 [1,0,0,4,0,0,0,0,6,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a1ab4975534472906962882),(1,p 0xd9ab5154d13c62904922082)] ?_
  decide +kernel

theorem step4635 : Forces 14 118 8 [1,0,0,4,0,0,0,0,6,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa4975534472906962882),(1,p 0xd9aa4954d33c62905922082),(3,p 0x44f34529438a1082)] ?_
  decide +kernel

theorem step2052 : Forces 14 118 7 [1,0,0,4,0,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46d75534472906962882),(1,p 0x366ad45554d13c62904922082)] ?_
  decide +kernel

theorem step2053 : Forces 14 118 7 [1,0,0,4,0,0,0,0,0,0,6,3,2] [] Required := by
  refine priced 9998 [(318,p 0x1b6db5534482906962882),(32,p 0x1b6d74d34472906962882),(860,p 0x1b5d34d13c62905922082),(32,p 0x154d344d2c529048a1082),(191,p 0x154d33cd2c529048a1082),(32,p 0x154d13cd2c529038a1082),(127,p 0x154d13cd14a50a1082),(32,p 0x4d13cd14a50a1082),(605,p 0x1344f18c60a1082)] ?_
  decide +kernel

theorem step2054 : Forces 14 118 7 [1,0,0,0,4,0,0,0,0,0,0,3,2] [6] Required := by
  refine priced 58 [(4,p 0x6db6d755320c51e6962882),(2,p 0x6db5554d11cc51a4922082),(2,p 0x6d54d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10852 : Forces 14 118 9 [1,6,0,0,4,0,0,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa990628f34518828c2),(2,p 0x36daaaa688e628d24418820c2),(2,p 0x36aa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step20387 : Forces 14 118 10 [1,6,8,0,4,0,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d54c831478c41852082902),(2,p 0x1b6d555344731468841842082102),(2,p 0x1b5534d13c63142108)] ?_
  decide +kernel

theorem step20388 : Forces 14 118 10 [1,6,8,9,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db6baa99062873103186),(2,p 0x1b6d55534473143188),(2,p 0xdaa9a689e318a)] ?_
  decide +kernel

theorem step20389 : Forces 14 118 10 [1,6,8,0,4,9,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0xdb6daa992730839478c41862083102),(3077,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step37822 : Forces 14 118 11 [1,6,8,0,4,0,9,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step37823 : Forces 14 118 11 [1,6,8,10,4,0,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step37824 : Forces 14 118 11 [1,6,8,0,4,10,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step71304 : Forces 14 118 12 [1,6,8,0,4,0,9,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step71305 : Forces 14 118 12 [1,6,8,11,4,0,9,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step71306 : Forces 14 118 12 [1,6,8,0,4,11,9,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118036 : Forces 14 118 13 [1,6,8,0,4,0,9,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118037 : Forces 14 118 13 [1,6,8,12,4,0,9,10,11,0,0,3,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step118038 : Forces 14 118 13 [1,6,8,0,4,12,9,10,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152643 : Forces 14 118 14 [1,6,8,0,4,0,9,10,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152644 : Forces 14 118 14 [1,6,8,13,4,0,9,10,11,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step183828 : Forces 14 118 17 [1,6,8,0,4,13,9,10,11,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183829 : Forces 14 118 17 [1,6,8,16,4,13,9,10,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step183830 : Forces 14 118 17 [1,6,8,0,4,13,9,10,11,12,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178624 : Forces 14 118 16 [1,6,8,0,4,13,9,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step183828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169643 : Forces 14 118 15 [1,6,8,0,4,13,9,10,11,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178624
  decide +kernel

theorem step152645 : Forces 14 118 14 [1,6,8,0,4,13,9,10,11,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169643
  decide +kernel

theorem step152646 : Forces 14 118 14 [1,6,8,0,4,0,9,10,11,12,13,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step118039 : Forces 14 118 13 [1,6,8,0,4,0,9,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step152643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152644⟩, True.intro⟩, step152645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118040 : Forces 14 118 13 [1,6,8,0,4,0,9,10,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71307 : Forces 14 118 12 [1,6,8,0,4,0,9,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step118036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118037⟩, True.intro⟩, step118038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118039⟩, step118040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118041 : Forces 14 118 13 [1,6,8,0,4,0,9,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118042 : Forces 14 118 13 [1,6,8,12,4,0,9,10,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step152647 : Forces 14 118 14 [1,6,8,0,4,12,9,10,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152648 : Forces 14 118 14 [1,6,8,13,4,12,9,10,0,11,0,3,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step185865 : Forces 14 118 18 [1,6,8,0,4,12,9,10,13,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185866 : Forces 14 118 18 [1,6,8,17,4,12,9,10,13,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step185867 : Forces 14 118 18 [1,6,8,0,4,12,9,10,13,11,17,3,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step183831 : Forces 14 118 17 [1,6,8,0,4,12,9,10,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step185865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178625 : Forces 14 118 16 [1,6,8,0,4,12,9,10,13,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183831
  decide +kernel

theorem step169644 : Forces 14 118 15 [1,6,8,0,4,12,9,10,13,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178625
  decide +kernel

theorem step152649 : Forces 14 118 14 [1,6,8,0,4,12,9,10,13,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169644
  decide +kernel

theorem step152650 : Forces 14 118 14 [1,6,8,0,4,12,9,10,0,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118043 : Forces 14 118 13 [1,6,8,0,4,12,9,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step152647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152649⟩, True.intro⟩, step152650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152651 : Forces 14 118 14 [1,6,8,0,4,0,9,10,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152652 : Forces 14 118 14 [1,6,8,13,4,0,9,10,12,11,0,3,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step152653 : Forces 14 118 14 [1,6,8,0,4,13,9,10,12,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step185868 : Forces 14 118 18 [1,6,8,0,4,0,9,10,12,11,13,3,2] [17] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step185869 : Forces 14 118 18 [1,6,8,17,4,0,9,10,12,11,13,3,2] [] Required := by
  refine collision 2 5 9 13 29 ?_
  decide +kernel

theorem step185870 : Forces 14 118 18 [1,6,8,0,4,17,9,10,12,11,13,3,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step183832 : Forces 14 118 17 [1,6,8,0,4,0,9,10,12,11,13,3,2] [] Required := by
  refine splitGap ?_ step185868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185869⟩, True.intro⟩, step185870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178626 : Forces 14 118 16 [1,6,8,0,4,0,9,10,12,11,13,3,2] [] Required := by
  refine advance 10 12 ?_ step183832
  decide +kernel

theorem step169645 : Forces 14 118 15 [1,6,8,0,4,0,9,10,12,11,13,3,2] [] Required := by
  refine advance 0 3 ?_ step178626
  decide +kernel

theorem step152654 : Forces 14 118 14 [1,6,8,0,4,0,9,10,12,11,13,3,2] [] Required := by
  refine advance 1 3 ?_ step169645
  decide +kernel

theorem step118044 : Forces 14 118 13 [1,6,8,0,4,0,9,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152652⟩, True.intro⟩, step152653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118045 : Forces 14 118 13 [1,6,8,0,4,0,9,10,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71308 : Forces 14 118 12 [1,6,8,0,4,0,9,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118042⟩, True.intro⟩, step118043⟩, True.intro⟩, True.intro⟩, step118044⟩, True.intro⟩, step118045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71309 : Forces 14 118 12 [1,6,8,0,4,0,9,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37825 : Forces 14 118 11 [1,6,8,0,4,0,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71305⟩, True.intro⟩, step71306⟩, True.intro⟩, True.intro⟩, step71307⟩, step71308⟩, step71309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71310 : Forces 14 118 12 [1,6,8,0,4,0,9,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step71311 : Forces 14 118 12 [1,6,8,11,4,0,9,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step71312 : Forces 14 118 12 [1,6,8,0,4,11,9,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118046 : Forces 14 118 13 [1,6,8,0,4,0,9,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118047 : Forces 14 118 13 [1,6,8,12,4,0,9,11,10,0,0,3,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step118048 : Forces 14 118 13 [1,6,8,0,4,12,9,11,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152655 : Forces 14 118 14 [1,6,8,0,4,0,9,11,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152656 : Forces 14 118 14 [1,6,8,13,4,0,9,11,10,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step152657 : Forces 14 118 14 [1,6,8,0,4,13,9,11,10,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step152658 : Forces 14 118 14 [1,6,8,0,4,0,9,11,10,12,13,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step118049 : Forces 14 118 13 [1,6,8,0,4,0,9,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step152655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152656⟩, True.intro⟩, step152657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118050 : Forces 14 118 13 [1,6,8,0,4,0,9,11,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71313 : Forces 14 118 12 [1,6,8,0,4,0,9,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step118046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118047⟩, True.intro⟩, step118048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118049⟩, step118050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118051 : Forces 14 118 13 [1,6,8,0,4,0,9,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118052 : Forces 14 118 13 [1,6,8,12,4,0,9,0,10,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step118053 : Forces 14 118 13 [1,6,8,0,4,12,9,0,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step118054 : Forces 14 118 13 [1,6,8,0,4,0,9,12,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118055 : Forces 14 118 13 [1,6,8,0,4,0,9,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71314 : Forces 14 118 12 [1,6,8,0,4,0,9,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step118051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118052⟩, True.intro⟩, step118053⟩, True.intro⟩, step118054⟩, True.intro⟩, True.intro⟩, step118055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71315 : Forces 14 118 12 [1,6,8,0,4,0,9,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37826 : Forces 14 118 11 [1,6,8,0,4,0,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71311⟩, True.intro⟩, step71312⟩, True.intro⟩, step71313⟩, True.intro⟩, step71314⟩, step71315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71316 : Forces 14 118 12 [1,6,8,0,4,0,9,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step71317 : Forces 14 118 12 [1,6,8,11,4,0,9,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step71318 : Forces 14 118 12 [1,6,8,0,4,11,9,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118056 : Forces 14 118 13 [1,6,8,0,4,0,9,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118057 : Forces 14 118 13 [1,6,8,12,4,0,9,11,0,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step152659 : Forces 14 118 14 [1,6,8,0,4,12,9,11,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152660 : Forces 14 118 14 [1,6,8,13,4,12,9,11,0,10,0,3,2] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step185871 : Forces 14 118 18 [1,6,8,0,4,12,9,11,13,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185872 : Forces 14 118 18 [1,6,8,17,4,12,9,11,13,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step185873 : Forces 14 118 18 [1,6,8,0,4,12,9,11,13,10,17,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step183833 : Forces 14 118 17 [1,6,8,0,4,12,9,11,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step185871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178627 : Forces 14 118 16 [1,6,8,0,4,12,9,11,13,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183833
  decide +kernel

theorem step169646 : Forces 14 118 15 [1,6,8,0,4,12,9,11,13,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178627
  decide +kernel

theorem step152661 : Forces 14 118 14 [1,6,8,0,4,12,9,11,13,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169646
  decide +kernel

theorem step152662 : Forces 14 118 14 [1,6,8,0,4,12,9,11,0,10,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118058 : Forces 14 118 13 [1,6,8,0,4,12,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step152659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152661⟩, True.intro⟩, step152662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152663 : Forces 14 118 14 [1,6,8,0,4,0,9,11,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152664 : Forces 14 118 14 [1,6,8,13,4,0,9,11,12,10,0,3,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step152665 : Forces 14 118 14 [1,6,8,0,4,13,9,11,12,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step152666 : Forces 14 118 14 [1,6,8,0,4,0,9,11,12,10,13,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step118059 : Forces 14 118 13 [1,6,8,0,4,0,9,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step152663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152664⟩, True.intro⟩, step152665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118060 : Forces 14 118 13 [1,6,8,0,4,0,9,11,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71319 : Forces 14 118 12 [1,6,8,0,4,0,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step118056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118057⟩, True.intro⟩, step118058⟩, True.intro⟩, True.intro⟩, step118059⟩, True.intro⟩, step118060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118061 : Forces 14 118 13 [1,6,8,0,4,0,9,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118062 : Forces 14 118 13 [1,6,8,12,4,0,9,0,11,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step118063 : Forces 14 118 13 [1,6,8,0,4,12,9,0,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step118064 : Forces 14 118 13 [1,6,8,0,4,0,9,12,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118065 : Forces 14 118 13 [1,6,8,0,4,0,9,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71320 : Forces 14 118 12 [1,6,8,0,4,0,9,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step118061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118062⟩, True.intro⟩, step118063⟩, True.intro⟩, step118064⟩, True.intro⟩, True.intro⟩, step118065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71321 : Forces 14 118 12 [1,6,8,0,4,0,9,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37827 : Forces 14 118 11 [1,6,8,0,4,0,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71317⟩, True.intro⟩, step71318⟩, True.intro⟩, step71319⟩, step71320⟩, True.intro⟩, step71321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37828 : Forces 14 118 11 [1,6,8,0,4,0,9,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20390 : Forces 14 118 10 [1,6,8,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37823⟩, True.intro⟩, step37824⟩, True.intro⟩, step37825⟩, step37826⟩, step37827⟩, step37828⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
