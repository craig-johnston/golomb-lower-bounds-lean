import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39749 : Forces 14 118 11 [1,6,0,0,0,8,0,4,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step76119 : Forces 14 118 12 [1,6,10,0,0,8,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step124004 : Forces 14 118 13 [1,6,10,11,0,8,0,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step171551 : Forces 14 118 15 [1,6,10,11,12,8,0,4,9,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171552 : Forces 14 118 15 [1,6,10,11,12,8,14,4,9,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step171553 : Forces 14 118 15 [1,6,10,11,12,8,0,4,9,14,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step171554 : Forces 14 118 15 [1,6,10,11,12,8,0,4,9,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step156211 : Forces 14 118 14 [1,6,10,11,12,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step171551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171552⟩, True.intro⟩, True.intro⟩, step171553⟩, step171554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124005 : Forces 14 118 13 [1,6,10,11,12,8,0,4,9,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step156211
  decide +kernel

theorem step124006 : Forces 14 118 13 [1,6,10,11,0,8,12,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124007 : Forces 14 118 13 [1,6,10,11,0,8,0,4,9,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step124008 : Forces 14 118 13 [1,6,10,11,0,8,0,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76120 : Forces 14 118 12 [1,6,10,11,0,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step124004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124005⟩, True.intro⟩, step124006⟩, True.intro⟩, True.intro⟩, step124007⟩, step124008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124009 : Forces 14 118 13 [1,6,10,0,11,8,0,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step171555 : Forces 14 118 15 [1,6,10,12,11,8,0,4,9,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171556 : Forces 14 118 15 [1,6,10,12,11,8,14,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step171557 : Forces 14 118 15 [1,6,10,12,11,8,0,4,9,14,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step171558 : Forces 14 118 15 [1,6,10,12,11,8,0,4,9,0,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step156212 : Forces 14 118 14 [1,6,10,12,11,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step171555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171556⟩, True.intro⟩, True.intro⟩, step171557⟩, step171558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124010 : Forces 14 118 13 [1,6,10,12,11,8,0,4,9,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step156212
  decide +kernel

theorem step124011 : Forces 14 118 13 [1,6,10,0,11,8,12,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124012 : Forces 14 118 13 [1,6,10,0,11,8,0,4,9,12,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939478c41852082902),(104,p 0x1b356a1ab48d5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step124013 : Forces 14 118 13 [1,6,10,0,11,8,0,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76121 : Forces 14 118 12 [1,6,10,0,11,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step124009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124010⟩, True.intro⟩, True.intro⟩, step124011⟩, True.intro⟩, True.intro⟩, step124012⟩, step124013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76122 : Forces 14 118 12 [1,6,10,0,0,8,11,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(435,p 0x36d9aa48d520528e29462678e41862083102),(435,p 0xdb2529229481e58841842082102),(869,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step124014 : Forces 14 118 13 [1,6,10,0,0,8,0,4,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step124015 : Forces 14 118 13 [1,6,10,12,0,8,0,4,9,11,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(1,p 0xd98b51320e61a2948)] ?_
  decide +kernel

theorem step124016 : Forces 14 118 13 [1,6,10,0,12,8,0,4,9,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step124017 : Forces 14 118 13 [1,6,10,0,0,8,12,4,9,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step124018 : Forces 14 118 13 [1,6,10,0,0,8,0,4,9,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76123 : Forces 14 118 12 [1,6,10,0,0,8,0,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step124014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124015⟩, step124016⟩, True.intro⟩, step124017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76124 : Forces 14 118 12 [1,6,10,0,0,8,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39750 : Forces 14 118 11 [1,6,10,0,0,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76120⟩, step76121⟩, True.intro⟩, step76122⟩, True.intro⟩, True.intro⟩, step76123⟩, step76124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76125 : Forces 14 118 12 [1,6,0,10,0,8,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step124019 : Forces 14 118 13 [1,6,11,10,0,8,0,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step124020 : Forces 14 118 13 [1,6,11,10,12,8,0,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c8),(370,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step124021 : Forces 14 118 13 [1,6,11,10,0,8,12,4,9,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xdb6529229481e3148),(1,p 0xdaa529229481a3148)] ?_
  decide +kernel

theorem step124022 : Forces 14 118 13 [1,6,11,10,0,8,0,4,9,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step124023 : Forces 14 118 13 [1,6,11,10,0,8,0,4,9,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76126 : Forces 14 118 12 [1,6,11,10,0,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step124019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124020⟩, True.intro⟩, step124021⟩, True.intro⟩, True.intro⟩, step124022⟩, step124023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76127 : Forces 14 118 12 [1,6,0,10,11,8,0,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step124024 : Forces 14 118 13 [1,6,0,10,0,8,11,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step124025 : Forces 14 118 13 [1,6,12,10,0,8,11,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step124026 : Forces 14 118 13 [1,6,0,10,12,8,11,4,9,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step124027 : Forces 14 118 13 [1,6,0,10,0,8,11,4,9,12,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step124028 : Forces 14 118 13 [1,6,0,10,0,8,11,4,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76128 : Forces 14 118 12 [1,6,0,10,0,8,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step124024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124025⟩, True.intro⟩, step124026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124027⟩, step124028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76129 : Forces 14 118 12 [1,6,0,10,0,8,0,4,9,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step124029 : Forces 14 118 13 [1,6,0,10,0,8,0,4,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step124030 : Forces 14 118 13 [1,6,12,10,0,8,0,4,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step179719 : Forces 14 118 16 [1,6,0,10,12,8,0,4,9,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179720 : Forces 14 118 16 [1,6,15,10,12,8,0,4,9,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step186168 : Forces 14 118 18 [1,6,0,10,12,8,15,4,9,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186169 : Forces 14 118 18 [1,6,17,10,12,8,15,4,9,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step186170 : Forces 14 118 18 [1,6,0,10,12,8,15,4,9,17,11,3,2] [] Required := by
  refine collision 6 9 9 11 28 ?_
  decide +kernel

theorem step184310 : Forces 14 118 17 [1,6,0,10,12,8,15,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step186168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179721 : Forces 14 118 16 [1,6,0,10,12,8,15,4,9,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184310
  decide +kernel

theorem step179722 : Forces 14 118 16 [1,6,0,10,12,8,0,4,9,15,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x4c939841ca2c518820c2)] ?_
  decide +kernel

theorem step171559 : Forces 14 118 15 [1,6,0,10,12,8,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step179719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179721⟩, True.intro⟩, True.intro⟩, step179722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156213 : Forces 14 118 14 [1,6,0,10,12,8,0,4,9,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171559
  decide +kernel

theorem step124031 : Forces 14 118 13 [1,6,0,10,12,8,0,4,9,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step156213
  decide +kernel

theorem step124032 : Forces 14 118 13 [1,6,0,10,0,8,12,4,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step124033 : Forces 14 118 13 [1,6,0,10,0,8,0,4,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step76130 : Forces 14 118 12 [1,6,0,10,0,8,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step124029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124030⟩, True.intro⟩, step124031⟩, True.intro⟩, step124032⟩, True.intro⟩, True.intro⟩, step124033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39751 : Forces 14 118 11 [1,6,0,10,0,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76126⟩, True.intro⟩, step76127⟩, True.intro⟩, step76128⟩, True.intro⟩, True.intro⟩, step76129⟩, step76130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76131 : Forces 14 118 12 [1,6,0,0,10,8,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step76132 : Forces 14 118 12 [1,6,11,0,10,8,0,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step76133 : Forces 14 118 12 [1,6,0,11,10,8,0,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step76134 : Forces 14 118 12 [1,6,0,0,10,8,11,4,9,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step76135 : Forces 14 118 12 [1,6,0,0,10,8,0,4,9,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step124034 : Forces 14 118 13 [1,6,0,0,10,8,0,4,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step124035 : Forces 14 118 13 [1,6,12,0,10,8,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124036 : Forces 14 118 13 [1,6,0,12,10,8,0,4,9,0,11,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(238,p 0xa52841ce24318818c2),(477,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step124037 : Forces 14 118 13 [1,6,0,0,10,8,12,4,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step124038 : Forces 14 118 13 [1,6,0,0,10,8,0,4,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step76136 : Forces 14 118 12 [1,6,0,0,10,8,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step124034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124035⟩, step124036⟩, True.intro⟩, True.intro⟩, step124037⟩, True.intro⟩, True.intro⟩, step124038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39752 : Forces 14 118 11 [1,6,0,0,10,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76132⟩, step76133⟩, True.intro⟩, True.intro⟩, step76134⟩, True.intro⟩, True.intro⟩, step76135⟩, step76136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39753 : Forces 14 118 11 [1,6,0,0,0,8,10,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa40a51c528c4d134518828c2),(416,p 0x1b6ca52452903cd24418820c2),(834,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step39754 : Forces 14 118 11 [1,6,0,0,0,8,0,4,9,10,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x6cd5a86ad235682a51cc4d134518828c2),(277,p 0x6cd5a86ad235682a51cc44d34518828c2),(556,p 0x1218c6)] ?_
  decide +kernel

theorem step39755 : Forces 14 118 11 [1,6,0,0,0,8,0,4,9,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21323 : Forces 14 118 10 [1,6,0,0,0,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39750⟩, step39751⟩, step39752⟩, True.intro⟩, step39753⟩, True.intro⟩, True.intro⟩, step39754⟩, step39755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39756 : Forces 14 118 11 [1,6,0,0,0,8,0,4,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step76137 : Forces 14 118 12 [1,6,10,0,0,8,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step124039 : Forces 14 118 13 [1,6,10,11,0,8,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step124040 : Forces 14 118 13 [1,6,10,11,12,8,0,4,0,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step124041 : Forces 14 118 13 [1,6,10,11,0,8,12,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124042 : Forces 14 118 13 [1,6,10,11,0,8,0,4,12,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step124043 : Forces 14 118 13 [1,6,10,11,0,8,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76138 : Forces 14 118 12 [1,6,10,11,0,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124040⟩, True.intro⟩, step124041⟩, True.intro⟩, step124042⟩, True.intro⟩, step124043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124044 : Forces 14 118 13 [1,6,10,0,11,8,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step156214 : Forces 14 118 14 [1,6,10,12,11,8,0,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step156215 : Forces 14 118 14 [1,6,10,12,11,8,13,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step156216 : Forces 14 118 14 [1,6,10,12,11,8,0,4,13,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step156217 : Forces 14 118 14 [1,6,10,12,11,8,0,4,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124045 : Forces 14 118 13 [1,6,10,12,11,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156215⟩, True.intro⟩, step156216⟩, True.intro⟩, step156217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124046 : Forces 14 118 13 [1,6,10,0,11,8,12,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124047 : Forces 14 118 13 [1,6,10,0,11,8,0,4,12,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124048 : Forces 14 118 13 [1,6,10,0,11,8,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76139 : Forces 14 118 12 [1,6,10,0,11,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124045⟩, True.intro⟩, True.intro⟩, step124046⟩, True.intro⟩, step124047⟩, True.intro⟩, step124048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124049 : Forces 14 118 13 [1,6,10,0,0,8,11,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step124050 : Forces 14 118 13 [1,6,10,12,0,8,11,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c4462902946),(834,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step156218 : Forces 14 118 14 [1,6,10,0,12,8,11,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156219 : Forces 14 118 14 [1,6,10,13,12,8,11,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step156220 : Forces 14 118 14 [1,6,10,0,12,8,11,4,13,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step156221 : Forces 14 118 14 [1,6,10,0,12,8,11,4,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124051 : Forces 14 118 13 [1,6,10,0,12,8,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156220⟩, True.intro⟩, step156221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124052 : Forces 14 118 13 [1,6,10,0,0,8,11,4,12,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124053 : Forces 14 118 13 [1,6,10,0,0,8,11,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76140 : Forces 14 118 12 [1,6,10,0,0,8,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124050⟩, step124051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124052⟩, True.intro⟩, step124053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124054 : Forces 14 118 13 [1,6,10,0,0,8,0,4,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step156222 : Forces 14 118 14 [1,6,10,12,0,8,0,4,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step156223 : Forces 14 118 14 [1,6,10,12,13,8,0,4,11,9,0,3,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c8),(208,p 0xd9ab50d5a46ad054939841ca)] ?_
  decide +kernel

theorem step156224 : Forces 14 118 14 [1,6,10,12,0,8,13,4,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step156225 : Forces 14 118 14 [1,6,10,12,0,8,0,4,11,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124055 : Forces 14 118 13 [1,6,10,12,0,8,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step156222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156223⟩, True.intro⟩, step156224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124056 : Forces 14 118 13 [1,6,10,0,12,8,0,4,11,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step124057 : Forces 14 118 13 [1,6,10,0,0,8,12,4,11,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step124058 : Forces 14 118 13 [1,6,10,0,0,8,0,4,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76141 : Forces 14 118 12 [1,6,10,0,0,8,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step124054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124055⟩, step124056⟩, True.intro⟩, step124057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76142 : Forces 14 118 12 [1,6,10,0,0,8,0,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39757 : Forces 14 118 11 [1,6,10,0,0,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76138⟩, step76139⟩, True.intro⟩, step76140⟩, True.intro⟩, step76141⟩, True.intro⟩, step76142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76143 : Forces 14 118 12 [1,6,0,10,0,8,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step124059 : Forces 14 118 13 [1,6,11,10,0,8,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step124060 : Forces 14 118 13 [1,6,11,10,12,8,0,4,0,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step156226 : Forces 14 118 14 [1,6,11,10,0,8,12,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step156227 : Forces 14 118 14 [1,6,11,10,13,8,12,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step156228 : Forces 14 118 14 [1,6,11,10,0,8,12,4,13,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step156229 : Forces 14 118 14 [1,6,11,10,0,8,12,4,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124061 : Forces 14 118 13 [1,6,11,10,0,8,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156228⟩, True.intro⟩, step156229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124062 : Forces 14 118 13 [1,6,11,10,0,8,0,4,12,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step124063 : Forces 14 118 13 [1,6,11,10,0,8,0,4,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76144 : Forces 14 118 12 [1,6,11,10,0,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124060⟩, True.intro⟩, step124061⟩, True.intro⟩, step124062⟩, True.intro⟩, step124063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124064 : Forces 14 118 13 [1,6,0,10,11,8,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124065 : Forces 14 118 13 [1,6,12,10,11,8,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step124066 : Forces 14 118 13 [1,6,0,10,11,8,12,4,0,9,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step124067 : Forces 14 118 13 [1,6,0,10,11,8,0,4,12,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step124068 : Forces 14 118 13 [1,6,0,10,11,8,0,4,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step76145 : Forces 14 118 12 [1,6,0,10,11,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124066⟩, True.intro⟩, step124067⟩, True.intro⟩, step124068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124069 : Forces 14 118 13 [1,6,0,10,0,8,11,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step124070 : Forces 14 118 13 [1,6,12,10,0,8,11,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step124071 : Forces 14 118 13 [1,6,0,10,12,8,11,4,0,9,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step124072 : Forces 14 118 13 [1,6,0,10,0,8,11,4,12,9,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step124073 : Forces 14 118 13 [1,6,0,10,0,8,11,4,0,9,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76146 : Forces 14 118 12 [1,6,0,10,0,8,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124070⟩, True.intro⟩, step124071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124072⟩, True.intro⟩, step124073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76147 : Forces 14 118 12 [1,6,0,10,0,8,0,4,11,9,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step76148 : Forces 14 118 12 [1,6,0,10,0,8,0,4,0,9,11,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step39758 : Forces 14 118 11 [1,6,0,10,0,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76144⟩, True.intro⟩, step76145⟩, True.intro⟩, step76146⟩, True.intro⟩, step76147⟩, True.intro⟩, step76148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76149 : Forces 14 118 12 [1,6,0,0,10,8,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76150 : Forces 14 118 12 [1,6,11,0,10,8,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step124074 : Forces 14 118 13 [1,6,0,11,10,8,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124075 : Forces 14 118 13 [1,6,12,11,10,8,0,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124076 : Forces 14 118 13 [1,6,0,11,10,8,12,4,0,9,0,3,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352814938a4984a4a3c618830c2),(111,p 0xd9ab51b352814938a4984a4a34518828c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step124077 : Forces 14 118 13 [1,6,0,11,10,8,0,4,12,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step124078 : Forces 14 118 13 [1,6,0,11,10,8,0,4,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step76151 : Forces 14 118 12 [1,6,0,11,10,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124076⟩, True.intro⟩, step124077⟩, True.intro⟩, step124078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124079 : Forces 14 118 13 [1,6,0,0,10,8,11,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step124080 : Forces 14 118 13 [1,6,12,0,10,8,11,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step124081 : Forces 14 118 13 [1,6,0,12,10,8,11,4,0,9,0,3,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352814938a4984a4a3c618830c2),(111,p 0xd9ab51b352814938a4984a4a34518828c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step124082 : Forces 14 118 13 [1,6,0,0,10,8,11,4,12,9,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x6cd5a86ad2356818b39134618830c2)] ?_
  decide +kernel

theorem step124083 : Forces 14 118 13 [1,6,0,0,10,8,11,4,0,9,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76152 : Forces 14 118 12 [1,6,0,0,10,8,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124080⟩, step124081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124082⟩, True.intro⟩, step124083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76153 : Forces 14 118 12 [1,6,0,0,10,8,0,4,11,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step76154 : Forces 14 118 12 [1,6,0,0,10,8,0,4,0,9,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step39759 : Forces 14 118 11 [1,6,0,0,10,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76150⟩, step76151⟩, True.intro⟩, True.intro⟩, step76152⟩, True.intro⟩, step76153⟩, True.intro⟩, step76154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39760 : Forces 14 118 11 [1,6,0,0,0,8,10,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step39761 : Forces 14 118 11 [1,6,0,0,0,8,0,4,10,9,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step39762 : Forces 14 118 11 [1,6,0,0,0,8,0,4,0,9,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step21324 : Forces 14 118 10 [1,6,0,0,0,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39757⟩, step39758⟩, step39759⟩, True.intro⟩, step39760⟩, True.intro⟩, step39761⟩, True.intro⟩, step39762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39763 : Forces 14 118 11 [1,6,0,0,0,8,0,4,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step39764 : Forces 14 118 11 [1,6,10,0,0,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x36a94941120e61a68841842082102),(416,p 0x36a92941120e61a68841842082102),(417,p 0x36a92941120e61a58841842082102),(417,p 0x2e992940f1ce61a2108),(1666,p 0x2a992940f1ce61a2108),(417,p 0xaa64a501ce71a2108),(417,p 0xaa64a501ce7162108)] ?_
  decide +kernel

theorem step76155 : Forces 14 118 12 [1,6,0,10,0,8,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step76156 : Forces 14 118 12 [1,6,11,10,0,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x36a92941120e61a3148),(1,p 0x12948739c294a),(1,p 0x4a52)] ?_
  decide +kernel

theorem step156230 : Forces 14 118 14 [1,6,0,10,11,8,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156231 : Forces 14 118 14 [1,6,13,10,11,8,0,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step156232 : Forces 14 118 14 [1,6,0,10,11,8,13,4,0,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step179723 : Forces 14 118 16 [1,6,0,10,11,8,0,4,13,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179724 : Forces 14 118 16 [1,6,15,10,11,8,0,4,13,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step179725 : Forces 14 118 16 [1,6,0,10,11,8,15,4,13,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step179726 : Forces 14 118 16 [1,6,0,10,11,8,0,4,13,15,9,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step171560 : Forces 14 118 15 [1,6,0,10,11,8,0,4,13,0,9,3,2] [] Required := by
  refine splitGap ?_ step179723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179725⟩, True.intro⟩, True.intro⟩, step179726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156233 : Forces 14 118 14 [1,6,0,10,11,8,0,4,13,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171560
  decide +kernel

theorem step179727 : Forces 14 118 16 [1,6,0,10,11,8,0,4,0,13,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179728 : Forces 14 118 16 [1,6,15,10,11,8,0,4,0,13,9,3,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step179729 : Forces 14 118 16 [1,6,0,10,11,8,15,4,0,13,9,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step179730 : Forces 14 118 16 [1,6,0,10,11,8,0,4,15,13,9,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step171561 : Forces 14 118 15 [1,6,0,10,11,8,0,4,0,13,9,3,2] [] Required := by
  refine splitGap ?_ step179727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179729⟩, True.intro⟩, step179730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156234 : Forces 14 118 14 [1,6,0,10,11,8,0,4,0,13,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171561
  decide +kernel

theorem step124084 : Forces 14 118 13 [1,6,0,10,11,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156232⟩, True.intro⟩, step156233⟩, step156234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76157 : Forces 14 118 12 [1,6,0,10,11,8,0,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step124084
  decide +kernel

theorem step76158 : Forces 14 118 12 [1,6,0,10,0,8,11,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948529418c6)] ?_
  decide +kernel

theorem step76159 : Forces 14 118 12 [1,6,0,10,0,8,0,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a0e738529418c6)] ?_
  decide +kernel

theorem step76160 : Forces 14 118 12 [1,6,0,10,0,8,0,4,0,11,9,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step39765 : Forces 14 118 11 [1,6,0,10,0,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step76155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76156⟩, True.intro⟩, step76157⟩, True.intro⟩, step76158⟩, True.intro⟩, step76159⟩, step76160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76161 : Forces 14 118 12 [1,6,0,0,10,8,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76162 : Forces 14 118 12 [1,6,11,0,10,8,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step156235 : Forces 14 118 14 [1,6,0,11,10,8,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156236 : Forces 14 118 14 [1,6,13,11,10,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a041ce)] ?_
  decide +kernel

theorem step156237 : Forces 14 118 14 [1,6,0,11,10,8,13,4,0,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step179731 : Forces 14 118 16 [1,6,0,11,10,8,0,4,13,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179732 : Forces 14 118 16 [1,6,15,11,10,8,0,4,13,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step179733 : Forces 14 118 16 [1,6,0,11,10,8,15,4,13,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step179734 : Forces 14 118 16 [1,6,0,11,10,8,0,4,13,15,9,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step171562 : Forces 14 118 15 [1,6,0,11,10,8,0,4,13,0,9,3,2] [] Required := by
  refine splitGap ?_ step179731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179733⟩, True.intro⟩, True.intro⟩, step179734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156238 : Forces 14 118 14 [1,6,0,11,10,8,0,4,13,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171562
  decide +kernel

theorem step179735 : Forces 14 118 16 [1,6,0,11,10,8,0,4,0,13,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179736 : Forces 14 118 16 [1,6,15,11,10,8,0,4,0,13,9,3,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step179737 : Forces 14 118 16 [1,6,0,11,10,8,15,4,0,13,9,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step184311 : Forces 14 118 17 [1,6,0,11,10,8,0,4,15,13,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step184312 : Forces 14 118 17 [1,6,16,11,10,8,0,4,15,13,9,3,2] [] Required := by
  refine collision 2 4 9 13 27 ?_
  decide +kernel

theorem step184313 : Forces 14 118 17 [1,6,0,11,10,8,16,4,15,13,9,3,2] [] Required := by
  refine collision 5 8 8 10 28 ?_
  decide +kernel

theorem step179738 : Forces 14 118 16 [1,6,0,11,10,8,0,4,15,13,9,3,2] [] Required := by
  refine splitGap ?_ step184311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171563 : Forces 14 118 15 [1,6,0,11,10,8,0,4,0,13,9,3,2] [] Required := by
  refine splitGap ?_ step179735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179737⟩, True.intro⟩, step179738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156239 : Forces 14 118 14 [1,6,0,11,10,8,0,4,0,13,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171563
  decide +kernel

theorem step124085 : Forces 14 118 13 [1,6,0,11,10,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156237⟩, True.intro⟩, step156238⟩, step156239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76163 : Forces 14 118 12 [1,6,0,11,10,8,0,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step124085
  decide +kernel

theorem step76164 : Forces 14 118 12 [1,6,0,0,10,8,11,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6d5292812938d24418820c2),(1053,p 0x6d5252812938d24318818c2),(526,p 0x2a992940b1c318818c2),(527,p 0x55325281618c6),(526,p 0x55325281218c6)] ?_
  decide +kernel

theorem step76165 : Forces 14 118 12 [1,6,0,0,10,8,0,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step76166 : Forces 14 118 12 [1,6,0,0,10,8,0,4,0,11,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step39766 : Forces 14 118 11 [1,6,0,0,10,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step76161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76162⟩, step76163⟩, True.intro⟩, True.intro⟩, step76164⟩, True.intro⟩, step76165⟩, step76166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39767 : Forces 14 118 11 [1,6,0,0,0,8,10,4,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step39768 : Forces 14 118 11 [1,6,0,0,0,8,0,4,10,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step39769 : Forces 14 118 11 [1,6,0,0,0,8,0,4,0,10,9,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21325 : Forces 14 118 10 [1,6,0,0,0,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step39763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39764⟩, step39765⟩, step39766⟩, True.intro⟩, step39767⟩, True.intro⟩, step39768⟩, step39769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21326 : Forces 14 118 10 [1,6,0,0,0,0,8,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
