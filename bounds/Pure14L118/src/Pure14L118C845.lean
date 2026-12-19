import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11186 : Forces 14 118 9 [1,0,0,0,0,4,0,7,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9054939889e6962882),(2,p 0x1b6ca52452904c839879a4922082),(2,p 0x36529444739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38949 : Forces 14 118 11 [1,8,0,0,0,4,0,7,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step74159 : Forces 14 118 12 [1,8,10,0,0,4,0,7,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step121549 : Forces 14 118 13 [1,8,10,11,0,4,0,7,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121550 : Forces 14 118 13 [1,8,10,11,12,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520a92730839439c8),(217,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step121551 : Forces 14 118 13 [1,8,10,11,0,4,12,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step121552 : Forces 14 118 13 [1,8,10,11,0,4,0,7,6,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step170771 : Forces 14 118 15 [1,8,10,11,0,4,0,7,6,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step170772 : Forces 14 118 15 [1,8,10,11,14,4,0,7,6,0,12,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step170773 : Forces 14 118 15 [1,8,10,11,0,4,14,7,6,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step170774 : Forces 14 118 15 [1,8,10,11,0,4,0,7,6,14,12,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step154890 : Forces 14 118 14 [1,8,10,11,0,4,0,7,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step170771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170772⟩, True.intro⟩, step170773⟩, True.intro⟩, True.intro⟩, step170774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121553 : Forces 14 118 13 [1,8,10,11,0,4,0,7,6,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step154890
  decide +kernel

theorem step74160 : Forces 14 118 12 [1,8,10,11,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121550⟩, True.intro⟩, step121551⟩, True.intro⟩, True.intro⟩, step121552⟩, step121553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74161 : Forces 14 118 12 [1,8,10,0,11,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 10004 [(333,p 0x36d9aa48d520a94730939488e41862083102),(334,p 0x36d9aa48d520a94730939478c41862083102),(666,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step74162 : Forces 14 118 12 [1,8,10,0,0,4,11,7,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step74163 : Forces 14 118 12 [1,8,10,0,0,4,0,7,6,11,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0x366ad435691ab41528e62678c41862083102),(217,p 0x366ad4356916b41528e62268c41842082102),(435,p 0xd9ab51320e61e68841842082102)] ?_
  decide +kernel

theorem step121554 : Forces 14 118 13 [1,8,10,0,0,4,0,7,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e62278c41852082902),(2,p 0x1b294914a41320e61e68841842082102),(2,p 0x14a5111ce61a2108)] ?_
  decide +kernel

theorem step121555 : Forces 14 118 13 [1,8,10,12,0,4,0,7,6,0,11,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366a922d482649cc3c62903146),(2308,p 0x52943c7398314a)] ?_
  decide +kernel

theorem step121556 : Forces 14 118 13 [1,8,10,0,12,4,0,7,6,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121557 : Forces 14 118 13 [1,8,10,0,0,4,12,7,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121558 : Forces 14 118 13 [1,8,10,0,0,4,0,7,6,12,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step74164 : Forces 14 118 12 [1,8,10,0,0,4,0,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step121554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121555⟩, step121556⟩, True.intro⟩, step121557⟩, True.intro⟩, True.intro⟩, step121558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38950 : Forces 14 118 11 [1,8,10,0,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74160⟩, step74161⟩, True.intro⟩, step74162⟩, True.intro⟩, True.intro⟩, step74163⟩, step74164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74165 : Forces 14 118 12 [1,8,0,10,0,4,0,7,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121559 : Forces 14 118 13 [1,8,11,10,0,4,0,7,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121560 : Forces 14 118 13 [1,8,11,10,12,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520a92730839439c8),(217,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step121561 : Forces 14 118 13 [1,8,11,10,0,4,12,7,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step121562 : Forces 14 118 13 [1,8,11,10,0,4,0,7,6,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a9473131ca40c51852882942)] ?_
  decide +kernel

theorem step170775 : Forces 14 118 15 [1,8,11,10,0,4,0,7,6,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step170776 : Forces 14 118 15 [1,8,11,10,14,4,0,7,6,0,12,3,2] [] Required := by
  refine priced 9997 [(714,p 0xd9aa48d520a94730939441c8),(715,p 0x39ce)] ?_
  decide +kernel

theorem step170777 : Forces 14 118 15 [1,8,11,10,0,4,14,7,6,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step170778 : Forces 14 118 15 [1,8,11,10,0,4,0,7,6,14,12,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step154891 : Forces 14 118 14 [1,8,11,10,0,4,0,7,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step170775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170776⟩, True.intro⟩, step170777⟩, True.intro⟩, True.intro⟩, step170778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121563 : Forces 14 118 13 [1,8,11,10,0,4,0,7,6,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step154891
  decide +kernel

theorem step74166 : Forces 14 118 12 [1,8,11,10,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121560⟩, True.intro⟩, step121561⟩, True.intro⟩, True.intro⟩, step121562⟩, step121563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74167 : Forces 14 118 12 [1,8,0,10,11,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 10004 [(444,p 0x36d9aa48d520a94730939441c83c618830c2),(223,p 0x36d9aa48d520a94730939439c834618830c2),(444,p 0x1b294a1e39cc1c318818c2),(222,p 0xd94a50739c18c6)] ?_
  decide +kernel

theorem step74168 : Forces 14 118 12 [1,8,0,10,0,4,11,7,6,0,0,3,2] [] Required := by
  refine priced 9997 [(175,p 0x36d9aa48d5205a8e29462649483c618830c2),(1053,p 0xdb6529229481e314824418820c2),(351,p 0x6d729491e314824318818c2)] ?_
  decide +kernel

theorem step74169 : Forces 14 118 12 [1,8,0,10,0,4,0,7,6,11,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad435691ab41528e626394834618830c2),(185,p 0x1b356a1ab49524e61e31482c418820c2),(185,p 0x739c18c6)] ?_
  decide +kernel

theorem step121564 : Forces 14 118 13 [1,8,0,10,0,4,0,7,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179308 : Forces 14 118 16 [1,8,12,10,0,4,0,7,6,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step179309 : Forces 14 118 16 [1,8,12,10,15,4,0,7,6,0,11,3,2] [] Required := by
  refine priced 9997 [(714,p 0xd9aa48d520a94730939441c8),(715,p 0x39ce)] ?_
  decide +kernel

theorem step179310 : Forces 14 118 16 [1,8,12,10,0,4,15,7,6,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step179311 : Forces 14 118 16 [1,8,12,10,0,4,0,7,6,15,11,3,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step170779 : Forces 14 118 15 [1,8,12,10,0,4,0,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step179308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179309⟩, True.intro⟩, step179310⟩, True.intro⟩, True.intro⟩, step179311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154892 : Forces 14 118 14 [1,8,12,10,0,4,0,7,6,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170779
  decide +kernel

theorem step121565 : Forces 14 118 13 [1,8,12,10,0,4,0,7,6,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step154892
  decide +kernel

theorem step121566 : Forces 14 118 13 [1,8,0,10,12,4,0,7,6,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121567 : Forces 14 118 13 [1,8,0,10,0,4,12,7,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121568 : Forces 14 118 13 [1,8,0,10,0,4,0,7,6,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step74170 : Forces 14 118 12 [1,8,0,10,0,4,0,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step121564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121565⟩, True.intro⟩, step121566⟩, True.intro⟩, step121567⟩, True.intro⟩, True.intro⟩, step121568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38951 : Forces 14 118 11 [1,8,0,10,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74166⟩, True.intro⟩, step74167⟩, True.intro⟩, step74168⟩, True.intro⟩, True.intro⟩, step74169⟩, step74170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38952 : Forces 14 118 11 [1,8,0,0,10,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 9997 [(127,p 0x6db35491aa41528e61272933c618830c2),(254,p 0x6db35491aa41528e612728f34618830c2),(317,p 0x6db35491aa41524e612728f34618830c2),(477,p 0x6ca52888e73091c318818c2),(63,p 0xd94a50f1ce61218c6)] ?_
  decide +kernel

theorem step38953 : Forces 14 118 11 [1,8,0,0,0,4,10,7,6,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b5ca52452903cd24318818c2)] ?_
  decide +kernel

theorem step38954 : Forces 14 118 11 [1,8,0,0,0,4,0,7,6,10,0,3,2] [] Required := by
  refine priced 9996 [(516,p 0x6cd5a86ad235682a51cc4cf34618830c2),(94,p 0x6cd5a86ad235682a51cc44d34418820c2),(47,p 0x366ad431692a51cc44d2c418820c2),(94,p 0x366ad431692a49cc44d2c418820c2),(258,p 0x1b356a2649cc34d24418820c2)] ?_
  decide +kernel

theorem step38955 : Forces 14 118 11 [1,8,0,0,0,4,0,7,6,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step20980 : Forces 14 118 10 [1,8,0,0,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38950⟩, step38951⟩, step38952⟩, True.intro⟩, step38953⟩, True.intro⟩, True.intro⟩, step38954⟩, step38955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11187 : Forces 14 118 9 [1,8,0,0,0,4,0,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20980
  decide +kernel

theorem step11188 : Forces 14 118 9 [1,0,8,0,0,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 9998 [(533,p 0xdb66a9235482a51cc4cf18831a3082),(134,p 0xdb65a9229482649cc34d1483122082),(66,p 0xdae529229482649cc34d1083122082),(534,p 0x6d529492239cc34910830e1882),(266,p 0x1b294a2239cc34910830e1882),(134,p 0x10840a1082)] ?_
  decide +kernel

theorem step20981 : Forces 14 118 10 [1,0,0,8,0,4,0,7,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step74171 : Forces 14 118 12 [1,9,0,8,0,4,0,7,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step74172 : Forces 14 118 12 [1,9,11,8,0,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 84 [(4,p 0x36d9aa48d520a94731320a40c51862883142),(2,p 0xdb6629229482649cc3c62902946),(3,p 0x6d7294914a41324e61a3148)] ?_
  decide +kernel

theorem step74173 : Forces 14 118 12 [1,9,0,8,11,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step74174 : Forces 14 118 12 [1,9,0,8,0,4,11,7,6,0,0,3,2] [] Required := by
  refine priced 9997 [(175,p 0x36d9aa48d5205a8e29462649483c618830c2),(1053,p 0xdb6529229481e314824418820c2),(351,p 0x6d729491e314824318818c2)] ?_
  decide +kernel

theorem step74175 : Forces 14 118 12 [1,9,0,8,0,4,0,7,6,11,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad435691ab41528e626394834618830c2),(185,p 0x1b356a1ab49524e61e31482c418820c2),(185,p 0x739c18c6)] ?_
  decide +kernel

theorem step121569 : Forces 14 118 13 [1,9,0,8,0,4,0,7,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179312 : Forces 14 118 16 [1,9,12,8,0,4,0,7,6,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step179313 : Forces 14 118 16 [1,9,12,8,15,4,0,7,6,0,11,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520a92730939439c8),(1539,p 0x39ce)] ?_
  decide +kernel

theorem step179314 : Forces 14 118 16 [1,9,12,8,0,4,15,7,6,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step179315 : Forces 14 118 16 [1,9,12,8,0,4,0,7,6,15,11,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step170780 : Forces 14 118 15 [1,9,12,8,0,4,0,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step179312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179313⟩, True.intro⟩, step179314⟩, True.intro⟩, True.intro⟩, step179315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154893 : Forces 14 118 14 [1,9,12,8,0,4,0,7,6,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170780
  decide +kernel

theorem step121570 : Forces 14 118 13 [1,9,12,8,0,4,0,7,6,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step154893
  decide +kernel

theorem step121571 : Forces 14 118 13 [1,9,0,8,12,4,0,7,6,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121572 : Forces 14 118 13 [1,9,0,8,0,4,12,7,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121573 : Forces 14 118 13 [1,9,0,8,0,4,0,7,6,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step74176 : Forces 14 118 12 [1,9,0,8,0,4,0,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step121569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121570⟩, True.intro⟩, step121571⟩, True.intro⟩, step121572⟩, True.intro⟩, True.intro⟩, step121573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38956 : Forces 14 118 11 [1,9,0,8,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74172⟩, True.intro⟩, step74173⟩, True.intro⟩, step74174⟩, True.intro⟩, True.intro⟩, step74175⟩, step74176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20982 : Forces 14 118 10 [1,9,0,8,0,4,0,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38956
  decide +kernel

theorem step20983 : Forces 14 118 10 [1,0,9,8,0,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d4914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step20984 : Forces 14 118 10 [1,0,0,8,9,4,0,7,6,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step20985 : Forces 14 118 10 [1,0,0,8,0,4,9,7,6,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step20986 : Forces 14 118 10 [1,0,0,8,0,4,0,7,6,9,0,3,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682a51cc4472906962882),(2,p 0x6cd5a86ad22d682a49cc4472906962882),(1,p 0x6cd5a86ad22d682a49cc4472906922082),(1,p 0x739c38a1082)] ?_
  decide +kernel

theorem step20987 : Forces 14 118 10 [1,0,0,8,0,4,0,7,6,0,9,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step11189 : Forces 14 118 9 [1,0,0,8,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step20981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20982⟩, step20983⟩, True.intro⟩, step20984⟩, True.intro⟩, step20985⟩, True.intro⟩, True.intro⟩, step20986⟩, step20987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11190 : Forces 14 118 9 [1,0,0,0,8,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0xdb66a9235482a51cc28e52279a3082),(666,p 0xd5ac38a1082),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step11191 : Forces 14 118 9 [1,0,0,0,0,4,8,7,6,0,0,3,2] [] Required := by
  refine priced 9998 [(182,p 0xdb66a92354814a38a518aa269a3082),(30,p 0xdb66a92354814a38a5189a269a3082),(91,p 0x36d9aa48d5209a269a3082),(30,p 0x36d9aa48d52089a69a3082),(182,p 0x36d96a48b52079a6922082),(606,p 0x36d94a48a52079a4922082),(303,p 0x6ca52869238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step11192 : Forces 14 118 9 [1,0,0,0,0,4,0,7,6,8,0,3,2] [] Required := by
  refine priced 9998 [(94,p 0xd9ab50d5a46ad06cd398aa279a3082),(142,p 0xd9ab50d5a46ad054a39889e6962882),(519,p 0xd9ab50d5a45ad054939889e6962882),(141,p 0xd9ab50d5a45ad054939889a6922082),(1038,p 0x38a1082)] ?_
  decide +kernel

theorem step11193 : Forces 14 118 9 [1,0,0,0,0,4,0,7,6,0,8,3,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step4752 : Forces 14 118 8 [1,0,0,0,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step11186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11187⟩, step11188⟩, step11189⟩, step11190⟩, True.intro⟩, step11191⟩, True.intro⟩, True.intro⟩, step11192⟩, step11193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4753 : Forces 14 118 8 [1,0,0,0,0,4,0,0,6,7,0,3,2] [] Required := by
  refine priced 10006 [(354,p 0x1b356a1ab49b54a39899e69a3082),(303,p 0x1b356a1ab49754939889e6962882),(101,p 0x1b356a1ab49554939879a5922082),(101,p 0x1b356a1ab4954c839879a5922082),(101,p 0x1b356a1ab4954c839879a4922082),(707,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4754 : Forces 14 118 8 [1,0,0,0,0,4,0,0,6,0,7,3,2] [] Required := by
  refine priced 10003 [(533,p 0xd9aa4954c939879e6922082),(534,p 0xd9aa4954c939879a5922082),(266,p 0x14a5133c739869238e1882),(134,p 0x14a5133c739869238a1082),(533,p 0x133c739869238a1082),(133,p 0x4c739c69238a1082),(400,p 0x842059238a1082)] ?_
  decide +kernel

theorem step4755 : Forces 14 118 8 [1,0,0,0,0,4,0,0,0,6,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d754939889e6962882),(2,p 0x366ad45554c839879a4922082),(2,p 0x6ad64d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20988 : Forces 14 118 10 [1,7,0,0,0,4,0,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step38957 : Forces 14 118 11 [1,7,9,0,0,4,0,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step74177 : Forces 14 118 12 [1,7,9,10,0,4,0,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea9273111ca40c51852882942),(2,p 0xd9ab51555320e61e3148),(2,p 0x6ad64d3447398314a)] ?_
  decide +kernel

theorem step74178 : Forces 14 118 12 [1,7,9,10,11,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step74179 : Forces 14 118 12 [1,7,9,10,0,4,11,0,0,6,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x366ad46d529071483111ca40c51862883142),(3,p 0x6cd5a8aaa4a0e21061e3148),(1,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step74180 : Forces 14 118 12 [1,7,9,10,0,4,0,11,0,6,0,3,2] [] Required := by
  refine priced 10002 [(294,p 0x366ad46cb4a0a9473111ca40c51862883142),(294,p 0xd9ab51529282641cc3c62902946),(588,p 0x6cd5a8a94941320e61e3148),(295,p 0x6cd5a8a94941120e61e3148)] ?_
  decide +kernel

theorem step74181 : Forces 14 118 12 [1,7,9,10,0,4,0,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step74182 : Forces 14 118 12 [1,7,9,10,0,4,0,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38958 : Forces 14 118 11 [1,7,9,10,0,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74178⟩, True.intro⟩, step74179⟩, step74180⟩, step74181⟩, True.intro⟩, step74182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74183 : Forces 14 118 12 [1,7,9,0,10,4,0,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step74184 : Forces 14 118 12 [1,7,9,11,10,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step121574 : Forces 14 118 13 [1,7,9,0,10,4,11,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step121575 : Forces 14 118 13 [1,7,9,12,10,4,11,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step154894 : Forces 14 118 14 [1,7,9,0,10,4,11,12,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step154895 : Forces 14 118 14 [1,7,9,13,10,4,11,12,0,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step154896 : Forces 14 118 14 [1,7,9,0,10,4,11,12,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step154897 : Forces 14 118 14 [1,7,9,0,10,4,11,12,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step121576 : Forces 14 118 13 [1,7,9,0,10,4,11,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step154894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154896⟩, True.intro⟩, step154897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154898 : Forces 14 118 14 [1,7,9,0,10,4,11,0,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step154899 : Forces 14 118 14 [1,7,9,13,10,4,11,0,12,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step154900 : Forces 14 118 14 [1,7,9,0,10,4,11,13,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step154901 : Forces 14 118 14 [1,7,9,0,10,4,11,0,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step121577 : Forces 14 118 13 [1,7,9,0,10,4,11,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step154898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154900⟩, True.intro⟩, True.intro⟩, step154901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121578 : Forces 14 118 13 [1,7,9,0,10,4,11,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74185 : Forces 14 118 12 [1,7,9,0,10,4,11,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121576⟩, step121577⟩, True.intro⟩, step121578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121579 : Forces 14 118 13 [1,7,9,0,10,4,0,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121580 : Forces 14 118 13 [1,7,9,12,10,4,0,11,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121581 : Forces 14 118 13 [1,7,9,0,10,4,12,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step154902 : Forces 14 118 14 [1,7,9,0,10,4,0,11,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step154903 : Forces 14 118 14 [1,7,9,13,10,4,0,11,12,6,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step154904 : Forces 14 118 14 [1,7,9,0,10,4,13,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step154905 : Forces 14 118 14 [1,7,9,0,10,4,0,11,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step121582 : Forces 14 118 13 [1,7,9,0,10,4,0,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step154902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154903⟩, True.intro⟩, True.intro⟩, step154904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121583 : Forces 14 118 13 [1,7,9,0,10,4,0,11,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74186 : Forces 14 118 12 [1,7,9,0,10,4,0,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121580⟩, True.intro⟩, True.intro⟩, step121581⟩, True.intro⟩, step121582⟩, True.intro⟩, step121583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74187 : Forces 14 118 12 [1,7,9,0,10,4,0,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step74188 : Forces 14 118 12 [1,7,9,0,10,4,0,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38959 : Forces 14 118 11 [1,7,9,0,10,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74184⟩, True.intro⟩, True.intro⟩, step74185⟩, step74186⟩, step74187⟩, True.intro⟩, step74188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74189 : Forces 14 118 12 [1,7,9,0,0,4,10,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step121584 : Forces 14 118 13 [1,7,9,11,0,4,10,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step121585 : Forces 14 118 13 [1,7,9,11,12,4,10,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121586 : Forces 14 118 13 [1,7,9,11,0,4,10,12,0,6,0,3,2] [] Required := by
  refine priced 5001 [(111,p 0x1b356a365250292714931120a40e51862883142),(667,p 0x1b356a2a525025271e3148),(444,p 0x4a52)] ?_
  decide +kernel

theorem step154906 : Forces 14 118 14 [1,7,9,11,0,4,10,0,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154907 : Forces 14 118 14 [1,7,9,11,13,4,10,0,12,6,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step154908 : Forces 14 118 14 [1,7,9,11,0,4,10,13,12,6,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step154909 : Forces 14 118 14 [1,7,9,11,0,4,10,0,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step121587 : Forces 14 118 13 [1,7,9,11,0,4,10,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step154906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154907⟩, True.intro⟩, True.intro⟩, step154908⟩, True.intro⟩, True.intro⟩, step154909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121588 : Forces 14 118 13 [1,7,9,11,0,4,10,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74190 : Forces 14 118 12 [1,7,9,11,0,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121585⟩, True.intro⟩, True.intro⟩, step121586⟩, step121587⟩, True.intro⟩, step121588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121589 : Forces 14 118 13 [1,7,9,0,11,4,10,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step121590 : Forces 14 118 13 [1,7,9,12,11,4,10,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step154910 : Forces 14 118 14 [1,7,9,0,11,4,10,12,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step154911 : Forces 14 118 14 [1,7,9,13,11,4,10,12,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step154912 : Forces 14 118 14 [1,7,9,0,11,4,10,12,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step154913 : Forces 14 118 14 [1,7,9,0,11,4,10,12,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step121591 : Forces 14 118 13 [1,7,9,0,11,4,10,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step154910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154912⟩, True.intro⟩, step154913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154914 : Forces 14 118 14 [1,7,9,0,11,4,10,0,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step154915 : Forces 14 118 14 [1,7,9,13,11,4,10,0,12,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step154916 : Forces 14 118 14 [1,7,9,0,11,4,10,13,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step154917 : Forces 14 118 14 [1,7,9,0,11,4,10,0,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step121592 : Forces 14 118 13 [1,7,9,0,11,4,10,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step154914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154916⟩, True.intro⟩, True.intro⟩, step154917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121593 : Forces 14 118 13 [1,7,9,0,11,4,10,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74191 : Forces 14 118 12 [1,7,9,0,11,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121591⟩, step121592⟩, True.intro⟩, step121593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121594 : Forces 14 118 13 [1,7,9,0,0,4,10,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step121595 : Forces 14 118 13 [1,7,9,12,0,4,10,11,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step121596 : Forces 14 118 13 [1,7,9,0,12,4,10,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step154918 : Forces 14 118 14 [1,7,9,0,0,4,10,11,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154919 : Forces 14 118 14 [1,7,9,13,0,4,10,11,12,6,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step154920 : Forces 14 118 14 [1,7,9,0,13,4,10,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step154921 : Forces 14 118 14 [1,7,9,0,0,4,10,11,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step121597 : Forces 14 118 13 [1,7,9,0,0,4,10,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step154918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154919⟩, step154920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121598 : Forces 14 118 13 [1,7,9,0,0,4,10,11,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74192 : Forces 14 118 12 [1,7,9,0,0,4,10,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121595⟩, step121596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121597⟩, True.intro⟩, step121598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74193 : Forces 14 118 12 [1,7,9,0,0,4,10,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step74194 : Forces 14 118 12 [1,7,9,0,0,4,10,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38960 : Forces 14 118 11 [1,7,9,0,0,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74190⟩, step74191⟩, True.intro⟩, True.intro⟩, step74192⟩, step74193⟩, True.intro⟩, step74194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74195 : Forces 14 118 12 [1,7,9,0,0,4,0,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step121599 : Forces 14 118 13 [1,7,9,11,0,4,0,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step121600 : Forces 14 118 13 [1,7,9,11,12,4,0,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121601 : Forces 14 118 13 [1,7,9,11,0,4,12,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step121602 : Forces 14 118 13 [1,7,9,11,0,4,0,10,12,6,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step121603 : Forces 14 118 13 [1,7,9,11,0,4,0,10,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74196 : Forces 14 118 12 [1,7,9,11,0,4,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121600⟩, True.intro⟩, step121601⟩, True.intro⟩, step121602⟩, True.intro⟩, step121603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121604 : Forces 14 118 13 [1,7,9,0,11,4,0,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121605 : Forces 14 118 13 [1,7,9,12,11,4,0,10,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121606 : Forces 14 118 13 [1,7,9,0,11,4,12,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step121607 : Forces 14 118 13 [1,7,9,0,11,4,0,10,12,6,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a2241cc1ce5162106)] ?_
  decide +kernel

theorem step121608 : Forces 14 118 13 [1,7,9,0,11,4,0,10,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74197 : Forces 14 118 12 [1,7,9,0,11,4,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121605⟩, True.intro⟩, True.intro⟩, step121606⟩, True.intro⟩, step121607⟩, True.intro⟩, step121608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121609 : Forces 14 118 13 [1,7,9,0,0,4,11,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step121610 : Forces 14 118 13 [1,7,9,12,0,4,11,10,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step121611 : Forces 14 118 13 [1,7,9,0,12,4,11,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step154922 : Forces 14 118 14 [1,7,9,0,0,4,11,10,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154923 : Forces 14 118 14 [1,7,9,13,0,4,11,10,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step154924 : Forces 14 118 14 [1,7,9,0,13,4,11,10,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step154925 : Forces 14 118 14 [1,7,9,0,0,4,11,10,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step121612 : Forces 14 118 13 [1,7,9,0,0,4,11,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step154922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154923⟩, step154924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121613 : Forces 14 118 13 [1,7,9,0,0,4,11,10,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74198 : Forces 14 118 12 [1,7,9,0,0,4,11,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121610⟩, step121611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121612⟩, True.intro⟩, step121613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74199 : Forces 14 118 12 [1,7,9,0,0,4,0,10,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step74200 : Forces 14 118 12 [1,7,9,0,0,4,0,10,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38961 : Forces 14 118 11 [1,7,9,0,0,4,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74196⟩, step74197⟩, True.intro⟩, step74198⟩, True.intro⟩, step74199⟩, True.intro⟩, step74200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38962 : Forces 14 118 11 [1,7,9,0,0,4,0,0,10,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step38963 : Forces 14 118 11 [1,7,9,0,0,4,0,0,0,6,10,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step20989 : Forces 14 118 10 [1,7,9,0,0,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38958⟩, step38959⟩, True.intro⟩, step38960⟩, step38961⟩, step38962⟩, True.intro⟩, step38963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38964 : Forces 14 118 11 [1,7,0,9,0,4,0,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step38965 : Forces 14 118 11 [1,7,10,9,0,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(392,p 0x6cd5a8daea9473111ca40c51862883142),(196,p 0xd9ab51755320e61e3148),(588,p 0xd9ab51555320e61e3148),(197,p 0xd9ab51555120e61e3148)] ?_
  decide +kernel

theorem step38966 : Forces 14 118 11 [1,7,0,9,10,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x6cd5a8db6a94730939441c834618830c2),(278,p 0x6cd5a8daea92730839441c834618830c2),(185,p 0x6cd5a8daa992730839439c834518828c2),(185,p 0x366ad455344839839ca24318818c2),(185,p 0x366ad455344739839ca24318818c2)] ?_
  decide +kernel

theorem step74201 : Forces 14 118 12 [1,7,0,9,0,4,10,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step74202 : Forces 14 118 12 [1,7,11,9,0,4,10,0,0,6,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x366ad46d529071483111ca40c51862883142),(3,p 0x6cd5a8aaa4a0e21061e3148),(1,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step74203 : Forces 14 118 12 [1,7,0,9,11,4,10,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step74204 : Forces 14 118 12 [1,7,0,9,0,4,10,11,0,6,0,3,2] [] Required := by
  refine priced 10001 [(238,p 0x366ad46cd4a0524e29262641483c618830c2),(159,p 0x366ad46ca4a0524e292622394834418820c2),(913,p 0x1b356a2a525025271e314824418820c2),(39,p 0xd9ab51525281e314824318818c2)] ?_
  decide +kernel

theorem step74205 : Forces 14 118 12 [1,7,0,9,0,4,10,0,11,6,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e290622394834518828c2),(278,p 0x366ad435692a520e290622394834418820c2),(555,p 0x366ad435692a520e25061e394834418820c2)] ?_
  decide +kernel

theorem step74206 : Forces 14 118 12 [1,7,0,9,0,4,10,0,0,6,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38967 : Forces 14 118 11 [1,7,0,9,0,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74202⟩, True.intro⟩, step74203⟩, True.intro⟩, True.intro⟩, step74204⟩, step74205⟩, True.intro⟩, step74206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38968 : Forces 14 118 11 [1,7,0,9,0,4,0,10,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step38969 : Forces 14 118 11 [1,7,0,9,0,4,0,0,10,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step38970 : Forces 14 118 11 [1,7,0,9,0,4,0,0,0,6,10,3,2] [] Required := by
  refine priced 10000 [(385,p 0x1b55120e61e394824418820c2),(384,p 0x1b55120e61e314824418820c2),(385,p 0x174d120e61e314824418820c2),(769,p 0x154d11ce61a314824318818c2),(769,p 0x4d13c7398294a)] ?_
  decide +kernel

theorem step20990 : Forces 14 118 10 [1,7,0,9,0,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38965⟩, True.intro⟩, step38966⟩, True.intro⟩, step38967⟩, step38968⟩, step38969⟩, True.intro⟩, step38970⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
