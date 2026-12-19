import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8340 : Forces 14 118 9 [1,3,0,0,0,0,0,7,6,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd5245a9055344f34518828c2),(2,p 0x366b166ca52452904d13cd24418820c2),(2,p 0x6cd62c529444f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8341 : Forces 14 118 9 [1,3,8,0,0,0,0,7,6,0,5,0,2] [] Required := by
  refine priced 250 [(7,p 0x1b358b366a9235482e9a678c41862083102),(2,p 0x1b358b366a922d482a9a278c41852082902),(7,p 0x1b358b366a922d482a9a268c41852082902),(3,p 0x1b358b2e5a9229482689a58841842082102),(7,p 0xd9ac59729492279a58841842082102),(13,p 0x366b16294a2279a2108),(4,p 0x366b16294a226962108)] ?_
  decide +kernel

theorem step17198 : Forces 14 118 10 [1,3,0,8,0,0,0,7,6,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a9a2394834518828c2),(2,p 0x1b358b36529229482689e314824418820c2),(2,p 0xd9ac58a52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17199 : Forces 14 118 10 [1,3,9,8,0,0,0,7,6,0,5,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step17200 : Forces 14 118 10 [1,3,0,8,9,0,0,7,6,0,5,0,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ac59b354916a4154c8314398834518828c2),(527,p 0xd9ac59b2d4916a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step17201 : Forces 14 118 10 [1,3,0,8,0,9,0,7,6,0,5,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41724e626414834618830c2),(1,p 0xd9ac5972d4914a41320e61a314824418820c2),(2,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step17202 : Forces 14 118 10 [1,3,0,8,0,0,9,7,6,0,5,0,2] [] Required := by
  refine priced 10000 [(175,p 0xd9ac59b35491aa40b51caa6494834618830c2),(527,p 0xd9ac59b354916a40a51c9a239482c518828c2),(351,p 0x366b165ca52489a314824418820c2),(175,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step17203 : Forces 14 118 10 [1,3,0,8,0,0,0,7,6,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a9a2394834518828c2),(2,p 0x366b16358a2689e314824418820c2),(2,p 0x6cd62c89e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31360 : Forces 14 118 11 [1,3,0,8,0,0,0,7,6,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step31361 : Forces 14 118 11 [1,3,10,8,0,0,0,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31362 : Forces 14 118 11 [1,3,0,8,10,0,0,7,6,0,5,9,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa4174c9314418834618830c2),(1,p 0x1b354916a4154c8314398834518828c2),(1,p 0x22318c1c318818c2)] ?_
  decide +kernel

theorem step98688 : Forces 14 118 13 [1,3,0,8,0,10,0,7,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step98689 : Forces 14 118 13 [1,3,12,8,0,10,0,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98690 : Forces 14 118 13 [1,3,0,8,12,10,0,7,6,0,5,9,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step175618 : Forces 14 118 16 [1,3,0,8,0,10,12,7,6,0,5,9,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175619 : Forces 14 118 16 [1,3,15,8,0,10,12,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step175620 : Forces 14 118 16 [1,3,0,8,15,10,12,7,6,0,5,9,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step175621 : Forces 14 118 16 [1,3,0,8,0,10,12,7,6,15,5,9,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step165032 : Forces 14 118 15 [1,3,0,8,0,10,12,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step175618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175619⟩, True.intro⟩, step175620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139628 : Forces 14 118 14 [1,3,0,8,0,10,12,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step165032
  decide +kernel

theorem step98691 : Forces 14 118 13 [1,3,0,8,0,10,12,7,6,0,5,9,2] [] Required := by
  refine advance 7 9 ?_ step139628
  decide +kernel

theorem step98692 : Forces 14 118 13 [1,3,0,8,0,10,0,7,6,12,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step57619 : Forces 14 118 12 [1,3,0,8,0,10,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98689⟩, True.intro⟩, step98690⟩, True.intro⟩, step98691⟩, True.intro⟩, True.intro⟩, step98692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31363 : Forces 14 118 11 [1,3,0,8,0,10,0,7,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57619
  decide +kernel

theorem step31364 : Forces 14 118 11 [1,3,0,8,0,0,10,7,6,0,5,9,2] [] Required := by
  refine priced 10002 [(625,p 0x1b35491aa40b51c9a639482c518828c2),(417,p 0x5ca52489a294824418820c2),(1875,p 0x34529418c6),(208,p 0x318c)] ?_
  decide +kernel

theorem step31365 : Forces 14 118 11 [1,3,0,8,0,0,0,7,6,10,5,9,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17204 : Forces 14 118 10 [1,3,0,8,0,0,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step31360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31361⟩, True.intro⟩, step31362⟩, step31363⟩, step31364⟩, True.intro⟩, True.intro⟩, step31365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8342 : Forces 14 118 9 [1,3,0,8,0,0,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17199⟩, True.intro⟩, step17200⟩, step17201⟩, step17202⟩, True.intro⟩, True.intro⟩, step17203⟩, True.intro⟩, step17204⟩, True.intro⟩
  decide +kernel

theorem step8343 : Forces 14 118 9 [1,3,0,0,8,0,0,7,6,0,5,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step17205 : Forces 14 118 10 [1,3,0,0,0,8,0,7,6,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17206 : Forces 14 118 10 [1,3,9,0,0,8,0,7,6,0,5,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step31366 : Forces 14 118 11 [1,3,0,9,0,8,0,7,6,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31367 : Forces 14 118 11 [1,3,10,9,0,8,0,7,6,0,5,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step31368 : Forces 14 118 11 [1,3,0,9,10,8,0,7,6,0,5,0,2] [] Required := by
  refine priced 10000 [(286,p 0x6cd62cd9aa48d520b94730939449c83c618830c2),(285,p 0x6cd62cd9aa48b520a92730839439c834618830c2),(286,p 0x6cd62cd98a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step31369 : Forces 14 118 11 [1,3,0,9,0,8,10,7,6,0,5,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step31370 : Forces 14 118 11 [1,3,0,9,0,8,0,7,6,10,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49524e622394834518828c2),(2,p 0x1b358b1ac51320e61e314824418820c2),(2,p 0x366b16447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step57620 : Forces 14 118 12 [1,3,0,9,0,8,0,7,6,0,5,10,2] [11] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step57621 : Forces 14 118 12 [1,3,11,9,0,8,0,7,6,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step57622 : Forces 14 118 12 [1,3,0,9,11,8,0,7,6,0,5,10,2] [] Required := by
  refine priced 10006 [(313,p 0xd9aa48b520a92730939439c834618830c2),(312,p 0xd9aa48b520a92730839439c834518828c2),(313,p 0xd9aa48b520992730839439c834518828c2),(625,p 0x39ce)] ?_
  decide +kernel

theorem step57623 : Forces 14 118 12 [1,3,0,9,0,8,11,7,6,0,5,10,2] [] Required := by
  refine priced 10004 [(439,p 0xd9aa48d5205a8e294626414834618830c2),(263,p 0x365a9229481e314824418820c2),(526,p 0x1729491a314824418820c2)] ?_
  decide +kernel

theorem step57624 : Forces 14 118 12 [1,3,0,9,0,8,0,7,6,11,5,10,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step31371 : Forces 14 118 11 [1,3,0,9,0,8,0,7,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step57620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57621⟩, True.intro⟩, step57622⟩, True.intro⟩, step57623⟩, True.intro⟩, True.intro⟩, step57624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17207 : Forces 14 118 10 [1,3,0,9,0,8,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step31366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31367⟩, True.intro⟩, step31368⟩, True.intro⟩, step31369⟩, True.intro⟩, True.intro⟩, step31370⟩, True.intro⟩, step31371⟩, True.intro⟩
  decide +kernel

theorem step17208 : Forces 14 118 10 [1,3,0,0,9,8,0,7,6,0,5,0,2] [] Required := by
  refine priced 5002 [(230,p 0xd9ac59b35491aa41728e612729134618830c2),(115,p 0xd9ac59b354918a41324e612728f34618830c2),(172,p 0xd9ac58a52888e73091c318818c2),(115,p 0x366b16294a0e73891c318818c2)] ?_
  decide +kernel

theorem step17209 : Forces 14 118 10 [1,3,0,0,0,8,9,7,6,0,5,0,2] [] Required := by
  refine priced 10003 [(308,p 0xd9ac59b35491aa40b51c5a8c4d33c618830c2),(769,p 0x366b166ca52452903cd24418820c2),(461,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step17210 : Forces 14 118 10 [1,3,0,0,0,8,0,7,6,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31372 : Forces 14 118 11 [1,3,0,0,0,8,0,7,6,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step31373 : Forces 14 118 11 [1,3,10,0,0,8,0,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step98693 : Forces 14 118 13 [1,3,0,10,0,8,0,7,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step98694 : Forces 14 118 13 [1,3,12,10,0,8,0,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98695 : Forces 14 118 13 [1,3,0,10,12,8,0,7,6,0,5,9,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step175622 : Forces 14 118 16 [1,3,0,10,0,8,12,7,6,0,5,9,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175623 : Forces 14 118 16 [1,3,15,10,0,8,12,7,6,0,5,9,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step175624 : Forces 14 118 16 [1,3,0,10,15,8,12,7,6,0,5,9,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step175625 : Forces 14 118 16 [1,3,0,10,0,8,12,7,6,15,5,9,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step165033 : Forces 14 118 15 [1,3,0,10,0,8,12,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step175622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175623⟩, True.intro⟩, step175624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139629 : Forces 14 118 14 [1,3,0,10,0,8,12,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step165033
  decide +kernel

theorem step98696 : Forces 14 118 13 [1,3,0,10,0,8,12,7,6,0,5,9,2] [] Required := by
  refine advance 7 9 ?_ step139629
  decide +kernel

theorem step98697 : Forces 14 118 13 [1,3,0,10,0,8,0,7,6,12,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step57625 : Forces 14 118 12 [1,3,0,10,0,8,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98694⟩, True.intro⟩, step98695⟩, True.intro⟩, step98696⟩, True.intro⟩, True.intro⟩, step98697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31374 : Forces 14 118 11 [1,3,0,10,0,8,0,7,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57625
  decide +kernel

theorem step31375 : Forces 14 118 11 [1,3,0,0,10,8,0,7,6,0,5,9,2] [] Required := by
  refine priced 10004 [(230,p 0x1b35491aa41728e612729134618830c2),(230,p 0x1b35491aa41524e612729134618830c2),(230,p 0x1b35491aa41524e612728f34618830c2),(459,p 0xa52888e73091c318818c2),(115,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step31376 : Forces 14 118 11 [1,3,0,0,0,8,10,7,6,0,5,9,2] [] Required := by
  refine priced 10001 [(444,p 0xd9aa48d5205a8e4cf2c518828c2),(223,p 0x6cd5245a903cd24418820c2),(1555,p 0x52942c91c318818c2),(2445,p 0x162108)] ?_
  decide +kernel

theorem step31377 : Forces 14 118 11 [1,3,0,0,0,8,0,7,6,10,5,9,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17211 : Forces 14 118 10 [1,3,0,0,0,8,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step31372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31373⟩, step31374⟩, step31375⟩, True.intro⟩, step31376⟩, True.intro⟩, True.intro⟩, step31377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8344 : Forces 14 118 9 [1,3,0,0,0,8,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17206⟩, step17207⟩, step17208⟩, True.intro⟩, step17209⟩, True.intro⟩, True.intro⟩, step17210⟩, True.intro⟩, step17211⟩, True.intro⟩
  decide +kernel

theorem step8345 : Forces 14 118 9 [1,3,0,0,0,0,8,7,6,0,5,0,2] [] Required := by
  refine priced 10000 [(486,p 0x1b358b366a922d4816a3934d12c518828c2),(278,p 0x1b358b366a922d4814a39344f2c518828c2),(69,p 0x6cd62cb94a4913cb24418820c2),(209,p 0x1b358b14a50f2cb1c318818c2),(694,p 0x1b358b14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step8346 : Forces 14 118 9 [1,3,0,0,0,0,0,7,6,8,5,0,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step8347 : Forces 14 118 9 [1,3,0,0,0,0,0,7,6,0,5,8,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step3459 : Forces 14 118 8 [1,3,0,0,0,0,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step8340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8341⟩, step8342⟩, step8343⟩, step8344⟩, step8345⟩, True.intro⟩, True.intro⟩, step8346⟩, True.intro⟩, step8347⟩, True.intro⟩
  decide +kernel

theorem step3460 : Forces 14 118 8 [1,3,0,0,0,0,0,0,6,7,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49755344f34518828c2),(2,p 0x1b358b1ac5154d13cd24418820c2),(2,p 0xd9ac59344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8348 : Forces 14 118 9 [1,3,0,0,0,0,0,0,6,0,5,7,2] [8] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step8349 : Forces 14 118 9 [1,3,8,0,0,0,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step31378 : Forces 14 118 11 [1,3,0,8,0,0,0,0,6,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step31379 : Forces 14 118 11 [1,3,10,8,0,0,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step31380 : Forces 14 118 11 [1,3,0,8,10,0,0,0,6,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x366a925d34c831439882c518828c2),(1,p 0x113c631818c6)] ?_
  decide +kernel

theorem step57626 : Forces 14 118 12 [1,3,0,8,0,10,0,0,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step57627 : Forces 14 118 12 [1,3,11,8,0,10,0,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57628 : Forces 14 118 12 [1,3,0,8,11,10,0,0,6,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730739439c834518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step139630 : Forces 14 118 14 [1,3,0,8,0,10,11,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step139631 : Forces 14 118 14 [1,3,13,8,0,10,11,0,6,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step139632 : Forces 14 118 14 [1,3,0,8,13,10,11,0,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step175626 : Forces 14 118 16 [1,3,0,8,0,10,11,13,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175627 : Forces 14 118 16 [1,3,15,8,0,10,11,13,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step181934 : Forces 14 118 17 [1,3,0,8,15,10,11,13,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181935 : Forces 14 118 17 [1,3,16,8,15,10,11,13,6,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181936 : Forces 14 118 17 [1,3,0,8,15,10,11,13,6,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175628 : Forces 14 118 16 [1,3,0,8,15,10,11,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175629 : Forces 14 118 16 [1,3,0,8,0,10,11,13,6,15,5,7,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step165034 : Forces 14 118 15 [1,3,0,8,0,10,11,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175627⟩, True.intro⟩, step175628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139633 : Forces 14 118 14 [1,3,0,8,0,10,11,13,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165034
  decide +kernel

theorem step139634 : Forces 14 118 14 [1,3,0,8,0,10,11,0,6,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98698 : Forces 14 118 13 [1,3,0,8,0,10,11,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139631⟩, True.intro⟩, step139632⟩, True.intro⟩, True.intro⟩, step139633⟩, True.intro⟩, step139634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57629 : Forces 14 118 12 [1,3,0,8,0,10,11,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98698
  decide +kernel

theorem step139635 : Forces 14 118 14 [1,3,0,8,0,10,0,11,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139636 : Forces 14 118 14 [1,3,13,8,0,10,0,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step139637 : Forces 14 118 14 [1,3,0,8,13,10,0,11,6,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5245a904c939839ca2c518828c2),(1,p 0x739c18c6),(2,p 0x39ce)] ?_
  decide +kernel

theorem step175630 : Forces 14 118 16 [1,3,0,8,0,10,13,11,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175631 : Forces 14 118 16 [1,3,15,8,0,10,13,11,6,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step175632 : Forces 14 118 16 [1,3,0,8,15,10,13,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step175633 : Forces 14 118 16 [1,3,0,8,0,10,13,11,6,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step165035 : Forces 14 118 15 [1,3,0,8,0,10,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175631⟩, True.intro⟩, step175632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139638 : Forces 14 118 14 [1,3,0,8,0,10,13,11,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165035
  decide +kernel

theorem step139639 : Forces 14 118 14 [1,3,0,8,0,10,0,11,6,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step98699 : Forces 14 118 13 [1,3,0,8,0,10,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139636⟩, True.intro⟩, step139637⟩, True.intro⟩, step139638⟩, True.intro⟩, True.intro⟩, step139639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57630 : Forces 14 118 12 [1,3,0,8,0,10,0,11,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98699
  decide +kernel

theorem step57631 : Forces 14 118 12 [1,3,0,8,0,10,0,0,6,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step31381 : Forces 14 118 11 [1,3,0,8,0,10,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57627⟩, True.intro⟩, step57628⟩, True.intro⟩, step57629⟩, step57630⟩, True.intro⟩, step57631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57632 : Forces 14 118 12 [1,3,0,8,0,0,10,0,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57633 : Forces 14 118 12 [1,3,11,8,0,0,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57634 : Forces 14 118 12 [1,3,0,8,11,0,10,0,6,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44731439882c518828c2),(2,p 0x8420318c),(1,p 0x4210)] ?_
  decide +kernel

theorem step139640 : Forces 14 118 14 [1,3,0,8,0,11,10,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step139641 : Forces 14 118 14 [1,3,13,8,0,11,10,0,6,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step139642 : Forces 14 118 14 [1,3,0,8,13,11,10,0,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step175634 : Forces 14 118 16 [1,3,0,8,0,11,10,13,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175635 : Forces 14 118 16 [1,3,15,8,0,11,10,13,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step175636 : Forces 14 118 16 [1,3,0,8,15,11,10,13,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step175637 : Forces 14 118 16 [1,3,0,8,0,11,10,13,6,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step165036 : Forces 14 118 15 [1,3,0,8,0,11,10,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175635⟩, True.intro⟩, step175636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139643 : Forces 14 118 14 [1,3,0,8,0,11,10,13,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165036
  decide +kernel

theorem step139644 : Forces 14 118 14 [1,3,0,8,0,11,10,0,6,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98700 : Forces 14 118 13 [1,3,0,8,0,11,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139641⟩, True.intro⟩, step139642⟩, True.intro⟩, True.intro⟩, step139643⟩, True.intro⟩, step139644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57635 : Forces 14 118 12 [1,3,0,8,0,11,10,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98700
  decide +kernel

theorem step57636 : Forces 14 118 12 [1,3,0,8,0,0,10,11,6,0,5,7,2] [] Required := by
  refine priced 10001 [(667,p 0xd9aa48b52099e31482c518828c2),(666,p 0x64b52479a294824418820c2),(2667,p 0x1a294a),(667,p 0x318c)] ?_
  decide +kernel

theorem step57637 : Forces 14 118 12 [1,3,0,8,0,0,10,0,6,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31382 : Forces 14 118 11 [1,3,0,8,0,0,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57633⟩, True.intro⟩, step57634⟩, step57635⟩, True.intro⟩, step57636⟩, True.intro⟩, step57637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31383 : Forces 14 118 11 [1,3,0,8,0,0,0,10,6,0,5,7,2] [] Required := by
  refine priced 20 [(1,p 0x366a922d482699e31482c518828c2),(1,p 0x366a922d482699e31482c418820c2),(4,p 0xf34529418c6),(2,p 0x79a294a)] ?_
  decide +kernel

theorem step31384 : Forces 14 118 11 [1,3,0,8,0,0,0,0,6,10,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step17212 : Forces 14 118 10 [1,3,0,8,0,0,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step31378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31379⟩, True.intro⟩, step31380⟩, step31381⟩, step31382⟩, step31383⟩, True.intro⟩, step31384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8350 : Forces 14 118 9 [1,3,0,8,0,0,0,0,6,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step17212
  decide +kernel

theorem step31385 : Forces 14 118 11 [1,3,0,0,8,0,0,0,6,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step31386 : Forces 14 118 11 [1,3,10,0,8,0,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step31387 : Forces 14 118 11 [1,3,0,10,8,0,0,0,6,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x366a925d34c831439882c518828c2),(1,p 0x113c631818c6)] ?_
  decide +kernel

theorem step57638 : Forces 14 118 12 [1,3,0,0,8,10,0,0,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step57639 : Forces 14 118 12 [1,3,11,0,8,10,0,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57640 : Forces 14 118 12 [1,3,0,11,8,10,0,0,6,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730739439c834518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step139645 : Forces 14 118 14 [1,3,0,0,8,10,11,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139646 : Forces 14 118 14 [1,3,13,0,8,10,11,0,6,0,5,7,2] [] Required := by
  refine priced 4 [(1,p 0xb94a4894202908),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step139647 : Forces 14 118 14 [1,3,0,13,8,10,11,0,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step175638 : Forces 14 118 16 [1,3,0,0,8,10,11,13,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step175639 : Forces 14 118 16 [1,3,15,0,8,10,11,13,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step181937 : Forces 14 118 17 [1,3,0,15,8,10,11,13,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181938 : Forces 14 118 17 [1,3,16,15,8,10,11,13,6,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181939 : Forces 14 118 17 [1,3,0,15,8,10,11,13,6,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175640 : Forces 14 118 16 [1,3,0,15,8,10,11,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175641 : Forces 14 118 16 [1,3,0,0,8,10,11,13,6,15,5,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step165037 : Forces 14 118 15 [1,3,0,0,8,10,11,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175639⟩, step175640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139648 : Forces 14 118 14 [1,3,0,0,8,10,11,13,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165037
  decide +kernel

theorem step139649 : Forces 14 118 14 [1,3,0,0,8,10,11,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step98701 : Forces 14 118 13 [1,3,0,0,8,10,11,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139646⟩, step139647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139648⟩, True.intro⟩, step139649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57641 : Forces 14 118 12 [1,3,0,0,8,10,11,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98701
  decide +kernel

theorem step139650 : Forces 14 118 14 [1,3,0,0,8,10,0,11,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139651 : Forces 14 118 14 [1,3,13,0,8,10,0,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175642 : Forces 14 118 16 [1,3,0,13,8,10,0,11,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175643 : Forces 14 118 16 [1,3,15,13,8,10,0,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step181940 : Forces 14 118 17 [1,3,0,13,8,10,15,11,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181941 : Forces 14 118 17 [1,3,16,13,8,10,15,11,6,0,5,7,2] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step181942 : Forces 14 118 17 [1,3,0,13,8,10,15,11,6,16,5,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step175644 : Forces 14 118 16 [1,3,0,13,8,10,15,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175645 : Forces 14 118 16 [1,3,0,13,8,10,0,11,6,15,5,7,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step165038 : Forces 14 118 15 [1,3,0,13,8,10,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175644⟩, True.intro⟩, True.intro⟩, step175645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139652 : Forces 14 118 14 [1,3,0,13,8,10,0,11,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165038
  decide +kernel

theorem step175646 : Forces 14 118 16 [1,3,0,0,8,10,13,11,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step175647 : Forces 14 118 16 [1,3,15,0,8,10,13,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step175648 : Forces 14 118 16 [1,3,0,15,8,10,13,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step175649 : Forces 14 118 16 [1,3,0,0,8,10,13,11,6,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xf34518828c2),(2,p 0xd24418820c2),(2,p 0x91c318818c2)] ?_
  decide +kernel

theorem step165039 : Forces 14 118 15 [1,3,0,0,8,10,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175647⟩, step175648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139653 : Forces 14 118 14 [1,3,0,0,8,10,13,11,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165039
  decide +kernel

theorem step139654 : Forces 14 118 14 [1,3,0,0,8,10,0,11,6,13,5,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step98702 : Forces 14 118 13 [1,3,0,0,8,10,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139651⟩, step139652⟩, True.intro⟩, True.intro⟩, step139653⟩, True.intro⟩, True.intro⟩, step139654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57642 : Forces 14 118 12 [1,3,0,0,8,10,0,11,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98702
  decide +kernel

theorem step57643 : Forces 14 118 12 [1,3,0,0,8,10,0,0,6,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step31388 : Forces 14 118 11 [1,3,0,0,8,10,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57639⟩, step57640⟩, True.intro⟩, True.intro⟩, step57641⟩, step57642⟩, True.intro⟩, step57643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57644 : Forces 14 118 12 [1,3,0,0,8,0,10,0,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57645 : Forces 14 118 12 [1,3,11,0,8,0,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139655 : Forces 14 118 14 [1,3,0,11,8,0,10,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139656 : Forces 14 118 14 [1,3,13,11,8,0,10,0,6,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d492a4a0e4473143188),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step139657 : Forces 14 118 14 [1,3,0,11,8,13,10,0,6,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c2c518828c2),(3,p 0x4210)] ?_
  decide +kernel

theorem step139658 : Forces 14 118 14 [1,3,0,11,8,0,10,13,6,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139659 : Forces 14 118 14 [1,3,0,11,8,0,10,0,6,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step98703 : Forces 14 118 13 [1,3,0,11,8,0,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139656⟩, True.intro⟩, True.intro⟩, step139657⟩, True.intro⟩, step139658⟩, True.intro⟩, step139659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57646 : Forces 14 118 12 [1,3,0,11,8,0,10,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98703
  decide +kernel

theorem step139660 : Forces 14 118 14 [1,3,0,0,8,11,10,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139661 : Forces 14 118 14 [1,3,13,0,8,11,10,0,6,0,5,7,2] [] Required := by
  refine priced 4 [(1,p 0xb94a4894202908),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step139662 : Forces 14 118 14 [1,3,0,13,8,11,10,0,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step139663 : Forces 14 118 14 [1,3,0,0,8,11,10,13,6,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step139664 : Forces 14 118 14 [1,3,0,0,8,11,10,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step98704 : Forces 14 118 13 [1,3,0,0,8,11,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139661⟩, step139662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139663⟩, True.intro⟩, step139664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57647 : Forces 14 118 12 [1,3,0,0,8,11,10,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98704
  decide +kernel

theorem step139665 : Forces 14 118 14 [1,3,0,0,8,0,10,11,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139666 : Forces 14 118 14 [1,3,13,0,8,0,10,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step139667 : Forces 14 118 14 [1,3,0,13,8,0,10,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step139668 : Forces 14 118 14 [1,3,0,0,8,13,10,11,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step139669 : Forces 14 118 14 [1,3,0,0,8,0,10,11,6,13,5,7,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step98705 : Forces 14 118 13 [1,3,0,0,8,0,10,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139666⟩, step139667⟩, True.intro⟩, step139668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57648 : Forces 14 118 12 [1,3,0,0,8,0,10,11,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98705
  decide +kernel

theorem step57649 : Forces 14 118 12 [1,3,0,0,8,0,10,0,6,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31389 : Forces 14 118 11 [1,3,0,0,8,0,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57645⟩, step57646⟩, True.intro⟩, step57647⟩, True.intro⟩, step57648⟩, True.intro⟩, step57649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57650 : Forces 14 118 12 [1,3,0,0,8,0,0,10,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step57651 : Forces 14 118 12 [1,3,11,0,8,0,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57652 : Forces 14 118 12 [1,3,0,11,8,0,0,10,6,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b354916a4134c831439882c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step139670 : Forces 14 118 14 [1,3,0,0,8,11,0,10,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139671 : Forces 14 118 14 [1,3,13,0,8,11,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step175650 : Forces 14 118 16 [1,3,0,13,8,11,0,10,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175651 : Forces 14 118 16 [1,3,15,13,8,11,0,10,6,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step185409 : Forces 14 118 18 [1,3,0,13,8,11,15,10,6,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185410 : Forces 14 118 18 [1,3,17,13,8,11,15,10,6,0,5,7,2] [] Required := by
  refine collision 0 5 5 9 42 ?_
  decide +kernel

theorem step185411 : Forces 14 118 18 [1,3,0,13,8,11,15,10,6,17,5,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step181943 : Forces 14 118 17 [1,3,0,13,8,11,15,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step185409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175652 : Forces 14 118 16 [1,3,0,13,8,11,15,10,6,0,5,7,2] [] Required := by
  refine advance 7 9 ?_ step181943
  decide +kernel

theorem step175653 : Forces 14 118 16 [1,3,0,13,8,11,0,10,6,15,5,7,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step165040 : Forces 14 118 15 [1,3,0,13,8,11,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175652⟩, True.intro⟩, True.intro⟩, step175653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139672 : Forces 14 118 14 [1,3,0,13,8,11,0,10,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165040
  decide +kernel

theorem step175654 : Forces 14 118 16 [1,3,0,0,8,11,13,10,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step175655 : Forces 14 118 16 [1,3,15,0,8,11,13,10,6,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step175656 : Forces 14 118 16 [1,3,0,15,8,11,13,10,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step175657 : Forces 14 118 16 [1,3,0,0,8,11,13,10,6,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step165041 : Forces 14 118 15 [1,3,0,0,8,11,13,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175655⟩, step175656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139673 : Forces 14 118 14 [1,3,0,0,8,11,13,10,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165041
  decide +kernel

theorem step139674 : Forces 14 118 14 [1,3,0,0,8,11,0,10,6,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step98706 : Forces 14 118 13 [1,3,0,0,8,11,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139671⟩, step139672⟩, True.intro⟩, True.intro⟩, step139673⟩, True.intro⟩, True.intro⟩, step139674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57653 : Forces 14 118 12 [1,3,0,0,8,11,0,10,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98706
  decide +kernel

theorem step139675 : Forces 14 118 14 [1,3,0,0,8,0,11,10,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139676 : Forces 14 118 14 [1,3,13,0,8,0,11,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step139677 : Forces 14 118 14 [1,3,0,13,8,0,11,10,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step139678 : Forces 14 118 14 [1,3,0,0,8,13,11,10,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step139679 : Forces 14 118 14 [1,3,0,0,8,0,11,10,6,13,5,7,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step98707 : Forces 14 118 13 [1,3,0,0,8,0,11,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139676⟩, step139677⟩, True.intro⟩, step139678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57654 : Forces 14 118 12 [1,3,0,0,8,0,11,10,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98707
  decide +kernel

theorem step57655 : Forces 14 118 12 [1,3,0,0,8,0,0,10,6,11,5,7,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step31390 : Forces 14 118 11 [1,3,0,0,8,0,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57651⟩, step57652⟩, True.intro⟩, step57653⟩, step57654⟩, True.intro⟩, True.intro⟩, step57655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31391 : Forces 14 118 11 [1,3,0,0,8,0,0,0,6,10,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step17213 : Forces 14 118 10 [1,3,0,0,8,0,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step31385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31386⟩, step31387⟩, True.intro⟩, step31388⟩, step31389⟩, step31390⟩, True.intro⟩, step31391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8351 : Forces 14 118 9 [1,3,0,0,8,0,0,0,6,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step17213
  decide +kernel

end Pure14L118
