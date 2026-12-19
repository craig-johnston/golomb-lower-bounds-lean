import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16412 : Forces 13 101 8 [1,4,6,0,0,3,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62278a41852082902),(1,p 0x196594d320e61e68841842082102),(1,p 0x196534d11ce61a2908)] ?_
  decide +kernel

theorem step16413 : Forces 13 101 8 [1,4,6,7,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(267,p 0xcb2cb2a9473111ca40c51862883142),(133,p 0x32cb2aa649cc3c62903146),(133,p 0x1965955320e61e3148),(134,p 0x196594d320e61e3148),(133,p 0x196574d320e61e3148),(133,p 0x196554d120e61a2948),(1067,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step16414 : Forces 13 101 8 [1,4,6,0,7,3,0,0,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step16415 : Forces 13 101 8 [1,4,6,0,0,3,7,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step36613 : Forces 13 101 9 [1,4,6,0,0,3,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step36614 : Forces 13 101 9 [1,4,6,8,0,3,0,7,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step36615 : Forces 13 101 9 [1,4,6,0,8,3,0,7,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step36616 : Forces 13 101 9 [1,4,6,0,0,3,8,7,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step77357 : Forces 13 101 10 [1,4,6,0,0,3,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step77358 : Forces 13 101 10 [1,4,6,9,0,3,0,7,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step77359 : Forces 13 101 10 [1,4,6,0,9,3,0,7,8,0,0,2] [] Required := by
  refine priced 9999 [(149,p 0x32c98a48c520a92730939488e41862083102),(448,p 0x32c98a48c520a92730939478c41862083102),(149,p 0x32c98a48b520992730939478c41862083102),(299,p 0x19294a1e39cc),(1045,p 0x64a52839ce),(1492,p 0x2e5294)] ?_
  decide +kernel

theorem step77360 : Forces 13 101 10 [1,4,6,0,0,3,9,7,8,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x64a5286922106)] ?_
  decide +kernel

theorem step77361 : Forces 13 101 10 [1,4,6,0,0,3,0,7,8,9,0,2] [] Required := by
  refine priced 10001 [(500,p 0x3262d4316918b41528e62268c41862083102),(667,p 0x19316a16b49120e61a48841842082102),(1000,p 0x18b58f1ce61a2108),(333,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step77362 : Forces 13 101 10 [1,4,6,0,0,3,0,7,8,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step36617 : Forces 13 101 9 [1,4,6,0,0,3,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step77357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77358⟩, step77359⟩, True.intro⟩, step77360⟩, True.intro⟩, True.intro⟩, step77361⟩, step77362⟩, True.intro⟩
  decide +kernel

theorem step77363 : Forces 13 101 10 [1,4,6,0,0,3,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step77364 : Forces 13 101 10 [1,4,6,9,0,3,0,7,0,8,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77365 : Forces 13 101 10 [1,4,6,0,9,3,0,7,0,8,0,2] [] Required := by
  refine priced 9998 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0xc5ac4a523c73982108),(1428,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step77366 : Forces 13 101 10 [1,4,6,0,0,3,9,7,0,8,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step77367 : Forces 13 101 10 [1,4,6,0,0,3,0,7,9,8,0,2] [] Required := by
  refine priced 10001 [(500,p 0x3262d4316918b41528e62268c41862083102),(667,p 0x19316a16b49120e61a48841842082102),(1000,p 0x18b58f1ce61a2108),(333,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step77368 : Forces 13 101 10 [1,4,6,0,0,3,0,7,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step36618 : Forces 13 101 9 [1,4,6,0,0,3,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step77363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77364⟩, step77365⟩, True.intro⟩, step77366⟩, True.intro⟩, step77367⟩, True.intro⟩, step77368⟩, True.intro⟩
  decide +kernel

theorem step36619 : Forces 13 101 9 [1,4,6,0,0,3,0,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step16416 : Forces 13 101 8 [1,4,6,0,0,3,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step36613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36614⟩, step36615⟩, True.intro⟩, step36616⟩, True.intro⟩, step36617⟩, step36618⟩, step36619⟩, True.intro⟩
  decide +kernel

theorem step36620 : Forces 13 101 9 [1,4,6,0,0,3,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step36621 : Forces 13 101 9 [1,4,6,8,0,3,0,0,7,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step36622 : Forces 13 101 9 [1,4,6,0,8,3,0,0,7,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step36623 : Forces 13 101 9 [1,4,6,0,0,3,8,0,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step77369 : Forces 13 101 10 [1,4,6,0,0,3,0,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step77370 : Forces 13 101 10 [1,4,6,9,0,3,0,8,7,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step77371 : Forces 13 101 10 [1,4,6,0,9,3,0,8,7,0,0,2] [] Required := by
  refine priced 9999 [(149,p 0x32c98a48c520a92730939488e41862083102),(448,p 0x32c98a48c520a92730939478c41862083102),(149,p 0x32c98a48b520992730939478c41862083102),(299,p 0x19294a1e39cc),(1045,p 0x64a52839ce),(1492,p 0x2e5294)] ?_
  decide +kernel

theorem step77372 : Forces 13 101 10 [1,4,6,0,0,3,9,8,7,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x64a5286922106)] ?_
  decide +kernel

theorem step77373 : Forces 13 101 10 [1,4,6,0,0,3,0,8,7,9,0,2] [] Required := by
  refine priced 10001 [(500,p 0x3262d4316918b41528e62268c41862083102),(667,p 0x19316a16b49120e61a48841842082102),(1000,p 0x18b58f1ce61a2108),(333,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step77374 : Forces 13 101 10 [1,4,6,0,0,3,0,8,7,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step36624 : Forces 13 101 9 [1,4,6,0,0,3,0,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step77369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77370⟩, step77371⟩, True.intro⟩, step77372⟩, True.intro⟩, True.intro⟩, step77373⟩, step77374⟩, True.intro⟩
  decide +kernel

theorem step36625 : Forces 13 101 9 [1,4,6,0,0,3,0,0,7,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d265528e62278c41862083102),(2,p 0x64c5a862d255320e61e68841842082102),(3,p 0xc96b5133c73986922106),(1,p 0x62d64cf1ce61a2108),(1,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step36626 : Forces 13 101 9 [1,4,6,0,0,3,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step16417 : Forces 13 101 8 [1,4,6,0,0,3,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step36620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36621⟩, step36622⟩, True.intro⟩, step36623⟩, step36624⟩, True.intro⟩, step36625⟩, step36626⟩, True.intro⟩
  decide +kernel

theorem step36627 : Forces 13 101 9 [1,4,6,0,0,3,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step36628 : Forces 13 101 9 [1,4,6,8,0,3,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(119,p 0x64c5a8caaa92731120a40e51872883942),(357,p 0xc98b51955320e61e3148),(476,p 0xc98b51555120e61a3148),(358,p 0xc98b5154d120e61a3148),(952,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step36629 : Forces 13 101 9 [1,4,6,0,8,3,0,0,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step36630 : Forces 13 101 9 [1,4,6,0,0,3,8,0,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step77375 : Forces 13 101 10 [1,4,6,0,0,3,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step77376 : Forces 13 101 10 [1,4,6,9,0,3,0,8,0,7,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77377 : Forces 13 101 10 [1,4,6,0,9,3,0,8,0,7,0,2] [] Required := by
  refine priced 9998 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0xc5ac4a523c73982108),(1428,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step77378 : Forces 13 101 10 [1,4,6,0,0,3,9,8,0,7,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step77379 : Forces 13 101 10 [1,4,6,0,0,3,0,8,9,7,0,2] [] Required := by
  refine priced 10001 [(500,p 0x3262d4316918b41528e62268c41862083102),(667,p 0x19316a16b49120e61a48841842082102),(1000,p 0x18b58f1ce61a2108),(333,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step77380 : Forces 13 101 10 [1,4,6,0,0,3,0,8,0,7,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step36631 : Forces 13 101 9 [1,4,6,0,0,3,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step77375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77376⟩, step77377⟩, True.intro⟩, step77378⟩, True.intro⟩, step77379⟩, True.intro⟩, step77380⟩, True.intro⟩
  decide +kernel

theorem step77381 : Forces 13 101 10 [1,4,6,0,0,3,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62278a41852082902),(1,p 0x64c5a862d24d320e61e68841842082102),(1,p 0x3262d44d11ce61a2908)] ?_
  decide +kernel

theorem step77382 : Forces 13 101 10 [1,4,6,9,0,3,0,0,8,7,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step77383 : Forces 13 101 10 [1,4,6,0,9,3,0,0,8,7,0,2] [] Required := by
  refine priced 10003 [(509,p 0x3262d4316932a92730939478c41862083102),(232,p 0x3262d431692a990730839478c41862083102),(92,p 0x19316a2688e73073942908),(93,p 0x19316a2278e73073942908),(1898,p 0x316b2239ce)] ?_
  decide +kernel

theorem step77384 : Forces 13 101 10 [1,4,6,0,0,3,9,0,8,7,0,2] [] Required := by
  refine priced 8 [(1,p 0x3262d431692a4a0e25061e68a41842082102),(1,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step77385 : Forces 13 101 10 [1,4,6,0,0,3,0,9,8,7,0,2] [] Required := by
  refine priced 10001 [(500,p 0x3262d4316918b41528e62268c41862083102),(667,p 0x19316a16b49120e61a48841842082102),(1000,p 0x18b58f1ce61a2108),(333,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step77386 : Forces 13 101 10 [1,4,6,0,0,3,0,0,8,7,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step36632 : Forces 13 101 9 [1,4,6,0,0,3,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step77381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77382⟩, step77383⟩, True.intro⟩, step77384⟩, step77385⟩, True.intro⟩, True.intro⟩, step77386⟩, True.intro⟩
  decide +kernel

theorem step36633 : Forces 13 101 9 [1,4,6,0,0,3,0,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step16418 : Forces 13 101 8 [1,4,6,0,0,3,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step36627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36628⟩, step36629⟩, True.intro⟩, step36630⟩, step36631⟩, step36632⟩, True.intro⟩, step36633⟩, True.intro⟩
  decide +kernel

theorem step16419 : Forces 13 101 8 [1,4,6,0,0,3,0,0,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x154d11ce7162108)] ?_
  decide +kernel

theorem step7530 : Forces 13 101 7 [1,4,6,0,0,3,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step16412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16413⟩, step16414⟩, True.intro⟩, step16415⟩, step16416⟩, step16417⟩, step16418⟩, step16419⟩, True.intro⟩
  decide +kernel

theorem step16420 : Forces 13 101 8 [1,4,0,6,0,3,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step16421 : Forces 13 101 8 [1,4,7,6,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(267,p 0xcb2cb2a9473111ca40c51862883142),(133,p 0x32cb2aa649cc3c62903146),(133,p 0x1965955320e61e3148),(134,p 0x196594d320e61e3148),(133,p 0x196574d320e61e3148),(133,p 0x196554d120e61a2948),(1067,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step16422 : Forces 13 101 8 [1,4,0,6,7,3,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2cb2a92730839441c834618830c2),(454,p 0xcb2caa990730739439c834518828c2),(1818,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step36634 : Forces 13 101 9 [1,4,0,6,0,3,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step36635 : Forces 13 101 9 [1,4,8,6,0,3,7,0,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x659655290712831120a40e51872883942),(530,p 0xcb2ca64a0e25061e3148),(455,p 0xcb2ca64a0e21061e3148),(530,p 0xcb2aa64a0e21061e3148),(379,p 0x6594d321071a2948)] ?_
  decide +kernel

theorem step36636 : Forces 13 101 9 [1,4,0,6,8,3,7,0,0,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x659659290714830a41442083c718838c2),(476,p 0xcb2aa6420e1c318818c2),(477,p 0x32ca642101c318818c2),(952,p 0x32aa64210)] ?_
  decide +kernel

theorem step77387 : Forces 13 101 10 [1,4,0,6,0,3,7,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step77388 : Forces 13 101 10 [1,4,9,6,0,3,7,8,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step77389 : Forces 13 101 10 [1,4,0,6,9,3,7,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step77390 : Forces 13 101 10 [1,4,0,6,0,3,7,8,9,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step214359 : Forces 13 101 12 [1,4,0,6,0,3,7,8,0,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step214360 : Forces 13 101 12 [1,4,11,6,0,3,7,8,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step214361 : Forces 13 101 12 [1,4,0,6,11,3,7,8,0,9,0,2] [] Required := by
  refine priced 9999 [(86,p 0x19316a326250312718930c4944a4844818840c2),(29,p 0x19316a32625031271893094944a4844818840c2),(86,p 0xc98b519312818938c4984a4a3c718838c2),(891,p 0x3262d46494a04a4e24418820c2),(431,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step214362 : Forces 13 101 12 [1,4,0,6,0,3,7,8,11,9,0,2] [] Required := by
  refine priced 10002 [(441,p 0x64c5a862d2316826394834618820c2),(147,p 0x64c5a862d231681e314824418820c2),(687,p 0x3262d431691e314824418820c2),(49,p 0x3262d431691e31481c318818c2),(147,p 0xc5ac314a1c318818c2)] ?_
  decide +kernel

theorem step306914 : Forces 13 101 13 [1,4,0,6,0,3,7,8,0,9,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step306915 : Forces 13 101 13 [1,4,12,6,0,3,7,8,0,9,11,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step306916 : Forces 13 101 13 [1,4,0,6,12,3,7,8,0,9,11,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step306917 : Forces 13 101 13 [1,4,0,6,0,3,7,8,12,9,11,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step214363 : Forces 13 101 12 [1,4,0,6,0,3,7,8,0,9,11,2] [] Required := by
  refine splitGap ?_ step306914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306915⟩, True.intro⟩, step306916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137588 : Forces 13 101 11 [1,4,0,6,0,3,7,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step214359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214360⟩, True.intro⟩, step214361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214362⟩, True.intro⟩, step214363⟩, True.intro⟩
  decide +kernel

theorem step77391 : Forces 13 101 10 [1,4,0,6,0,3,7,8,0,9,0,2] [] Required := by
  refine advance 5 7 ?_ step137588
  decide +kernel

theorem step306918 : Forces 13 101 13 [1,4,0,6,0,3,7,8,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step306919 : Forces 13 101 13 [1,4,12,6,0,3,7,8,0,0,9,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step306920 : Forces 13 101 13 [1,4,0,6,12,3,7,8,0,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step306921 : Forces 13 101 13 [1,4,0,6,0,3,7,8,12,0,9,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step379480 : Forces 13 101 14 [1,4,0,6,0,3,7,8,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379481 : Forces 13 101 14 [1,4,13,6,0,3,7,8,0,12,9,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step379482 : Forces 13 101 14 [1,4,0,6,13,3,7,8,0,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step379483 : Forces 13 101 14 [1,4,0,6,0,3,7,8,13,12,9,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step306922 : Forces 13 101 13 [1,4,0,6,0,3,7,8,0,12,9,2] [] Required := by
  refine splitGap ?_ step379480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379481⟩, True.intro⟩, step379482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214364 : Forces 13 101 12 [1,4,0,6,0,3,7,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step306918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306919⟩, True.intro⟩, step306920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306921⟩, step306922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137589 : Forces 13 101 11 [1,4,0,6,0,3,7,8,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step214364
  decide +kernel

theorem step77392 : Forces 13 101 10 [1,4,0,6,0,3,7,8,0,0,9,2] [] Required := by
  refine advance 5 7 ?_ step137589
  decide +kernel

theorem step36637 : Forces 13 101 9 [1,4,0,6,0,3,7,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step77387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77388⟩, True.intro⟩, step77389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77390⟩, step77391⟩, step77392⟩, True.intro⟩
  decide +kernel

theorem step36638 : Forces 13 101 9 [1,4,0,6,0,3,7,0,8,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step77393 : Forces 13 101 10 [1,4,0,6,0,3,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step77394 : Forces 13 101 10 [1,4,9,6,0,3,7,0,0,8,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d4655290712831120a40e51872883942),(690,p 0x64c5a8ca64a0e21061e3148),(1207,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step77395 : Forces 13 101 10 [1,4,0,6,9,3,7,0,0,8,0,2] [] Required := by
  refine priced 10002 [(278,p 0x3262d4659290714830941442083c718838c2),(694,p 0xc98b5194c941c420c24418820c2),(417,p 0xc98b5154c841c420c24318818c2),(972,p 0x316b264210)] ?_
  decide +kernel

theorem step214365 : Forces 13 101 12 [1,4,0,6,0,3,7,9,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step214366 : Forces 13 101 12 [1,4,11,6,0,3,7,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step214367 : Forces 13 101 12 [1,4,0,6,11,3,7,9,0,8,0,2] [] Required := by
  refine priced 9999 [(86,p 0x19316a326250312718930c4944a4844818840c2),(29,p 0x19316a32625031271893094944a4844818840c2),(86,p 0xc98b519312818938c4984a4a3c718838c2),(891,p 0x3262d46494a04a4e24418820c2),(431,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step214368 : Forces 13 101 12 [1,4,0,6,0,3,7,9,11,8,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step214369 : Forces 13 101 12 [1,4,0,6,0,3,7,9,0,8,11,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step137590 : Forces 13 101 11 [1,4,0,6,0,3,7,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step214365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214366⟩, True.intro⟩, step214367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214368⟩, True.intro⟩, step214369⟩, True.intro⟩
  decide +kernel

theorem step77396 : Forces 13 101 10 [1,4,0,6,0,3,7,9,0,8,0,2] [] Required := by
  refine advance 5 7 ?_ step137590
  decide +kernel

theorem step77397 : Forces 13 101 10 [1,4,0,6,0,3,7,0,9,8,0,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a4a0e25061e394824418820c2),(556,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step306923 : Forces 13 101 13 [1,4,0,6,0,3,7,0,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step306924 : Forces 13 101 13 [1,4,12,6,0,3,7,0,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step379484 : Forces 13 101 14 [1,4,0,6,12,3,7,0,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step379485 : Forces 13 101 14 [1,4,13,6,12,3,7,0,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step419694 : Forces 13 101 15 [1,4,0,6,12,3,7,13,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step419695 : Forces 13 101 15 [1,4,14,6,12,3,7,13,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419696 : Forces 13 101 15 [1,4,0,6,12,3,7,13,14,8,9,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step379486 : Forces 13 101 14 [1,4,0,6,12,3,7,13,0,8,9,2] [] Required := by
  refine splitGap ?_ step419694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379487 : Forces 13 101 14 [1,4,0,6,12,3,7,0,13,8,9,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step306925 : Forces 13 101 13 [1,4,0,6,12,3,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step379484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379486⟩, step379487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306926 : Forces 13 101 13 [1,4,0,6,0,3,7,12,0,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step379488 : Forces 13 101 14 [1,4,0,6,0,3,7,0,12,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379489 : Forces 13 101 14 [1,4,13,6,0,3,7,0,12,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step379490 : Forces 13 101 14 [1,4,0,6,13,3,7,0,12,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step379491 : Forces 13 101 14 [1,4,0,6,0,3,7,13,12,8,9,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step306927 : Forces 13 101 13 [1,4,0,6,0,3,7,0,12,8,9,2] [] Required := by
  refine splitGap ?_ step379488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379489⟩, True.intro⟩, step379490⟩, True.intro⟩, True.intro⟩, step379491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214370 : Forces 13 101 12 [1,4,0,6,0,3,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step306923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306924⟩, True.intro⟩, step306925⟩, True.intro⟩, True.intro⟩, step306926⟩, step306927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137591 : Forces 13 101 11 [1,4,0,6,0,3,7,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step214370
  decide +kernel

theorem step77398 : Forces 13 101 10 [1,4,0,6,0,3,7,0,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step137591
  decide +kernel

theorem step36639 : Forces 13 101 9 [1,4,0,6,0,3,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step77393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77394⟩, True.intro⟩, step77395⟩, True.intro⟩, True.intro⟩, step77396⟩, step77397⟩, True.intro⟩, step77398⟩, True.intro⟩
  decide +kernel

theorem step36640 : Forces 13 101 9 [1,4,0,6,0,3,7,0,0,0,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16423 : Forces 13 101 8 [1,4,0,6,0,3,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step36634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36635⟩, True.intro⟩, step36636⟩, True.intro⟩, True.intro⟩, step36637⟩, step36638⟩, step36639⟩, step36640⟩, True.intro⟩
  decide +kernel

end Pure13L101
