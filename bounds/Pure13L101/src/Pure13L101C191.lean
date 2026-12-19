import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24594 : Forces 13 101 9 [1,2,0,0,7,0,6,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step24595 : Forces 13 101 9 [1,2,8,0,7,0,6,0,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44831468a41852082902),(2,p 0x154c8420318c)] ?_
  decide +kernel

theorem step106581 : Forces 13 101 11 [1,2,0,8,7,0,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step106582 : Forces 13 101 11 [1,2,10,8,7,0,6,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step172529 : Forces 13 101 12 [1,2,0,8,7,10,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172530 : Forces 13 101 12 [1,2,11,8,7,10,6,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step172531 : Forces 13 101 12 [1,2,0,8,7,10,6,11,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step260507 : Forces 13 101 13 [1,2,0,8,7,10,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260508 : Forces 13 101 13 [1,2,12,8,7,10,6,0,11,0,5,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step260509 : Forces 13 101 13 [1,2,0,8,7,10,6,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step260510 : Forces 13 101 13 [1,2,0,8,7,10,6,0,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172532 : Forces 13 101 12 [1,2,0,8,7,10,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step260507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260509⟩, True.intro⟩, step260510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172533 : Forces 13 101 12 [1,2,0,8,7,10,6,0,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106583 : Forces 13 101 11 [1,2,0,8,7,10,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172531⟩, step172532⟩, step172533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172534 : Forces 13 101 12 [1,2,0,8,7,0,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172535 : Forces 13 101 12 [1,2,11,8,7,0,6,10,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step260511 : Forces 13 101 13 [1,2,0,8,7,11,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260512 : Forces 13 101 13 [1,2,12,8,7,11,6,10,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step352183 : Forces 13 101 14 [1,2,0,8,7,11,6,10,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352184 : Forces 13 101 14 [1,2,13,8,7,11,6,10,12,0,5,4] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step352185 : Forces 13 101 14 [1,2,0,8,7,11,6,10,12,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step260513 : Forces 13 101 13 [1,2,0,8,7,11,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step352183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260514 : Forces 13 101 13 [1,2,0,8,7,11,6,10,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172536 : Forces 13 101 12 [1,2,0,8,7,11,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step260511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260513⟩, step260514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260515 : Forces 13 101 13 [1,2,0,8,7,0,6,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260516 : Forces 13 101 13 [1,2,12,8,7,0,6,10,11,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step260517 : Forces 13 101 13 [1,2,0,8,7,12,6,10,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260518 : Forces 13 101 13 [1,2,0,8,7,0,6,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172537 : Forces 13 101 12 [1,2,0,8,7,0,6,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step260515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260516⟩, True.intro⟩, True.intro⟩, step260517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172538 : Forces 13 101 12 [1,2,0,8,7,0,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106584 : Forces 13 101 11 [1,2,0,8,7,0,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172535⟩, True.intro⟩, True.intro⟩, step172536⟩, True.intro⟩, True.intro⟩, step172537⟩, step172538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172539 : Forces 13 101 12 [1,2,0,8,7,0,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step172540 : Forces 13 101 12 [1,2,11,8,7,0,6,0,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step260519 : Forces 13 101 13 [1,2,0,8,7,11,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260520 : Forces 13 101 13 [1,2,12,8,7,11,6,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step260521 : Forces 13 101 13 [1,2,0,8,7,11,6,12,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260522 : Forces 13 101 13 [1,2,0,8,7,11,6,0,10,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172541 : Forces 13 101 12 [1,2,0,8,7,11,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step260519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260521⟩, True.intro⟩, step260522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260523 : Forces 13 101 13 [1,2,0,8,7,0,6,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260524 : Forces 13 101 13 [1,2,12,8,7,0,6,11,10,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step260525 : Forces 13 101 13 [1,2,0,8,7,12,6,11,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260526 : Forces 13 101 13 [1,2,0,8,7,0,6,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172542 : Forces 13 101 12 [1,2,0,8,7,0,6,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step260523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260524⟩, True.intro⟩, True.intro⟩, step260525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260527 : Forces 13 101 13 [1,2,0,8,7,0,6,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step260528 : Forces 13 101 13 [1,2,12,8,7,0,6,0,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step352186 : Forces 13 101 14 [1,2,0,8,7,12,6,0,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step352187 : Forces 13 101 14 [1,2,13,8,7,12,6,0,10,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352188 : Forces 13 101 14 [1,2,0,8,7,12,6,13,10,11,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step260529 : Forces 13 101 13 [1,2,0,8,7,12,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step352186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352189 : Forces 13 101 14 [1,2,0,8,7,0,6,12,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step352190 : Forces 13 101 14 [1,2,13,8,7,0,6,12,10,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352191 : Forces 13 101 14 [1,2,0,8,7,13,6,12,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step260530 : Forces 13 101 13 [1,2,0,8,7,0,6,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step352189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352190⟩, True.intro⟩, True.intro⟩, step352191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172543 : Forces 13 101 12 [1,2,0,8,7,0,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step260527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260528⟩, True.intro⟩, True.intro⟩, step260529⟩, True.intro⟩, step260530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106585 : Forces 13 101 11 [1,2,0,8,7,0,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172540⟩, True.intro⟩, True.intro⟩, step172541⟩, True.intro⟩, step172542⟩, True.intro⟩, step172543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106586 : Forces 13 101 11 [1,2,0,8,7,0,6,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step55014 : Forces 13 101 10 [1,2,0,8,7,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106582⟩, True.intro⟩, True.intro⟩, step106583⟩, True.intro⟩, step106584⟩, step106585⟩, step106586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24596 : Forces 13 101 9 [1,2,0,8,7,0,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55014
  decide +kernel

theorem step106587 : Forces 13 101 11 [1,2,0,0,7,8,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step106588 : Forces 13 101 11 [1,2,10,0,7,8,6,0,0,0,5,4] [] Required := by
  refine priced 2 [(1,p 0x174c84202108),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step172544 : Forces 13 101 12 [1,2,0,10,7,8,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172545 : Forces 13 101 12 [1,2,11,10,7,8,6,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step172546 : Forces 13 101 12 [1,2,0,10,7,8,6,11,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step260531 : Forces 13 101 13 [1,2,0,10,7,8,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260532 : Forces 13 101 13 [1,2,12,10,7,8,6,0,11,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step352192 : Forces 13 101 14 [1,2,0,10,7,8,6,12,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352193 : Forces 13 101 14 [1,2,13,10,7,8,6,12,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step352194 : Forces 13 101 14 [1,2,0,10,7,8,6,12,11,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step260533 : Forces 13 101 13 [1,2,0,10,7,8,6,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step352192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260534 : Forces 13 101 13 [1,2,0,10,7,8,6,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172547 : Forces 13 101 12 [1,2,0,10,7,8,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step260531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260533⟩, True.intro⟩, step260534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260535 : Forces 13 101 13 [1,2,0,10,7,8,6,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step260536 : Forces 13 101 13 [1,2,12,10,7,8,6,0,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step352195 : Forces 13 101 14 [1,2,0,10,7,8,6,12,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352196 : Forces 13 101 14 [1,2,13,10,7,8,6,12,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352197 : Forces 13 101 14 [1,2,0,10,7,8,6,12,13,11,5,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step260537 : Forces 13 101 13 [1,2,0,10,7,8,6,12,0,11,5,4] [] Required := by
  refine splitGap ?_ step352195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352198 : Forces 13 101 14 [1,2,0,10,7,8,6,0,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step352199 : Forces 13 101 14 [1,2,13,10,7,8,6,0,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352200 : Forces 13 101 14 [1,2,0,10,7,8,6,13,12,11,5,4] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step260538 : Forces 13 101 13 [1,2,0,10,7,8,6,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step352198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172548 : Forces 13 101 12 [1,2,0,10,7,8,6,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step260535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260537⟩, step260538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106589 : Forces 13 101 11 [1,2,0,10,7,8,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172546⟩, step172547⟩, step172548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172549 : Forces 13 101 12 [1,2,0,0,7,8,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172550 : Forces 13 101 12 [1,2,11,0,7,8,6,10,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260539 : Forces 13 101 13 [1,2,0,11,7,8,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260540 : Forces 13 101 13 [1,2,12,11,7,8,6,10,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step352201 : Forces 13 101 14 [1,2,0,11,7,8,6,10,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352202 : Forces 13 101 14 [1,2,13,11,7,8,6,10,12,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step352203 : Forces 13 101 14 [1,2,0,11,7,8,6,10,12,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step260541 : Forces 13 101 13 [1,2,0,11,7,8,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step352201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260542 : Forces 13 101 13 [1,2,0,11,7,8,6,10,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172551 : Forces 13 101 12 [1,2,0,11,7,8,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step260539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260541⟩, step260542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172552 : Forces 13 101 12 [1,2,0,0,7,8,6,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step172553 : Forces 13 101 12 [1,2,0,0,7,8,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106590 : Forces 13 101 11 [1,2,0,0,7,8,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172550⟩, step172551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172552⟩, step172553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172554 : Forces 13 101 12 [1,2,0,0,7,8,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step172555 : Forces 13 101 12 [1,2,11,0,7,8,6,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260543 : Forces 13 101 13 [1,2,0,11,7,8,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260544 : Forces 13 101 13 [1,2,12,11,7,8,6,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260545 : Forces 13 101 13 [1,2,0,11,7,8,6,12,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260546 : Forces 13 101 13 [1,2,0,11,7,8,6,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172556 : Forces 13 101 12 [1,2,0,11,7,8,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step260543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260545⟩, True.intro⟩, step260546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172557 : Forces 13 101 12 [1,2,0,0,7,8,6,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step172558 : Forces 13 101 12 [1,2,0,0,7,8,6,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step106591 : Forces 13 101 11 [1,2,0,0,7,8,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172555⟩, step172556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172557⟩, True.intro⟩, step172558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106592 : Forces 13 101 11 [1,2,0,0,7,8,6,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step55015 : Forces 13 101 10 [1,2,0,0,7,8,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106588⟩, step106589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106590⟩, step106591⟩, step106592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24597 : Forces 13 101 9 [1,2,0,0,7,8,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55015
  decide +kernel

theorem step106593 : Forces 13 101 11 [1,2,0,0,7,0,6,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step106594 : Forces 13 101 11 [1,2,10,0,7,0,6,8,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step172559 : Forces 13 101 12 [1,2,0,10,7,0,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172560 : Forces 13 101 12 [1,2,11,10,7,0,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step172561 : Forces 13 101 12 [1,2,0,10,7,11,6,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step260547 : Forces 13 101 13 [1,2,0,10,7,0,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260548 : Forces 13 101 13 [1,2,12,10,7,0,6,8,11,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step260549 : Forces 13 101 13 [1,2,0,10,7,12,6,8,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step260550 : Forces 13 101 13 [1,2,0,10,7,0,6,8,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step172562 : Forces 13 101 12 [1,2,0,10,7,0,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step260547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260548⟩, True.intro⟩, True.intro⟩, step260549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260551 : Forces 13 101 13 [1,2,0,10,7,0,6,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260552 : Forces 13 101 13 [1,2,12,10,7,0,6,8,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352204 : Forces 13 101 14 [1,2,0,10,7,12,6,8,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352205 : Forces 13 101 14 [1,2,13,10,7,12,6,8,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352206 : Forces 13 101 14 [1,2,0,10,7,12,6,8,13,11,5,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step260553 : Forces 13 101 13 [1,2,0,10,7,12,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step352204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260554 : Forces 13 101 13 [1,2,0,10,7,0,6,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172563 : Forces 13 101 12 [1,2,0,10,7,0,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step260551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260552⟩, True.intro⟩, True.intro⟩, step260553⟩, True.intro⟩, True.intro⟩, step260554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106595 : Forces 13 101 11 [1,2,0,10,7,0,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172560⟩, True.intro⟩, True.intro⟩, step172561⟩, True.intro⟩, True.intro⟩, step172562⟩, step172563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172564 : Forces 13 101 12 [1,2,0,0,7,10,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172565 : Forces 13 101 12 [1,2,11,0,7,10,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step260555 : Forces 13 101 13 [1,2,0,11,7,10,6,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260556 : Forces 13 101 13 [1,2,12,11,7,10,6,8,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352207 : Forces 13 101 14 [1,2,0,11,7,10,6,8,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352208 : Forces 13 101 14 [1,2,13,11,7,10,6,8,12,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step352209 : Forces 13 101 14 [1,2,0,11,7,10,6,8,12,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step260557 : Forces 13 101 13 [1,2,0,11,7,10,6,8,12,0,5,4] [] Required := by
  refine splitGap ?_ step352207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260558 : Forces 13 101 13 [1,2,0,11,7,10,6,8,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172566 : Forces 13 101 12 [1,2,0,11,7,10,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step260555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260557⟩, step260558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260559 : Forces 13 101 13 [1,2,0,0,7,10,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260560 : Forces 13 101 13 [1,2,12,0,7,10,6,8,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step260561 : Forces 13 101 13 [1,2,0,12,7,10,6,8,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step260562 : Forces 13 101 13 [1,2,0,0,7,10,6,8,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172567 : Forces 13 101 12 [1,2,0,0,7,10,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step260559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260560⟩, step260561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172568 : Forces 13 101 12 [1,2,0,0,7,10,6,8,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106596 : Forces 13 101 11 [1,2,0,0,7,10,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172565⟩, step172566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172567⟩, step172568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172569 : Forces 13 101 12 [1,2,0,0,7,0,6,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step172570 : Forces 13 101 12 [1,2,11,0,7,0,6,8,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step172571 : Forces 13 101 12 [1,2,0,11,7,0,6,8,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step172572 : Forces 13 101 12 [1,2,0,0,7,11,6,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172573 : Forces 13 101 12 [1,2,0,0,7,0,6,8,10,11,5,4] [] Required := by
  refine priced 5001 [(128,p 0x992628f2c518828c2),(385,p 0x990628d2c518828c2),(128,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step106597 : Forces 13 101 11 [1,2,0,0,7,0,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step172569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172570⟩, step172571⟩, True.intro⟩, step172572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172574 : Forces 13 101 12 [1,2,0,0,7,0,6,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step172575 : Forces 13 101 12 [1,2,11,0,7,0,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step260563 : Forces 13 101 13 [1,2,0,11,7,0,6,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260564 : Forces 13 101 13 [1,2,12,11,7,0,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260565 : Forces 13 101 13 [1,2,0,11,7,12,6,8,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step260566 : Forces 13 101 13 [1,2,0,11,7,0,6,8,12,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step172576 : Forces 13 101 12 [1,2,0,11,7,0,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step260563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260564⟩, True.intro⟩, True.intro⟩, step260565⟩, True.intro⟩, True.intro⟩, step260566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260567 : Forces 13 101 13 [1,2,0,0,7,11,6,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step260568 : Forces 13 101 13 [1,2,12,0,7,11,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260569 : Forces 13 101 13 [1,2,0,12,7,11,6,8,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step260570 : Forces 13 101 13 [1,2,0,0,7,11,6,8,12,10,5,4] [] Required := by
  refine priced 5001 [(278,p 0xf2c518828c2),(833,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step172577 : Forces 13 101 12 [1,2,0,0,7,11,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step260567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260568⟩, step260569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172578 : Forces 13 101 12 [1,2,0,0,7,0,6,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106598 : Forces 13 101 11 [1,2,0,0,7,0,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step172574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172575⟩, step172576⟩, True.intro⟩, step172577⟩, True.intro⟩, True.intro⟩, step172578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55016 : Forces 13 101 10 [1,2,0,0,7,0,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106594⟩, step106595⟩, True.intro⟩, step106596⟩, True.intro⟩, True.intro⟩, step106597⟩, step106598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24598 : Forces 13 101 9 [1,2,0,0,7,0,6,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55016
  decide +kernel

theorem step106599 : Forces 13 101 11 [1,2,0,0,7,0,6,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step172579 : Forces 13 101 12 [1,2,10,0,7,0,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step172580 : Forces 13 101 12 [1,2,10,11,7,0,6,0,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step405376 : Forces 13 101 15 [1,2,10,0,7,11,6,0,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405377 : Forces 13 101 15 [1,2,10,14,7,11,6,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step432729 : Forces 13 101 16 [1,2,10,0,7,11,6,14,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432730 : Forces 13 101 16 [1,2,10,15,7,11,6,14,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step432731 : Forces 13 101 16 [1,2,10,0,7,11,6,14,8,15,5,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step405378 : Forces 13 101 15 [1,2,10,0,7,11,6,14,8,0,5,4] [] Required := by
  refine splitGap ?_ step432729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432732 : Forces 13 101 16 [1,2,10,0,7,11,6,0,8,14,5,4] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step432733 : Forces 13 101 16 [1,2,10,15,7,11,6,0,8,14,5,4] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step432734 : Forces 13 101 16 [1,2,10,0,7,11,6,15,8,14,5,4] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step405379 : Forces 13 101 15 [1,2,10,0,7,11,6,0,8,14,5,4] [] Required := by
  refine splitGap ?_ step432732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352210 : Forces 13 101 14 [1,2,10,0,7,11,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step405376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405378⟩, True.intro⟩, step405379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260571 : Forces 13 101 13 [1,2,10,0,7,11,6,0,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step352210
  decide +kernel

theorem step172581 : Forces 13 101 12 [1,2,10,0,7,11,6,0,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step260571
  decide +kernel

theorem step405380 : Forces 13 101 15 [1,2,10,0,7,0,6,11,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432735 : Forces 13 101 16 [1,2,10,14,7,0,6,11,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step432736 : Forces 13 101 16 [1,2,10,14,7,15,6,11,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step432737 : Forces 13 101 16 [1,2,10,14,7,0,6,11,8,15,5,4] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step405381 : Forces 13 101 15 [1,2,10,14,7,0,6,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step432735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432738 : Forces 13 101 16 [1,2,10,0,7,14,6,11,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432739 : Forces 13 101 16 [1,2,10,15,7,14,6,11,8,0,5,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step432740 : Forces 13 101 16 [1,2,10,0,7,14,6,11,8,15,5,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step405382 : Forces 13 101 15 [1,2,10,0,7,14,6,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step432738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405383 : Forces 13 101 15 [1,2,10,0,7,0,6,11,8,14,5,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step352211 : Forces 13 101 14 [1,2,10,0,7,0,6,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step405380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405381⟩, True.intro⟩, step405382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260572 : Forces 13 101 13 [1,2,10,0,7,0,6,11,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step352211
  decide +kernel

theorem step172582 : Forces 13 101 12 [1,2,10,0,7,0,6,11,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step260572
  decide +kernel

theorem step172583 : Forces 13 101 12 [1,2,10,0,7,0,6,0,8,11,5,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step106600 : Forces 13 101 11 [1,2,10,0,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172580⟩, True.intro⟩, step172581⟩, True.intro⟩, step172582⟩, True.intro⟩, step172583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172584 : Forces 13 101 12 [1,2,0,10,7,0,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step172585 : Forces 13 101 12 [1,2,11,10,7,0,6,0,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step172586 : Forces 13 101 12 [1,2,0,10,7,11,6,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step172587 : Forces 13 101 12 [1,2,0,10,7,0,6,11,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step260573 : Forces 13 101 13 [1,2,0,10,7,0,6,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step260574 : Forces 13 101 13 [1,2,12,10,7,0,6,0,8,11,5,4] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step260575 : Forces 13 101 13 [1,2,0,10,7,12,6,0,8,11,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step260576 : Forces 13 101 13 [1,2,0,10,7,0,6,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172588 : Forces 13 101 12 [1,2,0,10,7,0,6,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step260573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260574⟩, True.intro⟩, True.intro⟩, step260575⟩, True.intro⟩, step260576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106601 : Forces 13 101 11 [1,2,0,10,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172585⟩, True.intro⟩, True.intro⟩, step172586⟩, True.intro⟩, step172587⟩, True.intro⟩, step172588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172589 : Forces 13 101 12 [1,2,0,0,7,10,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step260577 : Forces 13 101 13 [1,2,11,0,7,10,6,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step260578 : Forces 13 101 13 [1,2,11,12,7,10,6,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step432741 : Forces 13 101 16 [1,2,11,0,7,10,6,12,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432742 : Forces 13 101 16 [1,2,11,15,7,10,6,12,8,0,5,4] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step432743 : Forces 13 101 16 [1,2,11,0,7,10,6,12,8,15,5,4] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step405384 : Forces 13 101 15 [1,2,11,0,7,10,6,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step432741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352212 : Forces 13 101 14 [1,2,11,0,7,10,6,12,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405384
  decide +kernel

theorem step260579 : Forces 13 101 13 [1,2,11,0,7,10,6,12,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step352212
  decide +kernel

theorem step260580 : Forces 13 101 13 [1,2,11,0,7,10,6,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172590 : Forces 13 101 12 [1,2,11,0,7,10,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step260577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step260578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260579⟩, True.intro⟩, step260580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260581 : Forces 13 101 13 [1,2,0,11,7,10,6,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260582 : Forces 13 101 13 [1,2,12,11,7,10,6,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step260583 : Forces 13 101 13 [1,2,0,11,7,10,6,12,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260584 : Forces 13 101 13 [1,2,0,11,7,10,6,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172591 : Forces 13 101 12 [1,2,0,11,7,10,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step260581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260583⟩, True.intro⟩, step260584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172592 : Forces 13 101 12 [1,2,0,0,7,10,6,11,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step172593 : Forces 13 101 12 [1,2,0,0,7,10,6,0,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106602 : Forces 13 101 11 [1,2,0,0,7,10,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172590⟩, step172591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172592⟩, True.intro⟩, step172593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172594 : Forces 13 101 12 [1,2,0,0,7,0,6,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step260585 : Forces 13 101 13 [1,2,11,0,7,0,6,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432744 : Forces 13 101 16 [1,2,11,12,7,0,6,10,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449303 : Forces 13 101 18 [1,2,11,12,7,15,6,10,8,0,5,4] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449304 : Forces 13 101 18 [1,2,11,12,7,15,6,10,8,17,5,4] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step444645 : Forces 13 101 17 [1,2,11,12,7,15,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step449303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432745 : Forces 13 101 16 [1,2,11,12,7,15,6,10,8,0,5,4] [] Required := by
  refine advance 6 8 ?_ step444645
  decide +kernel

theorem step432746 : Forces 13 101 16 [1,2,11,12,7,0,6,10,8,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step405385 : Forces 13 101 15 [1,2,11,12,7,0,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step432744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352213 : Forces 13 101 14 [1,2,11,12,7,0,6,10,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405385
  decide +kernel

theorem step260586 : Forces 13 101 13 [1,2,11,12,7,0,6,10,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step352213
  decide +kernel

theorem step260587 : Forces 13 101 13 [1,2,11,0,7,12,6,10,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step260588 : Forces 13 101 13 [1,2,11,0,7,0,6,10,8,12,5,4] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step172595 : Forces 13 101 12 [1,2,11,0,7,0,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step260585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step260586⟩, True.intro⟩, step260587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172596 : Forces 13 101 12 [1,2,0,11,7,0,6,10,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step172597 : Forces 13 101 12 [1,2,0,0,7,11,6,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172598 : Forces 13 101 12 [1,2,0,0,7,0,6,10,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106603 : Forces 13 101 11 [1,2,0,0,7,0,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step172594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172595⟩, step172596⟩, True.intro⟩, step172597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172599 : Forces 13 101 12 [1,2,0,0,7,0,6,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step172600 : Forces 13 101 12 [1,2,11,0,7,0,6,0,8,10,5,4] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step172601 : Forces 13 101 12 [1,2,0,11,7,0,6,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step172602 : Forces 13 101 12 [1,2,0,0,7,11,6,0,8,10,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step172603 : Forces 13 101 12 [1,2,0,0,7,0,6,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106604 : Forces 13 101 11 [1,2,0,0,7,0,6,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step172599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172600⟩, step172601⟩, True.intro⟩, step172602⟩, True.intro⟩, step172603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55017 : Forces 13 101 10 [1,2,0,0,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106600⟩, step106601⟩, True.intro⟩, step106602⟩, True.intro⟩, step106603⟩, True.intro⟩, step106604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24599 : Forces 13 101 9 [1,2,0,0,7,0,6,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55017
  decide +kernel

theorem step106605 : Forces 13 101 11 [1,2,0,0,7,0,6,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step106606 : Forces 13 101 11 [1,2,10,0,7,0,6,0,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step106607 : Forces 13 101 11 [1,2,0,10,7,0,6,0,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step106608 : Forces 13 101 11 [1,2,0,0,7,10,6,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step172604 : Forces 13 101 12 [1,2,0,0,7,0,6,10,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step172605 : Forces 13 101 12 [1,2,11,0,7,0,6,10,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step260589 : Forces 13 101 13 [1,2,0,11,7,0,6,10,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260590 : Forces 13 101 13 [1,2,12,11,7,0,6,10,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step260591 : Forces 13 101 13 [1,2,0,11,7,12,6,10,0,8,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step405386 : Forces 13 101 15 [1,2,0,11,7,0,6,10,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405387 : Forces 13 101 15 [1,2,14,11,7,0,6,10,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405388 : Forces 13 101 15 [1,2,0,11,7,14,6,10,12,8,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step352214 : Forces 13 101 14 [1,2,0,11,7,0,6,10,12,8,5,4] [] Required := by
  refine splitGap ?_ step405386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405387⟩, True.intro⟩, True.intro⟩, step405388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260592 : Forces 13 101 13 [1,2,0,11,7,0,6,10,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step352214
  decide +kernel

theorem step172606 : Forces 13 101 12 [1,2,0,11,7,0,6,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step260589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260590⟩, True.intro⟩, True.intro⟩, step260591⟩, True.intro⟩, True.intro⟩, step260592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172607 : Forces 13 101 12 [1,2,0,0,7,11,6,10,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step172608 : Forces 13 101 12 [1,2,0,0,7,0,6,10,11,8,5,4] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106609 : Forces 13 101 11 [1,2,0,0,7,0,6,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step172604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172605⟩, step172606⟩, True.intro⟩, step172607⟩, True.intro⟩, True.intro⟩, step172608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172609 : Forces 13 101 12 [1,2,0,0,7,0,6,0,10,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step172610 : Forces 13 101 12 [1,2,11,0,7,0,6,0,10,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step172611 : Forces 13 101 12 [1,2,0,11,7,0,6,0,10,8,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step172612 : Forces 13 101 12 [1,2,0,0,7,11,6,0,10,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step172613 : Forces 13 101 12 [1,2,0,0,7,0,6,11,10,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step106610 : Forces 13 101 11 [1,2,0,0,7,0,6,0,10,8,5,4] [] Required := by
  refine splitGap ?_ step172609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172610⟩, step172611⟩, True.intro⟩, step172612⟩, True.intro⟩, step172613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55018 : Forces 13 101 10 [1,2,0,0,7,0,6,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step106605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106606⟩, step106607⟩, True.intro⟩, step106608⟩, True.intro⟩, step106609⟩, step106610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24600 : Forces 13 101 9 [1,2,0,0,7,0,6,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step55018
  decide +kernel

theorem step11064 : Forces 13 101 8 [1,2,0,0,7,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24595⟩, step24596⟩, True.intro⟩, step24597⟩, True.intro⟩, step24598⟩, step24599⟩, step24600⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
