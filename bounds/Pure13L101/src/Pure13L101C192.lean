import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24601 : Forces 13 101 9 [1,2,0,0,0,7,6,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step24602 : Forces 13 101 9 [1,2,8,0,0,7,6,0,0,0,5,4] [] Required := by
  refine priced 10001 [(1667,p 0x32aa64a0e21061e58841842082102),(1666,p 0x5d321081a2108)] ?_
  decide +kernel

theorem step106611 : Forces 13 101 11 [1,2,0,8,0,7,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step106612 : Forces 13 101 11 [1,2,10,8,0,7,6,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step172614 : Forces 13 101 12 [1,2,0,8,10,7,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172615 : Forces 13 101 12 [1,2,11,8,10,7,6,0,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step172616 : Forces 13 101 12 [1,2,0,8,10,7,6,11,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step260593 : Forces 13 101 13 [1,2,0,8,10,7,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260594 : Forces 13 101 13 [1,2,12,8,10,7,6,0,11,0,5,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step260595 : Forces 13 101 13 [1,2,0,8,10,7,6,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step260596 : Forces 13 101 13 [1,2,0,8,10,7,6,0,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172617 : Forces 13 101 12 [1,2,0,8,10,7,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step260593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260595⟩, True.intro⟩, step260596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260597 : Forces 13 101 13 [1,2,0,8,10,7,6,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step260598 : Forces 13 101 13 [1,2,12,8,10,7,6,0,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step260599 : Forces 13 101 13 [1,2,0,8,10,7,6,12,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260600 : Forces 13 101 13 [1,2,0,8,10,7,6,0,12,11,5,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step172618 : Forces 13 101 12 [1,2,0,8,10,7,6,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step260597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260599⟩, step260600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106613 : Forces 13 101 11 [1,2,0,8,10,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172616⟩, step172617⟩, step172618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172619 : Forces 13 101 12 [1,2,0,8,0,7,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172620 : Forces 13 101 12 [1,2,11,8,0,7,6,10,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260601 : Forces 13 101 13 [1,2,0,8,11,7,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260602 : Forces 13 101 13 [1,2,12,8,11,7,6,10,0,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step405389 : Forces 13 101 15 [1,2,0,8,11,7,6,10,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405390 : Forces 13 101 15 [1,2,14,8,11,7,6,10,12,0,5,4] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step405391 : Forces 13 101 15 [1,2,0,8,11,7,6,10,12,14,5,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step352215 : Forces 13 101 14 [1,2,0,8,11,7,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step405389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260603 : Forces 13 101 13 [1,2,0,8,11,7,6,10,12,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352215
  decide +kernel

theorem step405392 : Forces 13 101 15 [1,2,0,8,11,7,6,10,0,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405393 : Forces 13 101 15 [1,2,14,8,11,7,6,10,0,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step405394 : Forces 13 101 15 [1,2,0,8,11,7,6,10,14,12,5,4] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step352216 : Forces 13 101 14 [1,2,0,8,11,7,6,10,0,12,5,4] [] Required := by
  refine splitGap ?_ step405392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260604 : Forces 13 101 13 [1,2,0,8,11,7,6,10,0,12,5,4] [] Required := by
  refine advance 5 7 ?_ step352216
  decide +kernel

theorem step172621 : Forces 13 101 12 [1,2,0,8,11,7,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step260601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260603⟩, step260604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260605 : Forces 13 101 13 [1,2,0,8,0,7,6,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260606 : Forces 13 101 13 [1,2,12,8,0,7,6,10,11,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step260607 : Forces 13 101 13 [1,2,0,8,12,7,6,10,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260608 : Forces 13 101 13 [1,2,0,8,0,7,6,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172622 : Forces 13 101 12 [1,2,0,8,0,7,6,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step260605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260606⟩, True.intro⟩, step260607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172623 : Forces 13 101 12 [1,2,0,8,0,7,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106614 : Forces 13 101 11 [1,2,0,8,0,7,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172620⟩, True.intro⟩, step172621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172622⟩, step172623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172624 : Forces 13 101 12 [1,2,0,8,0,7,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step172625 : Forces 13 101 12 [1,2,11,8,0,7,6,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260609 : Forces 13 101 13 [1,2,0,8,11,7,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260610 : Forces 13 101 13 [1,2,12,8,11,7,6,0,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step260611 : Forces 13 101 13 [1,2,0,8,11,7,6,12,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step405395 : Forces 13 101 15 [1,2,0,8,11,7,6,0,10,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405396 : Forces 13 101 15 [1,2,14,8,11,7,6,0,10,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step405397 : Forces 13 101 15 [1,2,0,8,11,7,6,14,10,12,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step352217 : Forces 13 101 14 [1,2,0,8,11,7,6,0,10,12,5,4] [] Required := by
  refine splitGap ?_ step405395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260612 : Forces 13 101 13 [1,2,0,8,11,7,6,0,10,12,5,4] [] Required := by
  refine advance 5 7 ?_ step352217
  decide +kernel

theorem step172626 : Forces 13 101 12 [1,2,0,8,11,7,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step260609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260611⟩, True.intro⟩, step260612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260613 : Forces 13 101 13 [1,2,0,8,0,7,6,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260614 : Forces 13 101 13 [1,2,12,8,0,7,6,11,10,0,5,4] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step260615 : Forces 13 101 13 [1,2,0,8,12,7,6,11,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260616 : Forces 13 101 13 [1,2,0,8,0,7,6,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172627 : Forces 13 101 12 [1,2,0,8,0,7,6,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step260613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260614⟩, True.intro⟩, step260615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260617 : Forces 13 101 13 [1,2,0,8,0,7,6,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260618 : Forces 13 101 13 [1,2,12,8,0,7,6,0,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step260619 : Forces 13 101 13 [1,2,0,8,12,7,6,0,10,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step405398 : Forces 13 101 15 [1,2,0,8,0,7,6,12,10,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405399 : Forces 13 101 15 [1,2,14,8,0,7,6,12,10,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405400 : Forces 13 101 15 [1,2,0,8,14,7,6,12,10,11,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step352218 : Forces 13 101 14 [1,2,0,8,0,7,6,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step405398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405399⟩, True.intro⟩, step405400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260620 : Forces 13 101 13 [1,2,0,8,0,7,6,12,10,11,5,4] [] Required := by
  refine advance 5 7 ?_ step352218
  decide +kernel

theorem step172628 : Forces 13 101 12 [1,2,0,8,0,7,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step260617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260618⟩, True.intro⟩, step260619⟩, True.intro⟩, True.intro⟩, step260620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106615 : Forces 13 101 11 [1,2,0,8,0,7,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172625⟩, True.intro⟩, step172626⟩, True.intro⟩, True.intro⟩, step172627⟩, True.intro⟩, step172628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172629 : Forces 13 101 12 [1,2,0,8,0,7,6,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step172630 : Forces 13 101 12 [1,2,11,8,0,7,6,0,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step172631 : Forces 13 101 12 [1,2,0,8,11,7,6,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step260621 : Forces 13 101 13 [1,2,0,8,0,7,6,11,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260622 : Forces 13 101 13 [1,2,12,8,0,7,6,11,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260623 : Forces 13 101 13 [1,2,0,8,12,7,6,11,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step405401 : Forces 13 101 15 [1,2,0,8,0,7,6,11,12,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405402 : Forces 13 101 15 [1,2,14,8,0,7,6,11,12,10,5,4] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step405403 : Forces 13 101 15 [1,2,0,8,14,7,6,11,12,10,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step352219 : Forces 13 101 14 [1,2,0,8,0,7,6,11,12,10,5,4] [] Required := by
  refine splitGap ?_ step405401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405402⟩, True.intro⟩, step405403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260624 : Forces 13 101 13 [1,2,0,8,0,7,6,11,12,10,5,4] [] Required := by
  refine advance 5 7 ?_ step352219
  decide +kernel

theorem step172632 : Forces 13 101 12 [1,2,0,8,0,7,6,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step260621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260622⟩, True.intro⟩, step260623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260625 : Forces 13 101 13 [1,2,0,8,0,7,6,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260626 : Forces 13 101 13 [1,2,12,8,0,7,6,0,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260627 : Forces 13 101 13 [1,2,0,8,12,7,6,0,11,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step405404 : Forces 13 101 15 [1,2,0,8,0,7,6,12,11,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405405 : Forces 13 101 15 [1,2,14,8,0,7,6,12,11,10,5,4] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step405406 : Forces 13 101 15 [1,2,0,8,14,7,6,12,11,10,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step352220 : Forces 13 101 14 [1,2,0,8,0,7,6,12,11,10,5,4] [] Required := by
  refine splitGap ?_ step405404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405405⟩, True.intro⟩, step405406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260628 : Forces 13 101 13 [1,2,0,8,0,7,6,12,11,10,5,4] [] Required := by
  refine advance 5 7 ?_ step352220
  decide +kernel

theorem step172633 : Forces 13 101 12 [1,2,0,8,0,7,6,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step260625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260626⟩, True.intro⟩, step260627⟩, True.intro⟩, True.intro⟩, step260628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106616 : Forces 13 101 11 [1,2,0,8,0,7,6,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step172629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172630⟩, True.intro⟩, step172631⟩, True.intro⟩, True.intro⟩, step172632⟩, step172633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55019 : Forces 13 101 10 [1,2,0,8,0,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106612⟩, True.intro⟩, step106613⟩, True.intro⟩, True.intro⟩, step106614⟩, step106615⟩, step106616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24603 : Forces 13 101 9 [1,2,0,8,0,7,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55019
  decide +kernel

theorem step106617 : Forces 13 101 11 [1,2,0,0,8,7,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step106618 : Forces 13 101 11 [1,2,10,0,8,7,6,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step172634 : Forces 13 101 12 [1,2,0,10,8,7,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172635 : Forces 13 101 12 [1,2,11,10,8,7,6,0,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260629 : Forces 13 101 13 [1,2,0,10,8,7,6,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260630 : Forces 13 101 13 [1,2,12,10,8,7,6,11,0,0,5,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step405407 : Forces 13 101 15 [1,2,0,10,8,7,6,11,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405408 : Forces 13 101 15 [1,2,14,10,8,7,6,11,12,0,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405409 : Forces 13 101 15 [1,2,0,10,8,7,6,11,12,14,5,4] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step352221 : Forces 13 101 14 [1,2,0,10,8,7,6,11,12,0,5,4] [] Required := by
  refine splitGap ?_ step405407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260631 : Forces 13 101 13 [1,2,0,10,8,7,6,11,12,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352221
  decide +kernel

theorem step260632 : Forces 13 101 13 [1,2,0,10,8,7,6,11,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172636 : Forces 13 101 12 [1,2,0,10,8,7,6,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step260629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260631⟩, step260632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260633 : Forces 13 101 13 [1,2,0,10,8,7,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260634 : Forces 13 101 13 [1,2,12,10,8,7,6,0,11,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step260635 : Forces 13 101 13 [1,2,0,10,8,7,6,12,11,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260636 : Forces 13 101 13 [1,2,0,10,8,7,6,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172637 : Forces 13 101 12 [1,2,0,10,8,7,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step260633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260635⟩, True.intro⟩, step260636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260637 : Forces 13 101 13 [1,2,0,10,8,7,6,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step260638 : Forces 13 101 13 [1,2,12,10,8,7,6,0,0,11,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step260639 : Forces 13 101 13 [1,2,0,10,8,7,6,12,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step405410 : Forces 13 101 15 [1,2,0,10,8,7,6,0,12,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405411 : Forces 13 101 15 [1,2,14,10,8,7,6,0,12,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405412 : Forces 13 101 15 [1,2,0,10,8,7,6,14,12,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step352222 : Forces 13 101 14 [1,2,0,10,8,7,6,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step405410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260640 : Forces 13 101 13 [1,2,0,10,8,7,6,0,12,11,5,4] [] Required := by
  refine advance 5 7 ?_ step352222
  decide +kernel

theorem step172638 : Forces 13 101 12 [1,2,0,10,8,7,6,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step260637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260639⟩, step260640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106619 : Forces 13 101 11 [1,2,0,10,8,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172636⟩, step172637⟩, step172638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172639 : Forces 13 101 12 [1,2,0,0,8,7,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172640 : Forces 13 101 12 [1,2,11,0,8,7,6,10,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260641 : Forces 13 101 13 [1,2,0,11,8,7,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260642 : Forces 13 101 13 [1,2,12,11,8,7,6,10,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step405413 : Forces 13 101 15 [1,2,0,11,8,7,6,10,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405414 : Forces 13 101 15 [1,2,14,11,8,7,6,10,12,0,5,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step405415 : Forces 13 101 15 [1,2,0,11,8,7,6,10,12,14,5,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step352223 : Forces 13 101 14 [1,2,0,11,8,7,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step405413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260643 : Forces 13 101 13 [1,2,0,11,8,7,6,10,12,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352223
  decide +kernel

theorem step260644 : Forces 13 101 13 [1,2,0,11,8,7,6,10,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172641 : Forces 13 101 12 [1,2,0,11,8,7,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step260641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260643⟩, step260644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172642 : Forces 13 101 12 [1,2,0,0,8,7,6,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step172643 : Forces 13 101 12 [1,2,0,0,8,7,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106620 : Forces 13 101 11 [1,2,0,0,8,7,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172640⟩, step172641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172642⟩, step172643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172644 : Forces 13 101 12 [1,2,0,0,8,7,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step172645 : Forces 13 101 12 [1,2,11,0,8,7,6,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260645 : Forces 13 101 13 [1,2,0,11,8,7,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260646 : Forces 13 101 13 [1,2,12,11,8,7,6,0,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step405416 : Forces 13 101 15 [1,2,0,11,8,7,6,12,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405417 : Forces 13 101 15 [1,2,14,11,8,7,6,12,10,0,5,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step405418 : Forces 13 101 15 [1,2,0,11,8,7,6,12,10,14,5,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step352224 : Forces 13 101 14 [1,2,0,11,8,7,6,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step405416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260647 : Forces 13 101 13 [1,2,0,11,8,7,6,12,10,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352224
  decide +kernel

theorem step260648 : Forces 13 101 13 [1,2,0,11,8,7,6,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172646 : Forces 13 101 12 [1,2,0,11,8,7,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step260645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260647⟩, True.intro⟩, step260648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172647 : Forces 13 101 12 [1,2,0,0,8,7,6,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step172648 : Forces 13 101 12 [1,2,0,0,8,7,6,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step106621 : Forces 13 101 11 [1,2,0,0,8,7,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172645⟩, step172646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172647⟩, True.intro⟩, step172648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106622 : Forces 13 101 11 [1,2,0,0,8,7,6,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step55020 : Forces 13 101 10 [1,2,0,0,8,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106618⟩, step106619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106620⟩, step106621⟩, step106622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24604 : Forces 13 101 9 [1,2,0,0,8,7,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55020
  decide +kernel

theorem step106623 : Forces 13 101 11 [1,2,0,0,0,7,6,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step106624 : Forces 13 101 11 [1,2,10,0,0,7,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step172649 : Forces 13 101 12 [1,2,0,10,0,7,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172650 : Forces 13 101 12 [1,2,11,10,0,7,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step172651 : Forces 13 101 12 [1,2,0,10,11,7,6,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step260649 : Forces 13 101 13 [1,2,0,10,0,7,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260650 : Forces 13 101 13 [1,2,12,10,0,7,6,8,11,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step260651 : Forces 13 101 13 [1,2,0,10,12,7,6,8,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step260652 : Forces 13 101 13 [1,2,0,10,0,7,6,8,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172652 : Forces 13 101 12 [1,2,0,10,0,7,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step260649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260650⟩, True.intro⟩, step260651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260653 : Forces 13 101 13 [1,2,0,10,0,7,6,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260654 : Forces 13 101 13 [1,2,12,10,0,7,6,8,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432747 : Forces 13 101 16 [1,2,0,10,12,7,6,8,0,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432748 : Forces 13 101 16 [1,2,15,10,12,7,6,8,0,11,5,4] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step432749 : Forces 13 101 16 [1,2,0,10,12,7,6,8,15,11,5,4] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step405419 : Forces 13 101 15 [1,2,0,10,12,7,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step432747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352225 : Forces 13 101 14 [1,2,0,10,12,7,6,8,0,11,5,4] [] Required := by
  refine advance 6 8 ?_ step405419
  decide +kernel

theorem step260655 : Forces 13 101 13 [1,2,0,10,12,7,6,8,0,11,5,4] [] Required := by
  refine advance 5 7 ?_ step352225
  decide +kernel

theorem step260656 : Forces 13 101 13 [1,2,0,10,0,7,6,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172653 : Forces 13 101 12 [1,2,0,10,0,7,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step260653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260654⟩, True.intro⟩, step260655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106625 : Forces 13 101 11 [1,2,0,10,0,7,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172650⟩, True.intro⟩, step172651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172652⟩, step172653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172654 : Forces 13 101 12 [1,2,0,0,10,7,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172655 : Forces 13 101 12 [1,2,11,0,10,7,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step172656 : Forces 13 101 12 [1,2,0,11,10,7,6,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step260657 : Forces 13 101 13 [1,2,0,0,10,7,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260658 : Forces 13 101 13 [1,2,12,0,10,7,6,8,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432750 : Forces 13 101 16 [1,2,0,12,10,7,6,8,11,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432751 : Forces 13 101 16 [1,2,15,12,10,7,6,8,11,0,5,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step432752 : Forces 13 101 16 [1,2,0,12,10,7,6,8,11,15,5,4] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step405420 : Forces 13 101 15 [1,2,0,12,10,7,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step432750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352226 : Forces 13 101 14 [1,2,0,12,10,7,6,8,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step405420
  decide +kernel

theorem step260659 : Forces 13 101 13 [1,2,0,12,10,7,6,8,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352226
  decide +kernel

theorem step260660 : Forces 13 101 13 [1,2,0,0,10,7,6,8,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172657 : Forces 13 101 12 [1,2,0,0,10,7,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step260657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260658⟩, step260659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172658 : Forces 13 101 12 [1,2,0,0,10,7,6,8,0,11,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step106626 : Forces 13 101 11 [1,2,0,0,10,7,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172655⟩, step172656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172657⟩, step172658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172659 : Forces 13 101 12 [1,2,0,0,0,7,6,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172660 : Forces 13 101 12 [1,2,11,0,0,7,6,8,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step260661 : Forces 13 101 13 [1,2,0,11,0,7,6,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260662 : Forces 13 101 13 [1,2,12,11,0,7,6,8,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432753 : Forces 13 101 16 [1,2,0,11,12,7,6,8,10,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432754 : Forces 13 101 16 [1,2,15,11,12,7,6,8,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step432755 : Forces 13 101 16 [1,2,0,11,12,7,6,8,10,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step405421 : Forces 13 101 15 [1,2,0,11,12,7,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step432753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352227 : Forces 13 101 14 [1,2,0,11,12,7,6,8,10,0,5,4] [] Required := by
  refine advance 6 8 ?_ step405421
  decide +kernel

theorem step260663 : Forces 13 101 13 [1,2,0,11,12,7,6,8,10,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352227
  decide +kernel

theorem step260664 : Forces 13 101 13 [1,2,0,11,0,7,6,8,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172661 : Forces 13 101 12 [1,2,0,11,0,7,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step260661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260662⟩, True.intro⟩, step260663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172662 : Forces 13 101 12 [1,2,0,0,11,7,6,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172663 : Forces 13 101 12 [1,2,0,0,0,7,6,8,10,11,5,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step106627 : Forces 13 101 11 [1,2,0,0,0,7,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step172659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172660⟩, step172661⟩, step172662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172664 : Forces 13 101 12 [1,2,0,0,0,7,6,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step172665 : Forces 13 101 12 [1,2,11,0,0,7,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step260665 : Forces 13 101 13 [1,2,0,11,0,7,6,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260666 : Forces 13 101 13 [1,2,12,11,0,7,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260667 : Forces 13 101 13 [1,2,0,11,12,7,6,8,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step260668 : Forces 13 101 13 [1,2,0,11,0,7,6,8,12,10,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step172666 : Forces 13 101 12 [1,2,0,11,0,7,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step260665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260666⟩, True.intro⟩, step260667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172667 : Forces 13 101 12 [1,2,0,0,11,7,6,8,0,10,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step172668 : Forces 13 101 12 [1,2,0,0,0,7,6,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106628 : Forces 13 101 11 [1,2,0,0,0,7,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step172664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172665⟩, step172666⟩, step172667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55021 : Forces 13 101 10 [1,2,0,0,0,7,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106624⟩, step106625⟩, step106626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106627⟩, step106628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24605 : Forces 13 101 9 [1,2,0,0,0,7,6,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55021
  decide +kernel

theorem step106629 : Forces 13 101 11 [1,2,0,0,0,7,6,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step106630 : Forces 13 101 11 [1,2,10,0,0,7,6,0,8,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step172669 : Forces 13 101 12 [1,2,0,10,0,7,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step172670 : Forces 13 101 12 [1,2,11,10,0,7,6,0,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260669 : Forces 13 101 13 [1,2,0,10,11,7,6,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260670 : Forces 13 101 13 [1,2,12,10,11,7,6,0,8,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step260671 : Forces 13 101 13 [1,2,0,10,11,7,6,12,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260672 : Forces 13 101 13 [1,2,0,10,11,7,6,0,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172671 : Forces 13 101 12 [1,2,0,10,11,7,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step260669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260671⟩, True.intro⟩, step260672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260673 : Forces 13 101 13 [1,2,0,10,0,7,6,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260674 : Forces 13 101 13 [1,2,12,10,0,7,6,11,8,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step260675 : Forces 13 101 13 [1,2,0,10,12,7,6,11,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step260676 : Forces 13 101 13 [1,2,0,10,0,7,6,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172672 : Forces 13 101 12 [1,2,0,10,0,7,6,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step260673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260674⟩, True.intro⟩, step260675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260677 : Forces 13 101 13 [1,2,0,10,0,7,6,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260678 : Forces 13 101 13 [1,2,12,10,0,7,6,0,8,11,5,4] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step260679 : Forces 13 101 13 [1,2,0,10,12,7,6,0,8,11,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step260680 : Forces 13 101 13 [1,2,0,10,0,7,6,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172673 : Forces 13 101 12 [1,2,0,10,0,7,6,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step260677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260678⟩, True.intro⟩, step260679⟩, True.intro⟩, True.intro⟩, step260680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106631 : Forces 13 101 11 [1,2,0,10,0,7,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172670⟩, True.intro⟩, step172671⟩, True.intro⟩, True.intro⟩, step172672⟩, True.intro⟩, step172673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172674 : Forces 13 101 12 [1,2,0,0,10,7,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step172675 : Forces 13 101 12 [1,2,11,0,10,7,6,0,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260681 : Forces 13 101 13 [1,2,0,11,10,7,6,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260682 : Forces 13 101 13 [1,2,12,11,10,7,6,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step405422 : Forces 13 101 15 [1,2,0,11,10,7,6,12,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405423 : Forces 13 101 15 [1,2,14,11,10,7,6,12,8,0,5,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step405424 : Forces 13 101 15 [1,2,0,11,10,7,6,12,8,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step352228 : Forces 13 101 14 [1,2,0,11,10,7,6,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step405422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260683 : Forces 13 101 13 [1,2,0,11,10,7,6,12,8,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352228
  decide +kernel

theorem step260684 : Forces 13 101 13 [1,2,0,11,10,7,6,0,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172676 : Forces 13 101 12 [1,2,0,11,10,7,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step260681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260683⟩, True.intro⟩, step260684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172677 : Forces 13 101 12 [1,2,0,0,10,7,6,11,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step260685 : Forces 13 101 13 [1,2,0,0,10,7,6,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step260686 : Forces 13 101 13 [1,2,12,0,10,7,6,0,8,11,5,4] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step405425 : Forces 13 101 15 [1,2,0,12,10,7,6,0,8,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405426 : Forces 13 101 15 [1,2,14,12,10,7,6,0,8,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405427 : Forces 13 101 15 [1,2,0,12,10,7,6,14,8,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step352229 : Forces 13 101 14 [1,2,0,12,10,7,6,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step405425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260687 : Forces 13 101 13 [1,2,0,12,10,7,6,0,8,11,5,4] [] Required := by
  refine advance 5 7 ?_ step352229
  decide +kernel

theorem step260688 : Forces 13 101 13 [1,2,0,0,10,7,6,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172678 : Forces 13 101 12 [1,2,0,0,10,7,6,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step260685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260686⟩, step260687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106632 : Forces 13 101 11 [1,2,0,0,10,7,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172675⟩, step172676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172677⟩, True.intro⟩, step172678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172679 : Forces 13 101 12 [1,2,0,0,0,7,6,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172680 : Forces 13 101 12 [1,2,11,0,0,7,6,10,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260689 : Forces 13 101 13 [1,2,0,11,0,7,6,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260690 : Forces 13 101 13 [1,2,12,11,0,7,6,10,8,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step260691 : Forces 13 101 13 [1,2,0,11,12,7,6,10,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step260692 : Forces 13 101 13 [1,2,0,11,0,7,6,10,8,12,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step172681 : Forces 13 101 12 [1,2,0,11,0,7,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step260689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260690⟩, True.intro⟩, step260691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172682 : Forces 13 101 12 [1,2,0,0,11,7,6,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172683 : Forces 13 101 12 [1,2,0,0,0,7,6,10,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106633 : Forces 13 101 11 [1,2,0,0,0,7,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step172679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172680⟩, step172681⟩, step172682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172684 : Forces 13 101 12 [1,2,0,0,0,7,6,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step172685 : Forces 13 101 12 [1,2,11,0,0,7,6,0,8,10,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260693 : Forces 13 101 13 [1,2,0,11,0,7,6,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260694 : Forces 13 101 13 [1,2,12,11,0,7,6,0,8,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260695 : Forces 13 101 13 [1,2,0,11,12,7,6,0,8,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step260696 : Forces 13 101 13 [1,2,0,11,0,7,6,12,8,10,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step172686 : Forces 13 101 12 [1,2,0,11,0,7,6,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step260693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260694⟩, True.intro⟩, step260695⟩, True.intro⟩, True.intro⟩, step260696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172687 : Forces 13 101 12 [1,2,0,0,11,7,6,0,8,10,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step172688 : Forces 13 101 12 [1,2,0,0,0,7,6,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106634 : Forces 13 101 11 [1,2,0,0,0,7,6,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step172684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172685⟩, step172686⟩, step172687⟩, True.intro⟩, True.intro⟩, step172688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55022 : Forces 13 101 10 [1,2,0,0,0,7,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106630⟩, step106631⟩, step106632⟩, True.intro⟩, True.intro⟩, step106633⟩, True.intro⟩, step106634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24606 : Forces 13 101 9 [1,2,0,0,0,7,6,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55022
  decide +kernel

theorem step24607 : Forces 13 101 9 [1,2,0,0,0,7,6,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step11065 : Forces 13 101 8 [1,2,0,0,0,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24602⟩, step24603⟩, step24604⟩, True.intro⟩, True.intro⟩, step24605⟩, step24606⟩, step24607⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
