import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36641 : Forces 13 101 9 [1,4,0,6,0,3,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step36642 : Forces 13 101 9 [1,4,8,6,0,3,0,7,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step36643 : Forces 13 101 9 [1,4,0,6,8,3,0,7,0,0,0,2] [] Required := by
  refine priced 10003 [(270,p 0x65964c4a0a94730939441c83c618830c2),(271,p 0x65964c4a0a94730939441c834618830c2),(270,p 0x65964a4a0992730839441c834618830c2),(2027,p 0x325294)] ?_
  decide +kernel

theorem step77399 : Forces 13 101 10 [1,4,0,6,0,3,8,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step77400 : Forces 13 101 10 [1,4,9,6,0,3,8,7,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step77401 : Forces 13 101 10 [1,4,0,6,9,3,8,7,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step77402 : Forces 13 101 10 [1,4,0,6,0,3,8,7,9,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step137592 : Forces 13 101 11 [1,4,0,6,0,3,8,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step137593 : Forces 13 101 11 [1,4,10,6,0,3,8,7,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step137594 : Forces 13 101 11 [1,4,0,6,10,3,8,7,0,9,0,2] [] Required := by
  refine priced 10007 [(75,p 0xc98b519312818938a498524a3c718838c2),(149,p 0xc98b519312818938a498524a3c618830c2),(75,p 0xc98b519312814938a498524a3c618830c2),(1791,p 0x19316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step137595 : Forces 13 101 11 [1,4,0,6,0,3,8,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step379492 : Forces 13 101 14 [1,4,0,6,0,3,8,7,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379493 : Forces 13 101 14 [1,4,13,6,0,3,8,7,0,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step379494 : Forces 13 101 14 [1,4,0,6,13,3,8,7,0,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step379495 : Forces 13 101 14 [1,4,0,6,0,3,8,7,13,9,10,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step306928 : Forces 13 101 13 [1,4,0,6,0,3,8,7,0,9,10,2] [] Required := by
  refine splitGap ?_ step379492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379493⟩, True.intro⟩, step379494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214371 : Forces 13 101 12 [1,4,0,6,0,3,8,7,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step306928
  decide +kernel

theorem step137596 : Forces 13 101 11 [1,4,0,6,0,3,8,7,0,9,10,2] [] Required := by
  refine advance 5 7 ?_ step214371
  decide +kernel

theorem step77403 : Forces 13 101 10 [1,4,0,6,0,3,8,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step137592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137593⟩, True.intro⟩, step137594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137595⟩, True.intro⟩, step137596⟩, True.intro⟩
  decide +kernel

theorem step77404 : Forces 13 101 10 [1,4,0,6,0,3,8,7,0,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step36644 : Forces 13 101 9 [1,4,0,6,0,3,8,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step77399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77400⟩, True.intro⟩, step77401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77402⟩, step77403⟩, step77404⟩, True.intro⟩
  decide +kernel

theorem step77405 : Forces 13 101 10 [1,4,0,6,0,3,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77406 : Forces 13 101 10 [1,4,9,6,0,3,0,7,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step77407 : Forces 13 101 10 [1,4,0,6,9,3,0,7,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step77408 : Forces 13 101 10 [1,4,0,6,0,3,9,7,8,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step137597 : Forces 13 101 11 [1,4,0,6,0,3,0,7,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137598 : Forces 13 101 11 [1,4,10,6,0,3,0,7,8,9,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step137599 : Forces 13 101 11 [1,4,0,6,10,3,0,7,8,9,0,2] [] Required := by
  refine priced 21 [(1,p 0x19316a18b48c5a0a92730839441c834618830c2),(1,p 0x19316a18b48c5a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step137600 : Forces 13 101 11 [1,4,0,6,0,3,10,7,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step214372 : Forces 13 101 12 [1,4,0,6,0,3,0,7,8,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214373 : Forces 13 101 12 [1,4,11,6,0,3,0,7,8,9,10,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step214374 : Forces 13 101 12 [1,4,0,6,11,3,0,7,8,9,10,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step214375 : Forces 13 101 12 [1,4,0,6,0,3,11,7,8,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step137601 : Forces 13 101 11 [1,4,0,6,0,3,0,7,8,9,10,2] [] Required := by
  refine splitGap ?_ step214372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214373⟩, True.intro⟩, step214374⟩, True.intro⟩, step214375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77409 : Forces 13 101 10 [1,4,0,6,0,3,0,7,8,9,0,2] [] Required := by
  refine splitGap ?_ step137597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137598⟩, True.intro⟩, step137599⟩, True.intro⟩, step137600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137601⟩, True.intro⟩
  decide +kernel

theorem step137602 : Forces 13 101 11 [1,4,0,6,0,3,0,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137603 : Forces 13 101 11 [1,4,10,6,0,3,0,7,8,0,9,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step137604 : Forces 13 101 11 [1,4,0,6,10,3,0,7,8,0,9,2] [] Required := by
  refine priced 9999 [(727,p 0xc98a48c520a92730839441c834618830c2),(182,p 0xc98a48c520a92730839441c82c418820c2)] ?_
  decide +kernel

theorem step137605 : Forces 13 101 11 [1,4,0,6,0,3,10,7,8,0,9,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c5205a8e294626414834618830c2),(667,p 0x32629229481e314824418820c2),(333,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step306929 : Forces 13 101 13 [1,4,0,6,0,3,0,7,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step306930 : Forces 13 101 13 [1,4,12,6,0,3,0,7,8,10,9,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step306931 : Forces 13 101 13 [1,4,0,6,12,3,0,7,8,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step306932 : Forces 13 101 13 [1,4,0,6,0,3,12,7,8,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step214376 : Forces 13 101 12 [1,4,0,6,0,3,0,7,8,10,9,2] [] Required := by
  refine splitGap ?_ step306929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306930⟩, True.intro⟩, step306931⟩, True.intro⟩, step306932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137606 : Forces 13 101 11 [1,4,0,6,0,3,0,7,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step214376
  decide +kernel

theorem step77410 : Forces 13 101 10 [1,4,0,6,0,3,0,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step137602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137603⟩, True.intro⟩, step137604⟩, True.intro⟩, step137605⟩, True.intro⟩, True.intro⟩, step137606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36645 : Forces 13 101 9 [1,4,0,6,0,3,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step77405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77406⟩, True.intro⟩, step77407⟩, True.intro⟩, step77408⟩, True.intro⟩, True.intro⟩, step77409⟩, step77410⟩, True.intro⟩
  decide +kernel

theorem step77411 : Forces 13 101 10 [1,4,0,6,0,3,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77412 : Forces 13 101 10 [1,4,9,6,0,3,0,7,0,8,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77413 : Forces 13 101 10 [1,4,0,6,9,3,0,7,0,8,0,2] [] Required := by
  refine priced 61 [(1,p 0x3262d464c4a0c98730a39451c83c618830c2),(4,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step137607 : Forces 13 101 11 [1,4,0,6,0,3,9,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step137608 : Forces 13 101 11 [1,4,10,6,0,3,9,7,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step137609 : Forces 13 101 11 [1,4,0,6,10,3,9,7,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step137610 : Forces 13 101 11 [1,4,0,6,0,3,9,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step137611 : Forces 13 101 11 [1,4,0,6,0,3,9,7,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step77414 : Forces 13 101 10 [1,4,0,6,0,3,9,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step137607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137608⟩, True.intro⟩, step137609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137610⟩, True.intro⟩, step137611⟩, True.intro⟩
  decide +kernel

theorem step137612 : Forces 13 101 11 [1,4,0,6,0,3,0,7,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137613 : Forces 13 101 11 [1,4,10,6,0,3,0,7,9,8,0,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step137614 : Forces 13 101 11 [1,4,0,6,10,3,0,7,9,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step137615 : Forces 13 101 11 [1,4,0,6,0,3,10,7,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step214377 : Forces 13 101 12 [1,4,0,6,0,3,0,7,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214378 : Forces 13 101 12 [1,4,11,6,0,3,0,7,9,8,10,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step214379 : Forces 13 101 12 [1,4,0,6,11,3,0,7,9,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step214380 : Forces 13 101 12 [1,4,0,6,0,3,11,7,9,8,10,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step137616 : Forces 13 101 11 [1,4,0,6,0,3,0,7,9,8,10,2] [] Required := by
  refine splitGap ?_ step214377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214378⟩, True.intro⟩, step214379⟩, True.intro⟩, step214380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77415 : Forces 13 101 10 [1,4,0,6,0,3,0,7,9,8,0,2] [] Required := by
  refine splitGap ?_ step137612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137613⟩, True.intro⟩, step137614⟩, True.intro⟩, step137615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137616⟩, True.intro⟩
  decide +kernel

theorem step137617 : Forces 13 101 11 [1,4,0,6,0,3,0,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137618 : Forces 13 101 11 [1,4,10,6,0,3,0,7,0,8,9,2] [] Required := by
  refine priced 10 [(1,p 0xc94941120e61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step137619 : Forces 13 101 11 [1,4,0,6,10,3,0,7,0,8,9,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step137620 : Forces 13 101 11 [1,4,0,6,0,3,10,7,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step137621 : Forces 13 101 11 [1,4,0,6,0,3,0,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step77416 : Forces 13 101 10 [1,4,0,6,0,3,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step137617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137618⟩, True.intro⟩, step137619⟩, True.intro⟩, step137620⟩, True.intro⟩, step137621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36646 : Forces 13 101 9 [1,4,0,6,0,3,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step77411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77412⟩, True.intro⟩, step77413⟩, True.intro⟩, step77414⟩, True.intro⟩, step77415⟩, True.intro⟩, step77416⟩, True.intro⟩
  decide +kernel

theorem step77417 : Forces 13 101 10 [1,4,0,6,0,3,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77418 : Forces 13 101 10 [1,4,9,6,0,3,0,7,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step77419 : Forces 13 101 10 [1,4,0,6,9,3,0,7,0,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0a94730939441c83c618830c2),(1,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x2a4a52),(3,p 0x5294)] ?_
  decide +kernel

theorem step214381 : Forces 13 101 12 [1,4,0,6,0,3,9,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step214382 : Forces 13 101 12 [1,4,11,6,0,3,9,7,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step214383 : Forces 13 101 12 [1,4,0,6,11,3,9,7,0,0,8,2] [] Required := by
  refine priced 10003 [(667,p 0x659312814938a4984a4a34618830c2),(333,p 0x195494a04a4e24418820c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step379496 : Forces 13 101 14 [1,4,0,6,0,3,9,7,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379497 : Forces 13 101 14 [1,4,13,6,0,3,9,7,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379498 : Forces 13 101 14 [1,4,0,6,13,3,9,7,11,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step419697 : Forces 13 101 15 [1,4,0,6,0,3,9,7,11,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step419698 : Forces 13 101 15 [1,4,14,6,0,3,9,7,11,13,8,2] [] Required := by
  refine collision 1 4 8 10 24 ?_
  decide +kernel

theorem step419699 : Forces 13 101 15 [1,4,0,6,14,3,9,7,11,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step379499 : Forces 13 101 14 [1,4,0,6,0,3,9,7,11,13,8,2] [] Required := by
  refine splitGap ?_ step419697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419698⟩, True.intro⟩, step419699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306933 : Forces 13 101 13 [1,4,0,6,0,3,9,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step379496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379497⟩, True.intro⟩, step379498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214384 : Forces 13 101 12 [1,4,0,6,0,3,9,7,11,0,8,2] [] Required := by
  refine advance 5 7 ?_ step306933
  decide +kernel

theorem step214385 : Forces 13 101 12 [1,4,0,6,0,3,9,7,0,11,8,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step137622 : Forces 13 101 11 [1,4,0,6,0,3,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step214381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214382⟩, True.intro⟩, step214383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214384⟩, step214385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77420 : Forces 13 101 10 [1,4,0,6,0,3,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137622
  decide +kernel

theorem step214386 : Forces 13 101 12 [1,4,0,6,0,3,0,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214387 : Forces 13 101 12 [1,4,11,6,0,3,0,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step214388 : Forces 13 101 12 [1,4,0,6,11,3,0,7,9,0,8,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step306934 : Forces 13 101 13 [1,4,0,6,0,3,11,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step306935 : Forces 13 101 13 [1,4,12,6,0,3,11,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step306936 : Forces 13 101 13 [1,4,0,6,12,3,11,7,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step306937 : Forces 13 101 13 [1,4,0,6,0,3,11,7,9,12,8,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step214389 : Forces 13 101 12 [1,4,0,6,0,3,11,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step306934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306935⟩, True.intro⟩, step306936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306938 : Forces 13 101 13 [1,4,0,6,0,3,0,7,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step306939 : Forces 13 101 13 [1,4,12,6,0,3,0,7,9,11,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step306940 : Forces 13 101 13 [1,4,0,6,12,3,0,7,9,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step306941 : Forces 13 101 13 [1,4,0,6,0,3,12,7,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step214390 : Forces 13 101 12 [1,4,0,6,0,3,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step306938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306939⟩, True.intro⟩, step306940⟩, True.intro⟩, step306941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137623 : Forces 13 101 11 [1,4,0,6,0,3,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step214386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214387⟩, True.intro⟩, step214388⟩, True.intro⟩, step214389⟩, True.intro⟩, True.intro⟩, step214390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77421 : Forces 13 101 10 [1,4,0,6,0,3,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137623
  decide +kernel

theorem step214391 : Forces 13 101 12 [1,4,0,6,0,3,0,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214392 : Forces 13 101 12 [1,4,11,6,0,3,0,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step214393 : Forces 13 101 12 [1,4,0,6,11,3,0,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step306942 : Forces 13 101 13 [1,4,0,6,0,3,11,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step306943 : Forces 13 101 13 [1,4,12,6,0,3,11,7,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step306944 : Forces 13 101 13 [1,4,0,6,12,3,11,7,0,9,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step306945 : Forces 13 101 13 [1,4,0,6,0,3,11,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step214394 : Forces 13 101 12 [1,4,0,6,0,3,11,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step306942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306943⟩, True.intro⟩, step306944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306946 : Forces 13 101 13 [1,4,0,6,0,3,0,7,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step306947 : Forces 13 101 13 [1,4,12,6,0,3,0,7,11,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step306948 : Forces 13 101 13 [1,4,0,6,12,3,0,7,11,9,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step306949 : Forces 13 101 13 [1,4,0,6,0,3,12,7,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step214395 : Forces 13 101 12 [1,4,0,6,0,3,0,7,11,9,8,2] [] Required := by
  refine splitGap ?_ step306946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306947⟩, True.intro⟩, step306948⟩, True.intro⟩, step306949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137624 : Forces 13 101 11 [1,4,0,6,0,3,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step214391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214392⟩, True.intro⟩, step214393⟩, True.intro⟩, step214394⟩, True.intro⟩, step214395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77422 : Forces 13 101 10 [1,4,0,6,0,3,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step137624
  decide +kernel

theorem step36647 : Forces 13 101 9 [1,4,0,6,0,3,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step77417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77418⟩, True.intro⟩, step77419⟩, True.intro⟩, step77420⟩, True.intro⟩, step77421⟩, step77422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16424 : Forces 13 101 8 [1,4,0,6,0,3,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step36641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36642⟩, True.intro⟩, step36643⟩, True.intro⟩, step36644⟩, True.intro⟩, step36645⟩, step36646⟩, step36647⟩, True.intro⟩
  decide +kernel

theorem step36648 : Forces 13 101 9 [1,4,0,6,0,3,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step36649 : Forces 13 101 9 [1,4,8,6,0,3,0,0,7,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step36650 : Forces 13 101 9 [1,4,0,6,8,3,0,0,7,0,0,2] [] Required := by
  refine priced 10001 [(526,p 0x659314932a92730939441c834618830c2),(527,p 0x65931492a990730739439c82c418820c2),(1052,p 0x325294)] ?_
  decide +kernel

theorem step36651 : Forces 13 101 9 [1,4,0,6,0,3,8,0,7,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step77423 : Forces 13 101 10 [1,4,0,6,0,3,0,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77424 : Forces 13 101 10 [1,4,9,6,0,3,0,8,7,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step77425 : Forces 13 101 10 [1,4,0,6,9,3,0,8,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step77426 : Forces 13 101 10 [1,4,0,6,0,3,9,8,7,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step77427 : Forces 13 101 10 [1,4,0,6,0,3,0,8,7,9,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d4316918b41528e622394834618830c2),(555,p 0x3262d4316918b41324e61e314824418820c2)] ?_
  decide +kernel

theorem step137625 : Forces 13 101 11 [1,4,0,6,0,3,0,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137626 : Forces 13 101 11 [1,4,10,6,0,3,0,8,7,0,9,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step137627 : Forces 13 101 11 [1,4,0,6,10,3,0,8,7,0,9,2] [] Required := by
  refine priced 9997 [(500,p 0xc98a48c520a94730939449c834618830c2),(333,p 0xc98a48c520992730839439c834618830c2),(1500,p 0x5294)] ?_
  decide +kernel

theorem step137628 : Forces 13 101 11 [1,4,0,6,0,3,10,8,7,0,9,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c5205a8e294626414834618830c2),(667,p 0x32629229481e314824418820c2),(333,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step306950 : Forces 13 101 13 [1,4,0,6,0,3,0,8,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step306951 : Forces 13 101 13 [1,4,12,6,0,3,0,8,7,10,9,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step306952 : Forces 13 101 13 [1,4,0,6,12,3,0,8,7,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step306953 : Forces 13 101 13 [1,4,0,6,0,3,12,8,7,10,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step214396 : Forces 13 101 12 [1,4,0,6,0,3,0,8,7,10,9,2] [] Required := by
  refine splitGap ?_ step306950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306951⟩, True.intro⟩, step306952⟩, True.intro⟩, step306953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137629 : Forces 13 101 11 [1,4,0,6,0,3,0,8,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step214396
  decide +kernel

theorem step77428 : Forces 13 101 10 [1,4,0,6,0,3,0,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step137625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137626⟩, True.intro⟩, step137627⟩, True.intro⟩, step137628⟩, True.intro⟩, True.intro⟩, step137629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36652 : Forces 13 101 9 [1,4,0,6,0,3,0,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step77423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77424⟩, True.intro⟩, step77425⟩, True.intro⟩, step77426⟩, True.intro⟩, True.intro⟩, step77427⟩, step77428⟩, True.intro⟩
  decide +kernel

theorem step77429 : Forces 13 101 10 [1,4,0,6,0,3,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77430 : Forces 13 101 10 [1,4,9,6,0,3,0,0,7,8,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step77431 : Forces 13 101 10 [1,4,0,6,9,3,0,0,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step77432 : Forces 13 101 10 [1,4,0,6,0,3,9,0,7,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step137630 : Forces 13 101 11 [1,4,0,6,0,3,0,9,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137631 : Forces 13 101 11 [1,4,10,6,0,3,0,9,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step137632 : Forces 13 101 11 [1,4,0,6,10,3,0,9,7,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step137633 : Forces 13 101 11 [1,4,0,6,0,3,10,9,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step214397 : Forces 13 101 12 [1,4,0,6,0,3,0,9,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214398 : Forces 13 101 12 [1,4,11,6,0,3,0,9,7,8,10,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step214399 : Forces 13 101 12 [1,4,0,6,11,3,0,9,7,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step214400 : Forces 13 101 12 [1,4,0,6,0,3,11,9,7,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step137634 : Forces 13 101 11 [1,4,0,6,0,3,0,9,7,8,10,2] [] Required := by
  refine splitGap ?_ step214397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214398⟩, True.intro⟩, step214399⟩, True.intro⟩, step214400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77433 : Forces 13 101 10 [1,4,0,6,0,3,0,9,7,8,0,2] [] Required := by
  refine splitGap ?_ step137630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137631⟩, True.intro⟩, step137632⟩, True.intro⟩, step137633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137634⟩, True.intro⟩
  decide +kernel

theorem step137635 : Forces 13 101 11 [1,4,0,6,0,3,0,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137636 : Forces 13 101 11 [1,4,10,6,0,3,0,0,7,8,9,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step137637 : Forces 13 101 11 [1,4,0,6,10,3,0,0,7,8,9,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step137638 : Forces 13 101 11 [1,4,0,6,0,3,10,0,7,8,9,2] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step137639 : Forces 13 101 11 [1,4,0,6,0,3,0,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step77434 : Forces 13 101 10 [1,4,0,6,0,3,0,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step137635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137636⟩, True.intro⟩, step137637⟩, True.intro⟩, step137638⟩, step137639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36653 : Forces 13 101 9 [1,4,0,6,0,3,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step77429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77430⟩, True.intro⟩, step77431⟩, True.intro⟩, step77432⟩, step77433⟩, True.intro⟩, True.intro⟩, step77434⟩, True.intro⟩
  decide +kernel

theorem step77435 : Forces 13 101 10 [1,4,0,6,0,3,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77436 : Forces 13 101 10 [1,4,9,6,0,3,0,0,7,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step214401 : Forces 13 101 12 [1,4,0,6,9,3,0,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step214402 : Forces 13 101 12 [1,4,11,6,9,3,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step214403 : Forces 13 101 12 [1,4,0,6,9,3,11,0,7,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a499290712830941442083c618830c2),(2308,p 0x5294)] ?_
  decide +kernel

theorem step214404 : Forces 13 101 12 [1,4,0,6,9,3,0,11,7,0,8,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step214405 : Forces 13 101 12 [1,4,0,6,9,3,0,0,7,11,8,2] [] Required := by
  refine collision 3 6 8 10 18 ?_
  decide +kernel

theorem step137640 : Forces 13 101 11 [1,4,0,6,9,3,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step214401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214403⟩, step214404⟩, True.intro⟩, step214405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77437 : Forces 13 101 10 [1,4,0,6,9,3,0,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137640
  decide +kernel

theorem step214406 : Forces 13 101 12 [1,4,0,6,0,3,9,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step379500 : Forces 13 101 14 [1,4,11,6,0,3,9,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step379501 : Forces 13 101 14 [1,4,11,6,13,3,9,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step379502 : Forces 13 101 14 [1,4,11,6,0,3,9,13,7,0,8,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step379503 : Forces 13 101 14 [1,4,11,6,0,3,9,0,7,13,8,2] [] Required := by
  refine collision 1 4 9 11 21 ?_
  decide +kernel

theorem step306954 : Forces 13 101 13 [1,4,11,6,0,3,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step379500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379501⟩, True.intro⟩, True.intro⟩, step379502⟩, True.intro⟩, step379503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214407 : Forces 13 101 12 [1,4,11,6,0,3,9,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step306954
  decide +kernel

theorem step379504 : Forces 13 101 14 [1,4,0,6,11,3,9,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379505 : Forces 13 101 14 [1,4,13,6,11,3,9,0,7,0,8,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step379506 : Forces 13 101 14 [1,4,0,6,11,3,9,13,7,0,8,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step379507 : Forces 13 101 14 [1,4,0,6,11,3,9,0,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step306955 : Forces 13 101 13 [1,4,0,6,11,3,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step379504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379506⟩, True.intro⟩, step379507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214408 : Forces 13 101 12 [1,4,0,6,11,3,9,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step306955
  decide +kernel

theorem step379508 : Forces 13 101 14 [1,4,0,6,0,3,9,11,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379509 : Forces 13 101 14 [1,4,13,6,0,3,9,11,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379510 : Forces 13 101 14 [1,4,0,6,13,3,9,11,7,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step379511 : Forces 13 101 14 [1,4,0,6,0,3,9,11,7,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step306956 : Forces 13 101 13 [1,4,0,6,0,3,9,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step379508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379509⟩, True.intro⟩, step379510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214409 : Forces 13 101 12 [1,4,0,6,0,3,9,11,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step306956
  decide +kernel

theorem step379512 : Forces 13 101 14 [1,4,0,6,0,3,9,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379513 : Forces 13 101 14 [1,4,13,6,0,3,9,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step379514 : Forces 13 101 14 [1,4,0,6,13,3,9,0,7,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step379515 : Forces 13 101 14 [1,4,0,6,0,3,9,13,7,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step306957 : Forces 13 101 13 [1,4,0,6,0,3,9,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step379512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379513⟩, True.intro⟩, step379514⟩, True.intro⟩, True.intro⟩, step379515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214410 : Forces 13 101 12 [1,4,0,6,0,3,9,0,7,11,8,2] [] Required := by
  refine advance 5 7 ?_ step306957
  decide +kernel

theorem step137641 : Forces 13 101 11 [1,4,0,6,0,3,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step214406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214407⟩, True.intro⟩, step214408⟩, True.intro⟩, True.intro⟩, step214409⟩, True.intro⟩, step214410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77438 : Forces 13 101 10 [1,4,0,6,0,3,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137641
  decide +kernel

theorem step214411 : Forces 13 101 12 [1,4,0,6,0,3,0,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214412 : Forces 13 101 12 [1,4,11,6,0,3,0,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step306958 : Forces 13 101 13 [1,4,0,6,11,3,0,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step306959 : Forces 13 101 13 [1,4,12,6,11,3,0,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step306960 : Forces 13 101 13 [1,4,0,6,11,3,12,9,7,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e34518828c2),(527,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step306961 : Forces 13 101 13 [1,4,0,6,11,3,0,9,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step214413 : Forces 13 101 12 [1,4,0,6,11,3,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step306958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306960⟩, True.intro⟩, True.intro⟩, step306961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306962 : Forces 13 101 13 [1,4,0,6,0,3,11,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step306963 : Forces 13 101 13 [1,4,12,6,0,3,11,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step306964 : Forces 13 101 13 [1,4,0,6,12,3,11,9,7,0,8,2] [] Required := by
  refine priced 41 [(1,p 0x19314918a40c51c528c3c618830c2),(4,p 0x64c52452902c418820c2)] ?_
  decide +kernel

theorem step306965 : Forces 13 101 13 [1,4,0,6,0,3,11,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step214414 : Forces 13 101 12 [1,4,0,6,0,3,11,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step306962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306963⟩, True.intro⟩, step306964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306966 : Forces 13 101 13 [1,4,0,6,0,3,0,9,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step306967 : Forces 13 101 13 [1,4,12,6,0,3,0,9,7,11,8,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step306968 : Forces 13 101 13 [1,4,0,6,12,3,0,9,7,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step306969 : Forces 13 101 13 [1,4,0,6,0,3,12,9,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step214415 : Forces 13 101 12 [1,4,0,6,0,3,0,9,7,11,8,2] [] Required := by
  refine splitGap ?_ step306966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306967⟩, True.intro⟩, step306968⟩, True.intro⟩, step306969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137642 : Forces 13 101 11 [1,4,0,6,0,3,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step214411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214412⟩, True.intro⟩, step214413⟩, True.intro⟩, step214414⟩, True.intro⟩, True.intro⟩, step214415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77439 : Forces 13 101 10 [1,4,0,6,0,3,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137642
  decide +kernel

theorem step214416 : Forces 13 101 12 [1,4,0,6,0,3,0,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214417 : Forces 13 101 12 [1,4,11,6,0,3,0,0,7,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step214418 : Forces 13 101 12 [1,4,0,6,11,3,0,0,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step306970 : Forces 13 101 13 [1,4,0,6,0,3,11,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step306971 : Forces 13 101 13 [1,4,12,6,0,3,11,0,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step306972 : Forces 13 101 13 [1,4,0,6,12,3,11,0,7,9,8,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step306973 : Forces 13 101 13 [1,4,0,6,0,3,11,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step214419 : Forces 13 101 12 [1,4,0,6,0,3,11,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step306970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306971⟩, True.intro⟩, step306972⟩, True.intro⟩, True.intro⟩, step306973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306974 : Forces 13 101 13 [1,4,0,6,0,3,0,11,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step306975 : Forces 13 101 13 [1,4,12,6,0,3,0,11,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step306976 : Forces 13 101 13 [1,4,0,6,12,3,0,11,7,9,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step306977 : Forces 13 101 13 [1,4,0,6,0,3,12,11,7,9,8,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step214420 : Forces 13 101 12 [1,4,0,6,0,3,0,11,7,9,8,2] [] Required := by
  refine splitGap ?_ step306974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306975⟩, True.intro⟩, step306976⟩, True.intro⟩, step306977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137643 : Forces 13 101 11 [1,4,0,6,0,3,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step214416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214417⟩, True.intro⟩, step214418⟩, True.intro⟩, step214419⟩, step214420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77440 : Forces 13 101 10 [1,4,0,6,0,3,0,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step137643
  decide +kernel

theorem step36654 : Forces 13 101 9 [1,4,0,6,0,3,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step77435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77436⟩, True.intro⟩, step77437⟩, True.intro⟩, step77438⟩, step77439⟩, True.intro⟩, step77440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16425 : Forces 13 101 8 [1,4,0,6,0,3,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step36648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36649⟩, True.intro⟩, step36650⟩, True.intro⟩, step36651⟩, step36652⟩, True.intro⟩, step36653⟩, step36654⟩, True.intro⟩
  decide +kernel

end Pure13L101
