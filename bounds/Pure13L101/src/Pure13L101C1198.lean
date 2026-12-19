import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36669 : Forces 13 101 9 [1,4,0,0,6,3,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step36670 : Forces 13 101 9 [1,4,8,0,6,3,0,7,0,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x65964c4a0a92730939488c41862083102),(1429,p 0x195494a439ce),(1428,p 0x2e5294)] ?_
  decide +kernel

theorem step36671 : Forces 13 101 9 [1,4,0,8,6,3,0,7,0,0,0,2] [] Required := by
  refine priced 10003 [(270,p 0x65964c4a0a94730939441c83c618830c2),(271,p 0x65964c4a0a94730939441c834618830c2),(270,p 0x65964a4a0992730839441c834618830c2),(2027,p 0x325294)] ?_
  decide +kernel

theorem step36672 : Forces 13 101 9 [1,4,0,0,6,3,8,7,0,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x65964c4a0524e29261492913c718838c2),(476,p 0xcb2a92940b1c318818c2),(477,p 0x32c92948b1c318818c2),(952,p 0xcaa4a52)] ?_
  decide +kernel

theorem step36673 : Forces 13 101 9 [1,4,0,0,6,3,0,7,8,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x659314918a41528e612728f34618830c2),(179,p 0x659314916a41324e610728d24318818c2),(714,p 0x64a52818c6),(1607,p 0x5ad6)] ?_
  decide +kernel

theorem step137701 : Forces 13 101 11 [1,4,0,0,6,3,0,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step214499 : Forces 13 101 12 [1,4,10,0,6,3,0,7,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step214500 : Forces 13 101 12 [1,4,10,11,6,3,0,7,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step214501 : Forces 13 101 12 [1,4,10,0,6,3,11,7,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step214502 : Forces 13 101 12 [1,4,10,0,6,3,0,7,11,8,0,2] [] Required := by
  refine priced 28 [(2,p 0x19316a18b48c5a0a94730939478c41862083102),(1,p 0x64c5a888e73073942908)] ?_
  decide +kernel

theorem step307095 : Forces 13 101 13 [1,4,10,0,6,3,0,7,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step307096 : Forces 13 101 13 [1,4,10,12,6,3,0,7,0,8,11,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step307097 : Forces 13 101 13 [1,4,10,0,6,3,12,7,0,8,11,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307098 : Forces 13 101 13 [1,4,10,0,6,3,0,7,12,8,11,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step214503 : Forces 13 101 12 [1,4,10,0,6,3,0,7,0,8,11,2] [] Required := by
  refine splitGap ?_ step307095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307096⟩, True.intro⟩, True.intro⟩, step307097⟩, True.intro⟩, step307098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137702 : Forces 13 101 11 [1,4,10,0,6,3,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step214499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214500⟩, True.intro⟩, True.intro⟩, step214501⟩, True.intro⟩, step214502⟩, True.intro⟩, step214503⟩, True.intro⟩
  decide +kernel

theorem step137703 : Forces 13 101 11 [1,4,0,10,6,3,0,7,0,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step137704 : Forces 13 101 11 [1,4,0,0,6,3,10,7,0,8,0,2] [] Required := by
  refine priced 10008 [(75,p 0x3262d464c4a0624e29261492913c718838c2),(149,p 0x3262d464c4a0624e29261492913c618830c2),(75,p 0x3262d464c4a0524e29261492913c618830c2),(1791,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step137705 : Forces 13 101 11 [1,4,0,0,6,3,0,7,10,8,0,2] [] Required := by
  refine priced 10004 [(732,p 0x3262d4316918b41528e612728f34618830c2),(244,p 0xc98b51120e60e728b1c318818c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step214504 : Forces 13 101 12 [1,4,0,0,6,3,0,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step379575 : Forces 13 101 14 [1,4,11,0,6,3,0,7,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379576 : Forces 13 101 14 [1,4,11,13,6,3,0,7,0,8,10,2] [] Required := by
  refine priced 10001 [(335,p 0x64c4a0992730839441c8),(439,p 0x3262504c939841ca),(105,p 0x32625044839841ca),(167,p 0x1525282241cc),(460,p 0x1325282241cc)] ?_
  decide +kernel

theorem step379577 : Forces 13 101 14 [1,4,11,0,6,3,13,7,0,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step379578 : Forces 13 101 14 [1,4,11,0,6,3,0,7,13,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step307099 : Forces 13 101 13 [1,4,11,0,6,3,0,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step379575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379576⟩, True.intro⟩, True.intro⟩, step379577⟩, True.intro⟩, step379578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214505 : Forces 13 101 12 [1,4,11,0,6,3,0,7,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step307099
  decide +kernel

theorem step214506 : Forces 13 101 12 [1,4,0,11,6,3,0,7,0,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step214507 : Forces 13 101 12 [1,4,0,0,6,3,11,7,0,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step214508 : Forces 13 101 12 [1,4,0,0,6,3,0,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step137706 : Forces 13 101 11 [1,4,0,0,6,3,0,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step214504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214505⟩, step214506⟩, True.intro⟩, True.intro⟩, step214507⟩, True.intro⟩, step214508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77469 : Forces 13 101 10 [1,4,0,0,6,3,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step137701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137702⟩, step137703⟩, True.intro⟩, True.intro⟩, step137704⟩, True.intro⟩, step137705⟩, True.intro⟩, step137706⟩, True.intro⟩
  decide +kernel

theorem step36674 : Forces 13 101 9 [1,4,0,0,6,3,0,7,0,8,0,2] [] Required := by
  refine advance 4 6 ?_ step77469
  decide +kernel

theorem step214509 : Forces 13 101 12 [1,4,0,0,6,3,0,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step307100 : Forces 13 101 13 [1,4,11,0,6,3,0,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step307101 : Forces 13 101 13 [1,4,11,12,6,3,0,7,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step307102 : Forces 13 101 13 [1,4,11,0,6,3,12,7,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step379579 : Forces 13 101 14 [1,4,11,0,6,3,0,7,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379580 : Forces 13 101 14 [1,4,11,13,6,3,0,7,12,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step379581 : Forces 13 101 14 [1,4,11,0,6,3,13,7,12,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step419724 : Forces 13 101 15 [1,4,11,0,6,3,0,7,12,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419725 : Forces 13 101 15 [1,4,11,14,6,3,0,7,12,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step419726 : Forces 13 101 15 [1,4,11,0,6,3,14,7,12,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step379582 : Forces 13 101 14 [1,4,11,0,6,3,0,7,12,13,8,2] [] Required := by
  refine splitGap ?_ step419724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419725⟩, True.intro⟩, True.intro⟩, step419726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307103 : Forces 13 101 13 [1,4,11,0,6,3,0,7,12,0,8,2] [] Required := by
  refine splitGap ?_ step379579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379580⟩, True.intro⟩, True.intro⟩, step379581⟩, True.intro⟩, True.intro⟩, step379582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379583 : Forces 13 101 14 [1,4,11,0,6,3,0,7,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379584 : Forces 13 101 14 [1,4,11,13,6,3,0,7,0,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step379585 : Forces 13 101 14 [1,4,11,0,6,3,13,7,0,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step379586 : Forces 13 101 14 [1,4,11,0,6,3,0,7,13,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step307104 : Forces 13 101 13 [1,4,11,0,6,3,0,7,0,12,8,2] [] Required := by
  refine splitGap ?_ step379583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379584⟩, True.intro⟩, True.intro⟩, step379585⟩, True.intro⟩, step379586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214510 : Forces 13 101 12 [1,4,11,0,6,3,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step307100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307101⟩, True.intro⟩, True.intro⟩, step307102⟩, True.intro⟩, step307103⟩, step307104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214511 : Forces 13 101 12 [1,4,0,11,6,3,0,7,0,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step214512 : Forces 13 101 12 [1,4,0,0,6,3,11,7,0,0,8,2] [] Required := by
  refine priced 4999 [(185,p 0x1964c4a0524e29261292913c618830c2),(741,p 0x32a92940d1c318818c2)] ?_
  decide +kernel

theorem step307105 : Forces 13 101 13 [1,4,0,0,6,3,0,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step379587 : Forces 13 101 14 [1,4,12,0,6,3,0,7,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379588 : Forces 13 101 14 [1,4,12,13,6,3,0,7,11,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step379589 : Forces 13 101 14 [1,4,12,0,6,3,13,7,11,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step419727 : Forces 13 101 15 [1,4,12,0,6,3,0,7,11,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419728 : Forces 13 101 15 [1,4,12,14,6,3,0,7,11,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step419729 : Forces 13 101 15 [1,4,12,0,6,3,14,7,11,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step379590 : Forces 13 101 14 [1,4,12,0,6,3,0,7,11,13,8,2] [] Required := by
  refine splitGap ?_ step419727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419728⟩, True.intro⟩, True.intro⟩, step419729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307106 : Forces 13 101 13 [1,4,12,0,6,3,0,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step379587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379588⟩, True.intro⟩, True.intro⟩, step379589⟩, True.intro⟩, True.intro⟩, step379590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307107 : Forces 13 101 13 [1,4,0,12,6,3,0,7,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step379591 : Forces 13 101 14 [1,4,0,0,6,3,12,7,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379592 : Forces 13 101 14 [1,4,13,0,6,3,12,7,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379593 : Forces 13 101 14 [1,4,0,13,6,3,12,7,11,0,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step379594 : Forces 13 101 14 [1,4,0,0,6,3,12,7,11,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step307108 : Forces 13 101 13 [1,4,0,0,6,3,12,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step379591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379592⟩, step379593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379595 : Forces 13 101 14 [1,4,0,0,6,3,0,7,11,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379596 : Forces 13 101 14 [1,4,13,0,6,3,0,7,11,12,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379597 : Forces 13 101 14 [1,4,0,13,6,3,0,7,11,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step379598 : Forces 13 101 14 [1,4,0,0,6,3,13,7,11,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step307109 : Forces 13 101 13 [1,4,0,0,6,3,0,7,11,12,8,2] [] Required := by
  refine splitGap ?_ step379595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379596⟩, step379597⟩, True.intro⟩, True.intro⟩, step379598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214513 : Forces 13 101 12 [1,4,0,0,6,3,0,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step307105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307106⟩, step307107⟩, True.intro⟩, True.intro⟩, step307108⟩, True.intro⟩, True.intro⟩, step307109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307110 : Forces 13 101 13 [1,4,0,0,6,3,0,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step379599 : Forces 13 101 14 [1,4,12,0,6,3,0,7,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379600 : Forces 13 101 14 [1,4,12,13,6,3,0,7,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step379601 : Forces 13 101 14 [1,4,12,0,6,3,13,7,0,11,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step419730 : Forces 13 101 15 [1,4,12,0,6,3,0,7,13,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419731 : Forces 13 101 15 [1,4,12,14,6,3,0,7,13,11,8,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step419732 : Forces 13 101 15 [1,4,12,0,6,3,14,7,13,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step379602 : Forces 13 101 14 [1,4,12,0,6,3,0,7,13,11,8,2] [] Required := by
  refine splitGap ?_ step419730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419731⟩, True.intro⟩, True.intro⟩, step419732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307111 : Forces 13 101 13 [1,4,12,0,6,3,0,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step379599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379600⟩, True.intro⟩, True.intro⟩, step379601⟩, True.intro⟩, step379602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307112 : Forces 13 101 13 [1,4,0,12,6,3,0,7,0,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step307113 : Forces 13 101 13 [1,4,0,0,6,3,12,7,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307114 : Forces 13 101 13 [1,4,0,0,6,3,0,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step214514 : Forces 13 101 12 [1,4,0,0,6,3,0,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step307110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307111⟩, step307112⟩, True.intro⟩, True.intro⟩, step307113⟩, True.intro⟩, step307114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137707 : Forces 13 101 11 [1,4,0,0,6,3,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step214509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214510⟩, step214511⟩, True.intro⟩, True.intro⟩, step214512⟩, True.intro⟩, step214513⟩, step214514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77470 : Forces 13 101 10 [1,4,0,0,6,3,0,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137707
  decide +kernel

theorem step36675 : Forces 13 101 9 [1,4,0,0,6,3,0,7,0,0,8,2] [] Required := by
  refine advance 4 6 ?_ step77470
  decide +kernel

theorem step16432 : Forces 13 101 8 [1,4,0,0,6,3,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step36669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36670⟩, step36671⟩, True.intro⟩, True.intro⟩, step36672⟩, True.intro⟩, step36673⟩, step36674⟩, step36675⟩, True.intro⟩
  decide +kernel

theorem step36676 : Forces 13 101 9 [1,4,0,0,6,3,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step36677 : Forces 13 101 9 [1,4,8,0,6,3,0,0,7,0,0,2] [] Required := by
  refine priced 10006 [(152,p 0x659314932a94730939478e41862083102),(606,p 0x65931492a992730939478c41862083102),(984,p 0x64a52889e39cc),(1591,p 0x64a5284210)] ?_
  decide +kernel

theorem step36678 : Forces 13 101 9 [1,4,0,8,6,3,0,0,7,0,0,2] [] Required := by
  refine priced 10002 [(25,p 0x659314932b94730a39449c83c718838c2),(761,p 0x659314932992730839441c834618830c2),(492,p 0x65929492278e730739418c6),(147,p 0xc94a5113c739839ca),(565,p 0x64a5284210),(148,p 0x325294)] ?_
  decide +kernel

theorem step36679 : Forces 13 101 9 [1,4,0,0,6,3,8,0,7,0,0,2] [] Required := by
  refine priced 9997 [(441,p 0x659314932620e2d061482913c718838c2),(147,p 0x659314932520e29061282913c718838c2),(1177,p 0x64a52818c6),(588,p 0x325294)] ?_
  decide +kernel

theorem step36680 : Forces 13 101 9 [1,4,0,0,6,3,0,8,7,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x659314918a41528e612728f34618830c2),(179,p 0x659314916a41324e610728d24318818c2),(714,p 0x64a52818c6),(1607,p 0x5ad6)] ?_
  decide +kernel

theorem step137708 : Forces 13 101 11 [1,4,0,0,6,3,0,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step137709 : Forces 13 101 11 [1,4,10,0,6,3,0,0,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step137710 : Forces 13 101 11 [1,4,0,10,6,3,0,0,7,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d4316932a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step137711 : Forces 13 101 11 [1,4,0,0,6,3,10,0,7,8,0,2] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316932520e290612828f34618830c2),(769,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x19316a12840b1c318818c2)] ?_
  decide +kernel

theorem step137712 : Forces 13 101 11 [1,4,0,0,6,3,0,10,7,8,0,2] [] Required := by
  refine priced 9997 [(714,p 0x3262d4316918b41528e612728f34618830c2),(357,p 0x19316a16b4911ce60e728b1c318818c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step214515 : Forces 13 101 12 [1,4,0,0,6,3,0,0,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step214516 : Forces 13 101 12 [1,4,11,0,6,3,0,0,7,8,10,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step214517 : Forces 13 101 12 [1,4,0,11,6,3,0,0,7,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step214518 : Forces 13 101 12 [1,4,0,0,6,3,11,0,7,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step214519 : Forces 13 101 12 [1,4,0,0,6,3,0,11,7,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step137713 : Forces 13 101 11 [1,4,0,0,6,3,0,0,7,8,10,2] [] Required := by
  refine splitGap ?_ step214515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214516⟩, step214517⟩, True.intro⟩, True.intro⟩, step214518⟩, step214519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77471 : Forces 13 101 10 [1,4,0,0,6,3,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step137708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137709⟩, step137710⟩, True.intro⟩, True.intro⟩, step137711⟩, step137712⟩, True.intro⟩, True.intro⟩, step137713⟩, True.intro⟩
  decide +kernel

theorem step36681 : Forces 13 101 9 [1,4,0,0,6,3,0,0,7,8,0,2] [] Required := by
  refine advance 4 6 ?_ step77471
  decide +kernel

theorem step214520 : Forces 13 101 12 [1,4,0,0,6,3,0,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step307115 : Forces 13 101 13 [1,4,11,0,6,3,0,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step307116 : Forces 13 101 13 [1,4,11,12,6,3,0,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step307117 : Forces 13 101 13 [1,4,11,0,6,3,12,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step379603 : Forces 13 101 14 [1,4,11,0,6,3,0,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379604 : Forces 13 101 14 [1,4,11,13,6,3,0,12,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step379605 : Forces 13 101 14 [1,4,11,0,6,3,13,12,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step419733 : Forces 13 101 15 [1,4,11,0,6,3,0,12,7,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419734 : Forces 13 101 15 [1,4,11,14,6,3,0,12,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step419735 : Forces 13 101 15 [1,4,11,0,6,3,14,12,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step379606 : Forces 13 101 14 [1,4,11,0,6,3,0,12,7,13,8,2] [] Required := by
  refine splitGap ?_ step419733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419734⟩, True.intro⟩, True.intro⟩, step419735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307118 : Forces 13 101 13 [1,4,11,0,6,3,0,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step379603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379604⟩, True.intro⟩, True.intro⟩, step379605⟩, True.intro⟩, True.intro⟩, step379606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379607 : Forces 13 101 14 [1,4,11,0,6,3,0,0,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step379608 : Forces 13 101 14 [1,4,11,13,6,3,0,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step379609 : Forces 13 101 14 [1,4,11,0,6,3,13,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step379610 : Forces 13 101 14 [1,4,11,0,6,3,0,13,7,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step307119 : Forces 13 101 13 [1,4,11,0,6,3,0,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step379607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379608⟩, True.intro⟩, True.intro⟩, step379609⟩, step379610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214521 : Forces 13 101 12 [1,4,11,0,6,3,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step307115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307116⟩, True.intro⟩, True.intro⟩, step307117⟩, step307118⟩, True.intro⟩, step307119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307120 : Forces 13 101 13 [1,4,0,11,6,3,0,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step307121 : Forces 13 101 13 [1,4,12,11,6,3,0,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step307122 : Forces 13 101 13 [1,4,0,11,6,3,12,0,7,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a4992907128309414420834618830c2),(277,p 0x64c524b9283894184a0a34618830c2)] ?_
  decide +kernel

theorem step307123 : Forces 13 101 13 [1,4,0,11,6,3,0,12,7,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step307124 : Forces 13 101 13 [1,4,0,11,6,3,0,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step214522 : Forces 13 101 12 [1,4,0,11,6,3,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step307120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307122⟩, step307123⟩, True.intro⟩, step307124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307125 : Forces 13 101 13 [1,4,0,0,6,3,11,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step379611 : Forces 13 101 14 [1,4,12,0,6,3,11,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379612 : Forces 13 101 14 [1,4,12,13,6,3,11,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step379613 : Forces 13 101 14 [1,4,12,0,6,3,11,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step379614 : Forces 13 101 14 [1,4,12,0,6,3,11,0,7,13,8,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step307126 : Forces 13 101 13 [1,4,12,0,6,3,11,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step379611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379613⟩, True.intro⟩, step379614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379615 : Forces 13 101 14 [1,4,0,12,6,3,11,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379616 : Forces 13 101 14 [1,4,13,12,6,3,11,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step379617 : Forces 13 101 14 [1,4,0,12,6,3,11,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step379618 : Forces 13 101 14 [1,4,0,12,6,3,11,0,7,13,8,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step307127 : Forces 13 101 13 [1,4,0,12,6,3,11,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step379615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379617⟩, True.intro⟩, step379618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379619 : Forces 13 101 14 [1,4,0,0,6,3,11,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step439147 : Forces 13 101 16 [1,4,13,0,6,3,11,12,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439148 : Forces 13 101 16 [1,4,13,15,6,3,11,12,7,0,8,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step439149 : Forces 13 101 16 [1,4,13,0,6,3,11,12,7,15,8,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step419736 : Forces 13 101 15 [1,4,13,0,6,3,11,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step439147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379620 : Forces 13 101 14 [1,4,13,0,6,3,11,12,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step419736
  decide +kernel

theorem step379621 : Forces 13 101 14 [1,4,0,13,6,3,11,12,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step379622 : Forces 13 101 14 [1,4,0,0,6,3,11,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step307128 : Forces 13 101 13 [1,4,0,0,6,3,11,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step379619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379620⟩, step379621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307129 : Forces 13 101 13 [1,4,0,0,6,3,11,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step214523 : Forces 13 101 12 [1,4,0,0,6,3,11,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step307125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307126⟩, step307127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307128⟩, True.intro⟩, step307129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307130 : Forces 13 101 13 [1,4,0,0,6,3,0,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step379623 : Forces 13 101 14 [1,4,12,0,6,3,0,11,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379624 : Forces 13 101 14 [1,4,12,13,6,3,0,11,7,0,8,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step379625 : Forces 13 101 14 [1,4,12,0,6,3,13,11,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step419737 : Forces 13 101 15 [1,4,12,0,6,3,0,11,7,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419738 : Forces 13 101 15 [1,4,12,14,6,3,0,11,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step419739 : Forces 13 101 15 [1,4,12,0,6,3,14,11,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step379626 : Forces 13 101 14 [1,4,12,0,6,3,0,11,7,13,8,2] [] Required := by
  refine splitGap ?_ step419737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419738⟩, True.intro⟩, True.intro⟩, step419739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307131 : Forces 13 101 13 [1,4,12,0,6,3,0,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step379623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379624⟩, True.intro⟩, True.intro⟩, step379625⟩, True.intro⟩, True.intro⟩, step379626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307132 : Forces 13 101 13 [1,4,0,12,6,3,0,11,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step379627 : Forces 13 101 14 [1,4,0,0,6,3,12,11,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379628 : Forces 13 101 14 [1,4,13,0,6,3,12,11,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379629 : Forces 13 101 14 [1,4,0,13,6,3,12,11,7,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step379630 : Forces 13 101 14 [1,4,0,0,6,3,12,11,7,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step307133 : Forces 13 101 13 [1,4,0,0,6,3,12,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step379627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379628⟩, step379629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379631 : Forces 13 101 14 [1,4,0,0,6,3,0,11,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379632 : Forces 13 101 14 [1,4,13,0,6,3,0,11,7,12,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379633 : Forces 13 101 14 [1,4,0,13,6,3,0,11,7,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step379634 : Forces 13 101 14 [1,4,0,0,6,3,13,11,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step307134 : Forces 13 101 13 [1,4,0,0,6,3,0,11,7,12,8,2] [] Required := by
  refine splitGap ?_ step379631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379632⟩, step379633⟩, True.intro⟩, True.intro⟩, step379634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214524 : Forces 13 101 12 [1,4,0,0,6,3,0,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step307130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307131⟩, step307132⟩, True.intro⟩, True.intro⟩, step307133⟩, True.intro⟩, True.intro⟩, step307134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307135 : Forces 13 101 13 [1,4,0,0,6,3,0,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step379635 : Forces 13 101 14 [1,4,12,0,6,3,0,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step379636 : Forces 13 101 14 [1,4,12,13,6,3,0,0,7,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step379637 : Forces 13 101 14 [1,4,12,0,6,3,13,0,7,11,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step419740 : Forces 13 101 15 [1,4,12,0,6,3,0,13,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419741 : Forces 13 101 15 [1,4,12,14,6,3,0,13,7,11,8,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step419742 : Forces 13 101 15 [1,4,12,0,6,3,14,13,7,11,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step379638 : Forces 13 101 14 [1,4,12,0,6,3,0,13,7,11,8,2] [] Required := by
  refine splitGap ?_ step419740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419741⟩, True.intro⟩, True.intro⟩, step419742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307136 : Forces 13 101 13 [1,4,12,0,6,3,0,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step379635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379636⟩, True.intro⟩, True.intro⟩, step379637⟩, step379638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307137 : Forces 13 101 13 [1,4,0,12,6,3,0,0,7,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step307138 : Forces 13 101 13 [1,4,0,0,6,3,12,0,7,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307139 : Forces 13 101 13 [1,4,0,0,6,3,0,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step214525 : Forces 13 101 12 [1,4,0,0,6,3,0,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step307135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307136⟩, step307137⟩, True.intro⟩, True.intro⟩, step307138⟩, step307139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137714 : Forces 13 101 11 [1,4,0,0,6,3,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step214520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214521⟩, step214522⟩, True.intro⟩, True.intro⟩, step214523⟩, step214524⟩, True.intro⟩, step214525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77472 : Forces 13 101 10 [1,4,0,0,6,3,0,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137714
  decide +kernel

theorem step36682 : Forces 13 101 9 [1,4,0,0,6,3,0,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step77472
  decide +kernel

theorem step16433 : Forces 13 101 8 [1,4,0,0,6,3,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step36676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36677⟩, step36678⟩, True.intro⟩, True.intro⟩, step36679⟩, step36680⟩, True.intro⟩, step36681⟩, step36682⟩, True.intro⟩
  decide +kernel

end Pure13L101
