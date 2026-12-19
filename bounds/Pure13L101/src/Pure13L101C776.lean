import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14299 : Forces 13 101 8 [1,3,5,0,0,6,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62278a41852082902),(1,p 0x196594d320e61e68841842082102),(1,p 0x196534d11ce61a2908)] ?_
  decide +kernel

theorem step14300 : Forces 13 101 8 [1,3,5,7,0,6,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0xcb2cb2a92731118a40c51862882942),(171,p 0xcb2cb2992731118a40c51862882942),(251,p 0xcb2caa990730f14a40a51852882942),(164,p 0x6596534c839878a520528c2944),(178,p 0x196554d320e61e2948),(105,p 0x196554d120e61a2948),(171,p 0x659553448398314a),(181,p 0x659553447398314a),(101,p 0x6594d3447398314a),(4,p 0x6594d1447398314a),(177,p 0x6574d1447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step14301 : Forces 13 101 8 [1,3,5,0,7,6,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2caa992730839468c41862083102),(454,p 0xcb2ba6890730739468c41852082902),(455,p 0xcaa9a239ce),(3636,p 0xbaa9a239ce),(455,p 0x2eaa64210)] ?_
  decide +kernel

theorem step14302 : Forces 13 101 8 [1,3,5,0,0,6,7,0,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2aa6420e21061e58841842082102),(1,p 0x5d54c8420294a)] ?_
  decide +kernel

theorem step122690 : Forces 13 101 11 [1,3,5,0,0,6,0,7,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step122691 : Forces 13 101 11 [1,3,5,10,0,6,0,7,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0x65964c4a0a92731118a40c51862882942),(171,p 0x65964c4a0992731118a40c51862882942),(251,p 0x65964a4a0990730f14a40a51852882942),(164,p 0x32cb24a504c839878a520528c2944),(178,p 0xcb2a92941320e61e2948),(105,p 0xcb2a92941120e61a2948),(171,p 0x32caa4a50448398314a),(181,p 0x32caa4a50447398314a),(101,p 0x32ca64a50447398314a),(4,p 0xcb24a52447398314a),(177,p 0xcae4a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step122692 : Forces 13 101 11 [1,3,5,0,10,6,0,7,0,0,0,2] [] Required := by
  refine priced 9999 [(714,p 0x65964a4a0992730839468c41862083102),(1429,p 0x32a92948739c2108),(2857,p 0x175494a439ce)] ?_
  decide +kernel

theorem step122693 : Forces 13 101 11 [1,3,5,0,0,6,10,7,0,0,0,2] [] Required := by
  refine priced 10001 [(1053,p 0x32caa525025271e58841842082102),(526,p 0x195d325281a58841842082102),(1579,p 0x1955325281a2108),(526,p 0x65525291a2108)] ?_
  decide +kernel

theorem step196302 : Forces 13 101 12 [1,3,5,0,0,6,0,7,10,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step196303 : Forces 13 101 12 [1,3,5,11,0,6,0,7,10,0,0,2] [] Required := by
  refine priced 9998 [(192,p 0x32c98a48a520a9273111ca40c51862883142),(577,p 0x32c94a49120e61a2948),(1346,p 0xc98a5111ce61a2948),(577,p 0xc94a5111ce61a2948)] ?_
  decide +kernel

theorem step196304 : Forces 13 101 12 [1,3,5,0,11,6,0,7,10,0,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step196305 : Forces 13 101 12 [1,3,5,0,0,6,11,7,10,0,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step285468 : Forces 13 101 13 [1,3,5,0,0,6,0,7,10,11,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62278a41852082902),(1,p 0x19316a18b49320e61e68841842082102),(1,p 0xc98b5111ce61a2908)] ?_
  decide +kernel

theorem step285469 : Forces 13 101 13 [1,3,5,12,0,6,0,7,10,11,0,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step366577 : Forces 13 101 14 [1,3,5,0,12,6,0,7,10,11,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step366578 : Forces 13 101 14 [1,3,5,13,12,6,0,7,10,11,0,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step366579 : Forces 13 101 14 [1,3,5,0,12,6,13,7,10,11,0,2] [] Required := by
  refine priced 12 [(1,p 0x19316a18b48c5a068c41862083102)] ?_
  decide +kernel

theorem step412915 : Forces 13 101 15 [1,3,5,0,12,6,0,7,10,11,13,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step412916 : Forces 13 101 15 [1,3,5,14,12,6,0,7,10,11,13,2] [] Required := by
  refine collision 3 5 9 12 26 ?_
  decide +kernel

theorem step412917 : Forces 13 101 15 [1,3,5,0,12,6,14,7,10,11,13,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step366580 : Forces 13 101 14 [1,3,5,0,12,6,0,7,10,11,13,2] [] Required := by
  refine splitGap ?_ step412915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412916⟩, True.intro⟩, True.intro⟩, step412917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285470 : Forces 13 101 13 [1,3,5,0,12,6,0,7,10,11,0,2] [] Required := by
  refine splitGap ?_ step366577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366578⟩, True.intro⟩, True.intro⟩, step366579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366580⟩, True.intro⟩
  decide +kernel

theorem step285471 : Forces 13 101 13 [1,3,5,0,0,6,12,7,10,11,0,2] [] Required := by
  refine priced 2 [(1,p 0xc5ac6922106)] ?_
  decide +kernel

theorem step285472 : Forces 13 101 13 [1,3,5,0,0,6,0,7,10,11,12,2] [] Required := by
  refine priced 1 [(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step196306 : Forces 13 101 12 [1,3,5,0,0,6,0,7,10,11,0,2] [] Required := by
  refine splitGap ?_ step285468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285469⟩, step285470⟩, True.intro⟩, step285471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285472⟩, True.intro⟩
  decide +kernel

theorem step196307 : Forces 13 101 12 [1,3,5,0,0,6,0,7,10,0,11,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step122694 : Forces 13 101 11 [1,3,5,0,0,6,0,7,10,0,0,2] [] Required := by
  refine splitGap ?_ step196302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196303⟩, step196304⟩, True.intro⟩, step196305⟩, True.intro⟩, True.intro⟩, step196306⟩, step196307⟩, True.intro⟩
  decide +kernel

theorem step196308 : Forces 13 101 12 [1,3,5,0,0,6,0,7,0,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step196309 : Forces 13 101 12 [1,3,5,11,0,6,0,7,0,10,0,2] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step285473 : Forces 13 101 13 [1,3,5,0,11,6,0,7,0,10,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step285474 : Forces 13 101 13 [1,3,5,12,11,6,0,7,0,10,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step366581 : Forces 13 101 14 [1,3,5,0,11,6,12,7,0,10,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step366582 : Forces 13 101 14 [1,3,5,13,11,6,12,7,0,10,0,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step412918 : Forces 13 101 15 [1,3,5,0,11,6,12,7,13,10,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step412919 : Forces 13 101 15 [1,3,5,14,11,6,12,7,13,10,0,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step436130 : Forces 13 101 16 [1,3,5,0,11,6,12,7,13,10,14,2] [15] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step436131 : Forces 13 101 16 [1,3,5,15,11,6,12,7,13,10,14,2] [] Required := by
  refine collision 3 5 9 12 26 ?_
  decide +kernel

theorem step412920 : Forces 13 101 15 [1,3,5,0,11,6,12,7,13,10,14,2] [] Required := by
  refine splitGap ?_ step436130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366583 : Forces 13 101 14 [1,3,5,0,11,6,12,7,13,10,0,2] [] Required := by
  refine splitGap ?_ step412918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412920⟩, True.intro⟩
  decide +kernel

theorem step366584 : Forces 13 101 14 [1,3,5,0,11,6,12,7,0,10,13,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step285475 : Forces 13 101 13 [1,3,5,0,11,6,12,7,0,10,0,2] [] Required := by
  refine splitGap ?_ step366581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366583⟩, True.intro⟩, step366584⟩, True.intro⟩
  decide +kernel

theorem step366585 : Forces 13 101 14 [1,3,5,0,11,6,0,7,12,10,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step366586 : Forces 13 101 14 [1,3,5,13,11,6,0,7,12,10,0,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step366587 : Forces 13 101 14 [1,3,5,0,11,6,13,7,12,10,0,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step412921 : Forces 13 101 15 [1,3,5,0,11,6,0,7,12,10,13,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step412922 : Forces 13 101 15 [1,3,5,14,11,6,0,7,12,10,13,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step445831 : Forces 13 101 17 [1,3,5,0,11,6,14,7,12,10,13,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step445832 : Forces 13 101 17 [1,3,5,16,11,6,14,7,12,10,13,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step436132 : Forces 13 101 16 [1,3,5,0,11,6,14,7,12,10,13,2] [] Required := by
  refine splitGap ?_ step445831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412923 : Forces 13 101 15 [1,3,5,0,11,6,14,7,12,10,13,2] [] Required := by
  refine advance 10 12 ?_ step436132
  decide +kernel

theorem step366588 : Forces 13 101 14 [1,3,5,0,11,6,0,7,12,10,13,2] [] Required := by
  refine splitGap ?_ step412921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412922⟩, True.intro⟩, True.intro⟩, step412923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285476 : Forces 13 101 13 [1,3,5,0,11,6,0,7,12,10,0,2] [] Required := by
  refine splitGap ?_ step366585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366586⟩, True.intro⟩, True.intro⟩, step366587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366588⟩, True.intro⟩
  decide +kernel

theorem step285477 : Forces 13 101 13 [1,3,5,0,11,6,0,7,0,10,12,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step196310 : Forces 13 101 12 [1,3,5,0,11,6,0,7,0,10,0,2] [] Required := by
  refine splitGap ?_ step285473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285474⟩, True.intro⟩, True.intro⟩, step285475⟩, True.intro⟩, step285476⟩, True.intro⟩, step285477⟩, True.intro⟩
  decide +kernel

theorem step196311 : Forces 13 101 12 [1,3,5,0,0,6,11,7,0,10,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0xc98b51525281a48841842082102),(1,p 0x18b59325281a2108)] ?_
  decide +kernel

theorem step285478 : Forces 13 101 13 [1,3,5,0,0,6,0,7,11,10,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62278a41852082902),(1,p 0x19316a18b49320e61e68841842082102),(1,p 0xc98b5111ce61a2908)] ?_
  decide +kernel

theorem step285479 : Forces 13 101 13 [1,3,5,12,0,6,0,7,11,10,0,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step285480 : Forces 13 101 13 [1,3,5,0,12,6,0,7,11,10,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step285481 : Forces 13 101 13 [1,3,5,0,0,6,12,7,11,10,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step285482 : Forces 13 101 13 [1,3,5,0,0,6,0,7,11,10,12,2] [] Required := by
  refine priced 1 [(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step196312 : Forces 13 101 12 [1,3,5,0,0,6,0,7,11,10,0,2] [] Required := by
  refine splitGap ?_ step285478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285479⟩, step285480⟩, True.intro⟩, step285481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285482⟩, True.intro⟩
  decide +kernel

theorem step196313 : Forces 13 101 12 [1,3,5,0,0,6,0,7,0,10,11,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e61a58841842082102),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step122695 : Forces 13 101 11 [1,3,5,0,0,6,0,7,0,10,0,2] [] Required := by
  refine splitGap ?_ step196308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196309⟩, step196310⟩, True.intro⟩, step196311⟩, True.intro⟩, step196312⟩, True.intro⟩, step196313⟩, True.intro⟩
  decide +kernel

theorem step122696 : Forces 13 101 11 [1,3,5,0,0,6,0,7,0,0,10,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step67044 : Forces 13 101 10 [1,3,5,0,0,6,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step122690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122691⟩, step122692⟩, True.intro⟩, step122693⟩, True.intro⟩, step122694⟩, step122695⟩, step122696⟩, True.intro⟩
  decide +kernel

theorem step31661 : Forces 13 101 9 [1,3,5,0,0,6,0,7,0,0,0,2] [] Required := by
  refine advance 0 3 ?_ step67044
  decide +kernel

theorem step14303 : Forces 13 101 8 [1,3,5,0,0,6,0,7,0,0,0,2] [] Required := by
  refine advance 1 3 ?_ step31661
  decide +kernel

theorem step14304 : Forces 13 101 8 [1,3,5,0,0,6,0,0,7,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step122697 : Forces 13 101 11 [1,3,5,0,0,6,0,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step122698 : Forces 13 101 11 [1,3,5,10,0,6,0,0,0,7,0,2] [] Required := by
  refine priced 9999 [(251,p 0x64c5a8cb2a92731118a40c51862882942),(171,p 0x64c5a8cb2992731118a40c51862882942),(251,p 0x64c5a8caa990730f14a40a51852882942),(164,p 0x3262d46534c839878a520528c2944),(178,p 0xc98b5154d320e61e2948),(105,p 0xc98b5154d120e61a2948),(171,p 0x3262d4553448398314a),(181,p 0x3262d4553447398314a),(101,p 0x3262d44d3447398314a),(4,p 0x3262d44d1447398314a),(177,p 0x325ad44d1447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step196314 : Forces 13 101 12 [1,3,5,0,10,6,0,0,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step196315 : Forces 13 101 12 [1,3,5,11,10,6,0,0,0,7,0,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step196316 : Forces 13 101 12 [1,3,5,0,10,6,11,0,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d4655290712830841478c41862083102),(7,p 0x62d64c84202108),(4,p 0x264210)] ?_
  decide +kernel

theorem step285483 : Forces 13 101 13 [1,3,5,0,10,6,0,11,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step285484 : Forces 13 101 13 [1,3,5,12,10,6,0,11,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step366589 : Forces 13 101 14 [1,3,5,0,10,6,12,11,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step366590 : Forces 13 101 14 [1,3,5,13,10,6,12,11,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step412924 : Forces 13 101 15 [1,3,5,0,10,6,12,11,13,7,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step412925 : Forces 13 101 15 [1,3,5,14,10,6,12,11,13,7,0,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step412926 : Forces 13 101 15 [1,3,5,0,10,6,12,11,13,7,14,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step366591 : Forces 13 101 14 [1,3,5,0,10,6,12,11,13,7,0,2] [] Required := by
  refine splitGap ?_ step412924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412926⟩, True.intro⟩
  decide +kernel

theorem step366592 : Forces 13 101 14 [1,3,5,0,10,6,12,11,0,7,13,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step285485 : Forces 13 101 13 [1,3,5,0,10,6,12,11,0,7,0,2] [] Required := by
  refine splitGap ?_ step366589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366591⟩, True.intro⟩, step366592⟩, True.intro⟩
  decide +kernel

theorem step285486 : Forces 13 101 13 [1,3,5,0,10,6,0,11,12,7,0,2] [] Required := by
  refine priced 9998 [(714,p 0xc98b50c5a4990730739468c41852082902),(2857,p 0x18b58739c2108)] ?_
  decide +kernel

theorem step285487 : Forces 13 101 13 [1,3,5,0,10,6,0,11,0,7,12,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step196317 : Forces 13 101 12 [1,3,5,0,10,6,0,11,0,7,0,2] [] Required := by
  refine splitGap ?_ step285483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285484⟩, True.intro⟩, True.intro⟩, step285485⟩, True.intro⟩, step285486⟩, True.intro⟩, step285487⟩, True.intro⟩
  decide +kernel

theorem step196318 : Forces 13 101 12 [1,3,5,0,10,6,0,0,11,7,0,2] [] Required := by
  refine priced 9998 [(714,p 0x3262d431692a990730739468c41852082902),(2857,p 0x18b5913c73982108)] ?_
  decide +kernel

theorem step196319 : Forces 13 101 12 [1,3,5,0,10,6,0,0,0,7,11,2] [] Required := by
  refine priced 10 [(1,p 0xaa688e730739458841842082102),(1,p 0x5533c739858841842082102),(4,p 0x9a239ce)] ?_
  decide +kernel

theorem step122699 : Forces 13 101 11 [1,3,5,0,10,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step196314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196315⟩, True.intro⟩, True.intro⟩, step196316⟩, step196317⟩, step196318⟩, True.intro⟩, step196319⟩, True.intro⟩
  decide +kernel

theorem step122700 : Forces 13 101 11 [1,3,5,0,0,6,10,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8aa6420e21061e58841842082102),(1,p 0x3262d455321071a48841842082102),(1,p 0x18b59321081a2108),(2,p 0x4c8420294a)] ?_
  decide +kernel

theorem step196320 : Forces 13 101 12 [1,3,5,0,0,6,0,10,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step196321 : Forces 13 101 12 [1,3,5,11,0,6,0,10,0,7,0,2] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step285488 : Forces 13 101 13 [1,3,5,0,11,6,0,10,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step285489 : Forces 13 101 13 [1,3,5,12,11,6,0,10,0,7,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step366593 : Forces 13 101 14 [1,3,5,0,11,6,12,10,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step366594 : Forces 13 101 14 [1,3,5,13,11,6,12,10,0,7,0,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step412927 : Forces 13 101 15 [1,3,5,0,11,6,12,10,13,7,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step412928 : Forces 13 101 15 [1,3,5,14,11,6,12,10,13,7,0,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step412929 : Forces 13 101 15 [1,3,5,0,11,6,12,10,13,7,14,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step366595 : Forces 13 101 14 [1,3,5,0,11,6,12,10,13,7,0,2] [] Required := by
  refine splitGap ?_ step412927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412929⟩, True.intro⟩
  decide +kernel

theorem step366596 : Forces 13 101 14 [1,3,5,0,11,6,12,10,0,7,13,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step285490 : Forces 13 101 13 [1,3,5,0,11,6,12,10,0,7,0,2] [] Required := by
  refine splitGap ?_ step366593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366595⟩, True.intro⟩, step366596⟩, True.intro⟩
  decide +kernel

theorem step366597 : Forces 13 101 14 [1,3,5,0,11,6,0,10,12,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step366598 : Forces 13 101 14 [1,3,5,13,11,6,0,10,12,7,0,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step366599 : Forces 13 101 14 [1,3,5,0,11,6,13,10,12,7,0,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step366600 : Forces 13 101 14 [1,3,5,0,11,6,0,10,12,7,13,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step285491 : Forces 13 101 13 [1,3,5,0,11,6,0,10,12,7,0,2] [] Required := by
  refine splitGap ?_ step366597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366598⟩, True.intro⟩, True.intro⟩, step366599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366600⟩, True.intro⟩
  decide +kernel

theorem step285492 : Forces 13 101 13 [1,3,5,0,11,6,0,10,0,7,12,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step196322 : Forces 13 101 12 [1,3,5,0,11,6,0,10,0,7,0,2] [] Required := by
  refine splitGap ?_ step285488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285489⟩, True.intro⟩, True.intro⟩, step285490⟩, True.intro⟩, step285491⟩, True.intro⟩, step285492⟩, True.intro⟩
  decide +kernel

theorem step196323 : Forces 13 101 12 [1,3,5,0,0,6,11,10,0,7,0,2] [] Required := by
  refine priced 10 [(2,p 0xc98b51529281e58841842082102),(1,p 0x18b5894a4294a),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step196324 : Forces 13 101 12 [1,3,5,0,0,6,0,10,11,7,0,2] [] Required := by
  refine priced 4 [(1,p 0xc98b5111ce61a48841842082102),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step196325 : Forces 13 101 12 [1,3,5,0,0,6,0,10,0,7,11,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e61a58841842082102),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step122701 : Forces 13 101 11 [1,3,5,0,0,6,0,10,0,7,0,2] [] Required := by
  refine splitGap ?_ step196320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196321⟩, step196322⟩, True.intro⟩, step196323⟩, True.intro⟩, step196324⟩, True.intro⟩, step196325⟩, True.intro⟩
  decide +kernel

theorem step196326 : Forces 13 101 12 [1,3,5,0,0,6,0,0,10,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62278a41852082902),(1,p 0x64c5a862d24d320e61e68841842082102),(1,p 0x3262d44d11ce61a2908)] ?_
  decide +kernel

theorem step196327 : Forces 13 101 12 [1,3,5,11,0,6,0,0,10,7,0,2] [] Required := by
  refine priced 4 [(1,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step196328 : Forces 13 101 12 [1,3,5,0,11,6,0,0,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step196329 : Forces 13 101 12 [1,3,5,0,0,6,11,0,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step196330 : Forces 13 101 12 [1,3,5,0,0,6,0,11,10,7,0,2] [] Required := by
  refine priced 4 [(1,p 0xc98b5111ce61a48841842082102),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step196331 : Forces 13 101 12 [1,3,5,0,0,6,0,0,10,7,11,2] [] Required := by
  refine priced 2 [(1,p 0x133c73986922106)] ?_
  decide +kernel

theorem step122702 : Forces 13 101 11 [1,3,5,0,0,6,0,0,10,7,0,2] [] Required := by
  refine splitGap ?_ step196326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196327⟩, step196328⟩, True.intro⟩, step196329⟩, step196330⟩, True.intro⟩, True.intro⟩, step196331⟩, True.intro⟩
  decide +kernel

theorem step122703 : Forces 13 101 11 [1,3,5,0,0,6,0,0,0,7,10,2] [] Required := by
  refine priced 5 [(1,p 0x154cf1ce61a58841842082102),(2,p 0x1344739c294a)] ?_
  decide +kernel

theorem step67045 : Forces 13 101 10 [1,3,5,0,0,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step122697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122698⟩, step122699⟩, True.intro⟩, step122700⟩, step122701⟩, step122702⟩, True.intro⟩, step122703⟩, True.intro⟩
  decide +kernel

theorem step31662 : Forces 13 101 9 [1,3,5,0,0,6,0,0,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step67045
  decide +kernel

theorem step14305 : Forces 13 101 8 [1,3,5,0,0,6,0,0,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step31662
  decide +kernel

theorem step14306 : Forces 13 101 8 [1,3,5,0,0,6,0,0,0,0,7,2] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step6771 : Forces 13 101 7 [1,3,5,0,0,6,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step14299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14300⟩, step14301⟩, True.intro⟩, step14302⟩, step14303⟩, step14304⟩, step14305⟩, step14306⟩, True.intro⟩
  decide +kernel

theorem step14307 : Forces 13 101 8 [1,3,5,0,0,0,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a278a41852082902),(1,p 0x196594c941c89e68841842082102),(1,p 0x196534c841c79a2908)] ?_
  decide +kernel

theorem step14308 : Forces 13 101 8 [1,3,5,7,0,0,6,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

theorem step14309 : Forces 13 101 8 [1,3,5,0,7,0,6,0,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2caa4a0e44831468a41852082902),(1,p 0x6554c8420318c),(1,p 0x5d54c8420318c)] ?_
  decide +kernel

theorem step14310 : Forces 13 101 8 [1,3,5,0,0,7,6,0,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2aa6420e21061e58841842082102),(1,p 0x5d54c8420294a)] ?_
  decide +kernel

theorem step14311 : Forces 13 101 8 [1,3,5,0,0,0,6,7,0,0,0,2] [] Required := by
  refine priced 10000 [(227,p 0xcb2c94940a49c9a268a41852082902),(114,p 0xcb2a94940949c89e58a41852082902),(1136,p 0xcb2a94940949c89e58841842082102),(114,p 0x196494a479a58841842082102),(795,p 0x195494a47962108),(796,p 0x195494a4294a)] ?_
  decide +kernel

theorem step122704 : Forces 13 101 11 [1,3,5,0,0,0,6,0,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step122705 : Forces 13 101 11 [1,3,5,10,0,0,6,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step196332 : Forces 13 101 12 [1,3,5,0,10,0,6,0,7,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step196333 : Forces 13 101 12 [1,3,5,11,10,0,6,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step285493 : Forces 13 101 13 [1,3,5,0,10,11,6,0,7,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step285494 : Forces 13 101 13 [1,3,5,12,10,11,6,0,7,0,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step285495 : Forces 13 101 13 [1,3,5,0,10,11,6,12,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314914a40a51c68a41852082902),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step366601 : Forces 13 101 14 [1,3,5,0,10,11,6,0,7,12,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step366602 : Forces 13 101 14 [1,3,5,13,10,11,6,0,7,12,0,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step366603 : Forces 13 101 14 [1,3,5,0,10,11,6,13,7,12,0,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step366604 : Forces 13 101 14 [1,3,5,0,10,11,6,0,7,12,13,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step285496 : Forces 13 101 13 [1,3,5,0,10,11,6,0,7,12,0,2] [] Required := by
  refine splitGap ?_ step366601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366603⟩, True.intro⟩, True.intro⟩, step366604⟩, True.intro⟩
  decide +kernel

theorem step285497 : Forces 13 101 13 [1,3,5,0,10,11,6,0,7,0,12,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step196334 : Forces 13 101 12 [1,3,5,0,10,11,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step285493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285495⟩, True.intro⟩, step285496⟩, step285497⟩, True.intro⟩
  decide +kernel

theorem step196335 : Forces 13 101 12 [1,3,5,0,10,0,6,11,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step196336 : Forces 13 101 12 [1,3,5,0,10,0,6,0,7,11,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e4c731458a41852082902),(1,p 0x3262d431692a4a0e44731458a41852082902),(2,p 0x18b588420318c)] ?_
  decide +kernel

theorem step196337 : Forces 13 101 12 [1,3,5,0,10,0,6,0,7,0,11,2] [] Required := by
  refine priced 5 [(1,p 0x192949264a0e3c731458841842082102),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step122706 : Forces 13 101 11 [1,3,5,0,10,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step196332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196333⟩, True.intro⟩, step196334⟩, True.intro⟩, step196335⟩, True.intro⟩, step196336⟩, step196337⟩, True.intro⟩
  decide +kernel

theorem step122707 : Forces 13 101 11 [1,3,5,0,0,10,6,0,7,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x65931492a520e25061e68a41852082902),(2,p 0x3252942108162108),(1,p 0xb94a508420294a)] ?_
  decide +kernel

theorem step122708 : Forces 13 101 11 [1,3,5,0,0,0,6,10,7,0,0,2] [] Required := by
  refine priced 10002 [(536,p 0x32c98a48a52089e58a41852082902),(357,p 0x1954a52489e58a41842082102),(536,p 0x65529491e5922106),(1964,p 0x1954a5247962108),(536,p 0x64a5286962108)] ?_
  decide +kernel

theorem step122709 : Forces 13 101 11 [1,3,5,0,0,0,6,0,7,10,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5a862d254941c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step122710 : Forces 13 101 11 [1,3,5,0,0,0,6,0,7,0,10,2] [] Required := by
  refine priced 2 [(1,p 0x529421081a5922106),(1,p 0x529421081a294a)] ?_
  decide +kernel

theorem step67046 : Forces 13 101 10 [1,3,5,0,0,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step122704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122705⟩, step122706⟩, step122707⟩, True.intro⟩, step122708⟩, True.intro⟩, step122709⟩, step122710⟩, True.intro⟩
  decide +kernel

theorem step31663 : Forces 13 101 9 [1,3,5,0,0,0,6,0,7,0,0,2] [] Required := by
  refine advance 0 3 ?_ step67046
  decide +kernel

theorem step14312 : Forces 13 101 8 [1,3,5,0,0,0,6,0,7,0,0,2] [] Required := by
  refine advance 1 3 ?_ step31663
  decide +kernel

theorem step122711 : Forces 13 101 11 [1,3,5,0,0,0,6,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step122712 : Forces 13 101 11 [1,3,5,10,0,0,6,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step122713 : Forces 13 101 11 [1,3,5,0,10,0,6,0,0,7,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8caa4a0e44731458a41852082902),(416,p 0x64c5a8aaa4a0e44731458a41842082102),(834,p 0x64c5a8aa6420e3c731458841842082102),(2500,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step122714 : Forces 13 101 11 [1,3,5,0,0,10,6,0,0,7,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d455321071e58841842082102),(1111,p 0x3262d455321071a48841842082102),(1111,p 0x5ad64c8420294a),(2223,p 0x4c8420294a)] ?_
  decide +kernel

theorem step122715 : Forces 13 101 11 [1,3,5,0,0,0,6,10,0,7,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x64c5a8a94940949c89e58841842082102),(714,p 0x3262d45494a079a48841842082102),(714,p 0x62d625291a294a)] ?_
  decide +kernel

theorem step122716 : Forces 13 101 11 [1,3,5,0,0,0,6,0,10,7,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5a862d254941c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step122717 : Forces 13 101 11 [1,3,5,0,0,0,6,0,0,7,10,2] [] Required := by
  refine priced 10002 [(1429,p 0x1544841c79a58841842082102),(2857,p 0x1544841c7962108)] ?_
  decide +kernel

theorem step67047 : Forces 13 101 10 [1,3,5,0,0,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step122711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122712⟩, step122713⟩, step122714⟩, True.intro⟩, step122715⟩, step122716⟩, True.intro⟩, step122717⟩, True.intro⟩
  decide +kernel

theorem step31664 : Forces 13 101 9 [1,3,5,0,0,0,6,0,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step67047
  decide +kernel

theorem step14313 : Forces 13 101 8 [1,3,5,0,0,0,6,0,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step31664
  decide +kernel

theorem step14314 : Forces 13 101 8 [1,3,5,0,0,0,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step6772 : Forces 13 101 7 [1,3,5,0,0,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step14307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14308⟩, step14309⟩, step14310⟩, True.intro⟩, step14311⟩, step14312⟩, step14313⟩, step14314⟩, True.intro⟩
  decide +kernel

end Pure13L101
