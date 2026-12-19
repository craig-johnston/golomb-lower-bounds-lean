import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23481 : Forces 13 101 9 [1,2,7,0,0,5,0,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step23482 : Forces 13 101 9 [1,2,7,8,0,5,0,6,0,0,0,4] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step23483 : Forces 13 101 9 [1,2,7,0,8,5,0,6,0,0,0,4] [] Required := by
  refine priced 9999 [(769,p 0x65964c4a0a92730839478c41862083102),(1539,p 0x195494a439ce),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step23484 : Forces 13 101 9 [1,2,7,0,0,5,8,6,0,0,0,4] [] Required := by
  refine priced 9996 [(175,p 0x65964c4a05a4e29262688e41872083902),(1053,p 0x32caa525025271e58841842082102),(877,p 0x1965325281a2908)] ?_
  decide +kernel

theorem step23485 : Forces 13 101 9 [1,2,7,0,0,5,0,6,8,0,0,4] [] Required := by
  refine priced 9998 [(476,p 0x659314918a41528e62678c41862083102),(476,p 0x6592d4914a41320e61a58841842082102),(1429,p 0x3252941ce7162108),(476,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step23486 : Forces 13 101 9 [1,2,7,0,0,5,0,6,0,8,0,4] [] Required := by
  refine priced 10002 [(351,p 0x64c5a8c98941524e62268c41862083102),(702,p 0x64c5a8a94941120e61e58841842082102),(438,p 0x64c5a8a94941120e61a48841842082102),(527,p 0x64b5a8a9294111ce61a2108),(1052,p 0xb5ac294a)] ?_
  decide +kernel

theorem step23487 : Forces 13 101 9 [1,2,7,0,0,5,0,6,0,0,8,4] [] Required := by
  refine priced 10002 [(1429,p 0x32a92941120e61a58841842082102),(1428,p 0x2e992940f1ce61a2108),(1429,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step10798 : Forces 13 101 8 [1,2,7,0,0,5,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23482⟩, step23483⟩, True.intro⟩, step23484⟩, True.intro⟩, step23485⟩, step23486⟩, step23487⟩, True.intro⟩
  decide +kernel

theorem step23488 : Forces 13 101 9 [1,2,0,7,0,5,0,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23489 : Forces 13 101 9 [1,2,8,7,0,5,0,6,0,0,0,4] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step23490 : Forces 13 101 9 [1,2,0,7,8,5,0,6,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step23491 : Forces 13 101 9 [1,2,0,7,0,5,8,6,0,0,0,4] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(834,p 0x32caa525025271e314824418820c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step23492 : Forces 13 101 9 [1,2,0,7,0,5,0,6,8,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step52500 : Forces 13 101 10 [1,2,0,7,0,5,0,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52501 : Forces 13 101 10 [1,2,9,7,0,5,0,6,0,8,0,4] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step52502 : Forces 13 101 10 [1,2,0,7,9,5,0,6,0,8,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52503 : Forces 13 101 10 [1,2,0,7,0,5,9,6,0,8,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step52504 : Forces 13 101 10 [1,2,0,7,0,5,0,6,9,8,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step103479 : Forces 13 101 11 [1,2,0,7,0,5,0,6,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103480 : Forces 13 101 11 [1,2,10,7,0,5,0,6,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103481 : Forces 13 101 11 [1,2,0,7,10,5,0,6,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step103482 : Forces 13 101 11 [1,2,0,7,0,5,10,6,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step103483 : Forces 13 101 11 [1,2,0,7,0,5,0,6,10,8,9,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52505 : Forces 13 101 10 [1,2,0,7,0,5,0,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step103479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103480⟩, True.intro⟩, step103481⟩, True.intro⟩, step103482⟩, True.intro⟩, step103483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23493 : Forces 13 101 9 [1,2,0,7,0,5,0,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step52500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52501⟩, True.intro⟩, step52502⟩, True.intro⟩, step52503⟩, True.intro⟩, step52504⟩, True.intro⟩, step52505⟩, True.intro⟩
  decide +kernel

theorem step52506 : Forces 13 101 10 [1,2,0,7,0,5,0,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52507 : Forces 13 101 10 [1,2,9,7,0,5,0,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52508 : Forces 13 101 10 [1,2,0,7,9,5,0,6,0,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step103484 : Forces 13 101 11 [1,2,0,7,0,5,9,6,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step103485 : Forces 13 101 11 [1,2,10,7,0,5,9,6,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103486 : Forces 13 101 11 [1,2,0,7,10,5,9,6,0,0,8,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step103487 : Forces 13 101 11 [1,2,0,7,0,5,9,6,10,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step169262 : Forces 13 101 12 [1,2,0,7,0,5,9,6,0,10,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step169263 : Forces 13 101 12 [1,2,11,7,0,5,9,6,0,10,8,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step169264 : Forces 13 101 12 [1,2,0,7,11,5,9,6,0,10,8,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step169265 : Forces 13 101 12 [1,2,0,7,0,5,9,6,11,10,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step103488 : Forces 13 101 11 [1,2,0,7,0,5,9,6,0,10,8,4] [] Required := by
  refine splitGap ?_ step169262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169263⟩, True.intro⟩, step169264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52509 : Forces 13 101 10 [1,2,0,7,0,5,9,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step103484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103485⟩, True.intro⟩, step103486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103487⟩, step103488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103489 : Forces 13 101 11 [1,2,0,7,0,5,0,6,9,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103490 : Forces 13 101 11 [1,2,10,7,0,5,0,6,9,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103491 : Forces 13 101 11 [1,2,0,7,10,5,0,6,9,0,8,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step103492 : Forces 13 101 11 [1,2,0,7,0,5,10,6,9,0,8,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step103493 : Forces 13 101 11 [1,2,0,7,0,5,0,6,9,10,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52510 : Forces 13 101 10 [1,2,0,7,0,5,0,6,9,0,8,4] [] Required := by
  refine splitGap ?_ step103489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103490⟩, True.intro⟩, step103491⟩, True.intro⟩, step103492⟩, True.intro⟩, True.intro⟩, step103493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103494 : Forces 13 101 11 [1,2,0,7,0,5,0,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103495 : Forces 13 101 11 [1,2,10,7,0,5,0,6,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103496 : Forces 13 101 11 [1,2,0,7,10,5,0,6,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step103497 : Forces 13 101 11 [1,2,0,7,0,5,10,6,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step103498 : Forces 13 101 11 [1,2,0,7,0,5,0,6,10,9,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52511 : Forces 13 101 10 [1,2,0,7,0,5,0,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step103494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103495⟩, True.intro⟩, step103496⟩, True.intro⟩, step103497⟩, True.intro⟩, step103498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23494 : Forces 13 101 9 [1,2,0,7,0,5,0,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step52506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52507⟩, True.intro⟩, step52508⟩, True.intro⟩, step52509⟩, True.intro⟩, step52510⟩, step52511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10799 : Forces 13 101 8 [1,2,0,7,0,5,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23489⟩, True.intro⟩, step23490⟩, True.intro⟩, step23491⟩, True.intro⟩, step23492⟩, step23493⟩, step23494⟩, True.intro⟩
  decide +kernel

theorem step23495 : Forces 13 101 9 [1,2,0,0,7,5,0,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23496 : Forces 13 101 9 [1,2,8,0,7,5,0,6,0,0,0,4] [] Required := by
  refine priced 9999 [(769,p 0x65964c4a0a92730839478c41862083102),(1539,p 0x195494a439ce),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step23497 : Forces 13 101 9 [1,2,0,8,7,5,0,6,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step23498 : Forces 13 101 9 [1,2,0,0,7,5,8,6,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23499 : Forces 13 101 9 [1,2,0,0,7,5,0,6,8,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step52512 : Forces 13 101 10 [1,2,0,0,7,5,0,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52513 : Forces 13 101 10 [1,2,9,0,7,5,0,6,0,8,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52514 : Forces 13 101 10 [1,2,0,9,7,5,0,6,0,8,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52515 : Forces 13 101 10 [1,2,0,0,7,5,9,6,0,8,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52516 : Forces 13 101 10 [1,2,0,0,7,5,0,6,9,8,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step103499 : Forces 13 101 11 [1,2,0,0,7,5,0,6,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103500 : Forces 13 101 11 [1,2,10,0,7,5,0,6,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103501 : Forces 13 101 11 [1,2,0,10,7,5,0,6,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step103502 : Forces 13 101 11 [1,2,0,0,7,5,10,6,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step169266 : Forces 13 101 12 [1,2,0,0,7,5,0,6,10,8,9,4] [11] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step169267 : Forces 13 101 12 [1,2,11,0,7,5,0,6,10,8,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step169268 : Forces 13 101 12 [1,2,0,11,7,5,0,6,10,8,9,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step169269 : Forces 13 101 12 [1,2,0,0,7,5,11,6,10,8,9,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103503 : Forces 13 101 11 [1,2,0,0,7,5,0,6,10,8,9,4] [] Required := by
  refine splitGap ?_ step169266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169267⟩, step169268⟩, True.intro⟩, True.intro⟩, step169269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52517 : Forces 13 101 10 [1,2,0,0,7,5,0,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step103499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103500⟩, step103501⟩, True.intro⟩, True.intro⟩, step103502⟩, True.intro⟩, step103503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23500 : Forces 13 101 9 [1,2,0,0,7,5,0,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step52512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52513⟩, step52514⟩, True.intro⟩, True.intro⟩, step52515⟩, True.intro⟩, step52516⟩, True.intro⟩, step52517⟩, True.intro⟩
  decide +kernel

theorem step23501 : Forces 13 101 9 [1,2,0,0,7,5,0,6,0,0,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10800 : Forces 13 101 8 [1,2,0,0,7,5,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23496⟩, step23497⟩, True.intro⟩, True.intro⟩, step23498⟩, True.intro⟩, step23499⟩, step23500⟩, step23501⟩, True.intro⟩
  decide +kernel

theorem step23502 : Forces 13 101 9 [1,2,0,0,0,5,7,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step23503 : Forces 13 101 9 [1,2,8,0,0,5,7,6,0,0,0,4] [] Required := by
  refine priced 9996 [(175,p 0x65964c4a05a4e29262688e41872083902),(1053,p 0x32caa525025271e58841842082102),(877,p 0x1965325281a2908)] ?_
  decide +kernel

theorem step23504 : Forces 13 101 9 [1,2,0,8,0,5,7,6,0,0,0,4] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(834,p 0x32caa525025271e314824418820c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step23505 : Forces 13 101 9 [1,2,0,0,8,5,7,6,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step23506 : Forces 13 101 9 [1,2,0,0,0,5,7,6,8,0,0,4] [] Required := by
  refine priced 10002 [(250,p 0x659314918a40b51c528c4d13c618830c2),(438,p 0x659314916a40a51c528c4cd24418820c2),(187,p 0xcb262923cd24418820c2),(500,p 0xcae52923cb24418820c2)] ?_
  decide +kernel

theorem step52518 : Forces 13 101 10 [1,2,0,0,0,5,7,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step52519 : Forces 13 101 10 [1,2,9,0,0,5,7,6,0,8,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step52520 : Forces 13 101 10 [1,2,0,9,0,5,7,6,0,8,0,4] [] Required := by
  refine priced 10002 [(833,p 0x3262d45ca4a04a4e252622394824418820c2),(834,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step52521 : Forces 13 101 10 [1,2,0,0,9,5,7,6,0,8,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52522 : Forces 13 101 10 [1,2,0,0,0,5,7,6,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step52523 : Forces 13 101 10 [1,2,0,0,0,5,7,6,0,8,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23507 : Forces 13 101 9 [1,2,0,0,0,5,7,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step52518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52519⟩, step52520⟩, step52521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52522⟩, True.intro⟩, step52523⟩, True.intro⟩
  decide +kernel

theorem step23508 : Forces 13 101 9 [1,2,0,0,0,5,7,6,0,0,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step10801 : Forces 13 101 8 [1,2,0,0,0,5,7,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23503⟩, step23504⟩, step23505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23506⟩, step23507⟩, step23508⟩, True.intro⟩
  decide +kernel

theorem step23509 : Forces 13 101 9 [1,2,0,0,0,5,0,6,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23510 : Forces 13 101 9 [1,2,8,0,0,5,0,6,7,0,0,4] [] Required := by
  refine priced 9998 [(476,p 0x659314918a41528e62678c41862083102),(476,p 0x6592d4914a41320e61a58841842082102),(1429,p 0x3252941ce7162108),(476,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step23511 : Forces 13 101 9 [1,2,0,8,0,5,0,6,7,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23512 : Forces 13 101 9 [1,2,0,0,8,5,0,6,7,0,0,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step23513 : Forces 13 101 9 [1,2,0,0,0,5,8,6,7,0,0,4] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step23514 : Forces 13 101 9 [1,2,0,0,0,5,0,6,7,8,0,4] [] Required := by
  refine priced 80 [(3,p 0x64c5a862d231682a49cc44d34618830c2),(2,p 0x64c5a862d231682a49cc44d2c418820c2),(5,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step52524 : Forces 13 101 10 [1,2,0,0,0,5,0,6,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52525 : Forces 13 101 10 [1,2,9,0,0,5,0,6,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step103504 : Forces 13 101 11 [1,2,0,9,0,5,0,6,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103505 : Forces 13 101 11 [1,2,10,9,0,5,0,6,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103506 : Forces 13 101 11 [1,2,0,9,10,5,0,6,7,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step103507 : Forces 13 101 11 [1,2,0,9,0,5,10,6,7,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step103508 : Forces 13 101 11 [1,2,0,9,0,5,0,6,7,10,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52526 : Forces 13 101 10 [1,2,0,9,0,5,0,6,7,0,8,4] [] Required := by
  refine splitGap ?_ step103504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103505⟩, True.intro⟩, step103506⟩, True.intro⟩, step103507⟩, True.intro⟩, True.intro⟩, step103508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103509 : Forces 13 101 11 [1,2,0,0,9,5,0,6,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step103510 : Forces 13 101 11 [1,2,10,0,9,5,0,6,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103511 : Forces 13 101 11 [1,2,0,10,9,5,0,6,7,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step103512 : Forces 13 101 11 [1,2,0,0,9,5,10,6,7,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step103513 : Forces 13 101 11 [1,2,0,0,9,5,0,6,7,10,8,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step52527 : Forces 13 101 10 [1,2,0,0,9,5,0,6,7,0,8,4] [] Required := by
  refine splitGap ?_ step103509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103510⟩, step103511⟩, True.intro⟩, True.intro⟩, step103512⟩, True.intro⟩, True.intro⟩, step103513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52528 : Forces 13 101 10 [1,2,0,0,0,5,9,6,7,0,8,4] [] Required := by
  refine priced 10002 [(833,p 0xc98a48a520528e44d24418820c2),(834,p 0x32529244d24418820c2)] ?_
  decide +kernel

theorem step52529 : Forces 13 101 10 [1,2,0,0,0,5,0,6,7,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23515 : Forces 13 101 9 [1,2,0,0,0,5,0,6,7,0,8,4] [] Required := by
  refine splitGap ?_ step52524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52525⟩, step52526⟩, step52527⟩, True.intro⟩, step52528⟩, True.intro⟩, True.intro⟩, step52529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10802 : Forces 13 101 8 [1,2,0,0,0,5,0,6,7,0,0,4] [] Required := by
  refine splitGap ?_ step23509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23510⟩, step23511⟩, step23512⟩, True.intro⟩, step23513⟩, True.intro⟩, True.intro⟩, step23514⟩, step23515⟩, True.intro⟩
  decide +kernel

end Pure13L101
