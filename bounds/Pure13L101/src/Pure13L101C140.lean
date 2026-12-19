import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10893 : Forces 13 101 8 [1,2,0,0,6,0,0,5,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step10894 : Forces 13 101 8 [1,2,7,0,6,0,0,5,0,0,0,4] [] Required := by
  refine priced 10000 [(260,p 0xcb2c9894154c831468a41852082902),(454,p 0xcb2c96941344831468a41852082902),(325,p 0xcb2b94941344831468a41852082902),(649,p 0x32a9294913463142108),(260,p 0x195494a479a318a),(649,p 0x65525291e318c)] ?_
  decide +kernel

theorem step10895 : Forces 13 101 8 [1,2,0,7,6,0,0,5,0,0,0,4] [] Required := by
  refine priced 10002 [(175,p 0xcb2c9894174c8314418834618830c2),(176,p 0xcb2c9894154c8314418834618830c2),(409,p 0xcb2c98941544831441882c518828c2),(176,p 0xcb2c96941544831441882c518828c2),(58,p 0xcb2b94941134631431882c518828c2)] ?_
  decide +kernel

theorem step23936 : Forces 13 101 9 [1,2,0,0,6,7,0,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23937 : Forces 13 101 9 [1,2,8,0,6,7,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(769,p 0x65964c4a0a92730839478c41862083102),(1539,p 0x195494a439ce),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step23938 : Forces 13 101 9 [1,2,0,8,6,7,0,5,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step23939 : Forces 13 101 9 [1,2,0,0,6,7,8,5,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step23940 : Forces 13 101 9 [1,2,0,0,6,7,0,5,8,0,0,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step53568 : Forces 13 101 10 [1,2,0,0,6,7,0,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step53569 : Forces 13 101 10 [1,2,9,0,6,7,0,5,0,8,0,4] [] Required := by
  refine priced 9999 [(769,p 0x3262d464c4a0a92730839478c41862083102),(1539,p 0x18b5894a439ce),(769,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step53570 : Forces 13 101 10 [1,2,0,9,6,7,0,5,0,8,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step53571 : Forces 13 101 10 [1,2,0,0,6,7,9,5,0,8,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53572 : Forces 13 101 10 [1,2,0,0,6,7,0,5,9,8,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step53573 : Forces 13 101 10 [1,2,0,0,6,7,0,5,0,8,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step23941 : Forces 13 101 9 [1,2,0,0,6,7,0,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step53568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53569⟩, step53570⟩, True.intro⟩, True.intro⟩, step53571⟩, True.intro⟩, step53572⟩, True.intro⟩, step53573⟩, True.intro⟩
  decide +kernel

theorem step53574 : Forces 13 101 10 [1,2,0,0,6,7,0,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step53575 : Forces 13 101 10 [1,2,9,0,6,7,0,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53576 : Forces 13 101 10 [1,2,0,9,6,7,0,5,0,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step53577 : Forces 13 101 10 [1,2,0,0,6,7,9,5,0,0,8,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step53578 : Forces 13 101 10 [1,2,0,0,6,7,0,5,9,0,8,4] [] Required := by
  refine priced 10000 [(333,p 0x19314918a41524e612728d34618830c2),(667,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step104538 : Forces 13 101 11 [1,2,0,0,6,7,0,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104539 : Forces 13 101 11 [1,2,10,0,6,7,0,5,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104540 : Forces 13 101 11 [1,2,0,10,6,7,0,5,0,9,8,4] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step104541 : Forces 13 101 11 [1,2,0,0,6,7,10,5,0,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step104542 : Forces 13 101 11 [1,2,0,0,6,7,0,5,10,9,8,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step53579 : Forces 13 101 10 [1,2,0,0,6,7,0,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step104538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104539⟩, step104540⟩, True.intro⟩, True.intro⟩, step104541⟩, True.intro⟩, step104542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23942 : Forces 13 101 9 [1,2,0,0,6,7,0,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step53574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53575⟩, step53576⟩, True.intro⟩, True.intro⟩, step53577⟩, True.intro⟩, step53578⟩, step53579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10896 : Forces 13 101 8 [1,2,0,0,6,7,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step23936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23937⟩, step23938⟩, True.intro⟩, True.intro⟩, step23939⟩, True.intro⟩, step23940⟩, step23941⟩, step23942⟩, True.intro⟩
  decide +kernel

theorem step23943 : Forces 13 101 9 [1,2,0,0,6,0,7,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step23944 : Forces 13 101 9 [1,2,8,0,6,0,7,5,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x6595ca4a04a4e44831468a41852082902),(1,p 0x195494a4318c),(1,p 0x175494a4318c),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step23945 : Forces 13 101 9 [1,2,0,8,6,0,7,5,0,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step23946 : Forces 13 101 9 [1,2,0,0,6,8,7,5,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23947 : Forces 13 101 9 [1,2,0,0,6,0,7,5,8,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step53580 : Forces 13 101 10 [1,2,0,0,6,0,7,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53581 : Forces 13 101 10 [1,2,9,0,6,0,7,5,0,8,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step53582 : Forces 13 101 10 [1,2,0,9,6,0,7,5,0,8,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53583 : Forces 13 101 10 [1,2,0,0,6,9,7,5,0,8,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53584 : Forces 13 101 10 [1,2,0,0,6,0,7,5,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step104543 : Forces 13 101 11 [1,2,0,0,6,0,7,5,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104544 : Forces 13 101 11 [1,2,10,0,6,0,7,5,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104545 : Forces 13 101 11 [1,2,0,10,6,0,7,5,0,8,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step104546 : Forces 13 101 11 [1,2,0,0,6,10,7,5,0,8,9,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step104547 : Forces 13 101 11 [1,2,0,0,6,0,7,5,10,8,9,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step53585 : Forces 13 101 10 [1,2,0,0,6,0,7,5,0,8,9,4] [] Required := by
  refine splitGap ?_ step104543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104544⟩, step104545⟩, True.intro⟩, step104546⟩, True.intro⟩, True.intro⟩, step104547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23948 : Forces 13 101 9 [1,2,0,0,6,0,7,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step53580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53581⟩, step53582⟩, True.intro⟩, step53583⟩, True.intro⟩, True.intro⟩, step53584⟩, True.intro⟩, step53585⟩, True.intro⟩
  decide +kernel

theorem step23949 : Forces 13 101 9 [1,2,0,0,6,0,7,5,0,0,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step10897 : Forces 13 101 8 [1,2,0,0,6,0,7,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step23943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23944⟩, step23945⟩, True.intro⟩, step23946⟩, True.intro⟩, True.intro⟩, step23947⟩, step23948⟩, step23949⟩, True.intro⟩
  decide +kernel

theorem step10898 : Forces 13 101 8 [1,2,0,0,6,0,0,5,7,0,0,4] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step23950 : Forces 13 101 9 [1,2,0,0,6,0,0,5,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step23951 : Forces 13 101 9 [1,2,8,0,6,0,0,5,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c96941544831468a41852082902),(1,p 0x2d6b1e318c),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23952 : Forces 13 101 9 [1,2,0,8,6,0,0,5,0,7,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step53586 : Forces 13 101 10 [1,2,0,0,6,8,0,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104548 : Forces 13 101 11 [1,2,9,0,6,8,0,5,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step104549 : Forces 13 101 11 [1,2,9,10,6,8,0,5,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step104550 : Forces 13 101 11 [1,2,9,0,6,8,10,5,0,7,0,4] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94940a49c68a41852082902),(1539,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step104551 : Forces 13 101 11 [1,2,9,0,6,8,0,5,10,7,0,4] [] Required := by
  refine priced 16 [(1,p 0x19316a18b48c5a0a92730839468c41862083102),(2,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step104552 : Forces 13 101 11 [1,2,9,0,6,8,0,5,0,7,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step53587 : Forces 13 101 10 [1,2,9,0,6,8,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step104548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104549⟩, True.intro⟩, True.intro⟩, step104550⟩, True.intro⟩, step104551⟩, True.intro⟩, step104552⟩, True.intro⟩
  decide +kernel

theorem step53588 : Forces 13 101 10 [1,2,0,9,6,8,0,5,0,7,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step53589 : Forces 13 101 10 [1,2,0,0,6,8,9,5,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step53590 : Forces 13 101 10 [1,2,0,0,6,8,0,5,9,7,0,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step104553 : Forces 13 101 11 [1,2,0,0,6,8,0,5,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104554 : Forces 13 101 11 [1,2,10,0,6,8,0,5,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104555 : Forces 13 101 11 [1,2,0,10,6,8,0,5,0,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step170198 : Forces 13 101 12 [1,2,0,0,6,8,10,5,0,7,9,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step170199 : Forces 13 101 12 [1,2,11,0,6,8,10,5,0,7,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step170200 : Forces 13 101 12 [1,2,0,11,6,8,10,5,0,7,9,4] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step170201 : Forces 13 101 12 [1,2,0,0,6,8,10,5,11,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step104556 : Forces 13 101 11 [1,2,0,0,6,8,10,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step170198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170199⟩, step170200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104557 : Forces 13 101 11 [1,2,0,0,6,8,0,5,10,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step53591 : Forces 13 101 10 [1,2,0,0,6,8,0,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step104553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104554⟩, step104555⟩, True.intro⟩, True.intro⟩, step104556⟩, True.intro⟩, step104557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23953 : Forces 13 101 9 [1,2,0,0,6,8,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53587⟩, step53588⟩, True.intro⟩, True.intro⟩, step53589⟩, True.intro⟩, step53590⟩, True.intro⟩, step53591⟩, True.intro⟩
  decide +kernel

theorem step53592 : Forces 13 101 10 [1,2,0,0,6,0,8,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53593 : Forces 13 101 10 [1,2,9,0,6,0,8,5,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x18b5894a4318c),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53594 : Forces 13 101 10 [1,2,0,9,6,0,8,5,0,7,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53595 : Forces 13 101 10 [1,2,0,0,6,9,8,5,0,7,0,4] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a05a4e29261292913c618830c2),(527,p 0x64c5a8a92940b1c318818c2),(526,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53596 : Forces 13 101 10 [1,2,0,0,6,0,8,5,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step53597 : Forces 13 101 10 [1,2,0,0,6,0,8,5,0,7,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23954 : Forces 13 101 9 [1,2,0,0,6,0,8,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53593⟩, step53594⟩, True.intro⟩, step53595⟩, True.intro⟩, True.intro⟩, step53596⟩, True.intro⟩, step53597⟩, True.intro⟩
  decide +kernel

theorem step23955 : Forces 13 101 9 [1,2,0,0,6,0,0,5,8,7,0,4] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step53598 : Forces 13 101 10 [1,2,0,0,6,0,0,5,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step53599 : Forces 13 101 10 [1,2,9,0,6,0,0,5,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53600 : Forces 13 101 10 [1,2,0,9,6,0,0,5,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step53601 : Forces 13 101 10 [1,2,0,0,6,9,0,5,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step104558 : Forces 13 101 11 [1,2,0,0,6,0,9,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104559 : Forces 13 101 11 [1,2,10,0,6,0,9,5,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170202 : Forces 13 101 12 [1,2,0,10,6,0,9,5,0,7,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170203 : Forces 13 101 12 [1,2,11,10,6,0,9,5,0,7,8,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step350789 : Forces 13 101 14 [1,2,0,10,6,11,9,5,0,7,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350790 : Forces 13 101 14 [1,2,13,10,6,11,9,5,0,7,8,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350791 : Forces 13 101 14 [1,2,0,10,6,11,9,5,13,7,8,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step257853 : Forces 13 101 13 [1,2,0,10,6,11,9,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step350789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170204 : Forces 13 101 12 [1,2,0,10,6,11,9,5,0,7,8,4] [] Required := by
  refine advance 10 12 ?_ step257853
  decide +kernel

theorem step170205 : Forces 13 101 12 [1,2,0,10,6,0,9,5,11,7,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step104560 : Forces 13 101 11 [1,2,0,10,6,0,9,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step170202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170203⟩, True.intro⟩, True.intro⟩, step170204⟩, True.intro⟩, True.intro⟩, step170205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104561 : Forces 13 101 11 [1,2,0,0,6,10,9,5,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step104562 : Forces 13 101 11 [1,2,0,0,6,0,9,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53602 : Forces 13 101 10 [1,2,0,0,6,0,9,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step104558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104559⟩, step104560⟩, True.intro⟩, step104561⟩, True.intro⟩, True.intro⟩, step104562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53603 : Forces 13 101 10 [1,2,0,0,6,0,0,5,9,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step23956 : Forces 13 101 9 [1,2,0,0,6,0,0,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step53598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53599⟩, step53600⟩, True.intro⟩, step53601⟩, step53602⟩, True.intro⟩, step53603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10899 : Forces 13 101 8 [1,2,0,0,6,0,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step23950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23951⟩, step23952⟩, True.intro⟩, step23953⟩, step23954⟩, True.intro⟩, step23955⟩, True.intro⟩, step23956⟩, True.intro⟩
  decide +kernel

theorem step23957 : Forces 13 101 9 [1,2,0,0,6,0,0,5,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step23958 : Forces 13 101 9 [1,2,8,0,6,0,0,5,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step53604 : Forces 13 101 10 [1,2,0,8,6,0,0,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step53605 : Forces 13 101 10 [1,2,9,8,6,0,0,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53606 : Forces 13 101 10 [1,2,0,8,6,9,0,5,0,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step53607 : Forces 13 101 10 [1,2,0,8,6,0,9,5,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step53608 : Forces 13 101 10 [1,2,0,8,6,0,0,5,9,0,7,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step104563 : Forces 13 101 11 [1,2,0,8,6,0,0,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step104564 : Forces 13 101 11 [1,2,10,8,6,0,0,5,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step104565 : Forces 13 101 11 [1,2,0,8,6,10,0,5,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step257854 : Forces 13 101 13 [1,2,0,8,6,0,10,5,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257855 : Forces 13 101 13 [1,2,12,8,6,0,10,5,0,9,7,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step350792 : Forces 13 101 14 [1,2,0,8,6,12,10,5,0,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350793 : Forces 13 101 14 [1,2,13,8,6,12,10,5,0,9,7,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step350794 : Forces 13 101 14 [1,2,0,8,6,12,10,5,13,9,7,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step257856 : Forces 13 101 13 [1,2,0,8,6,12,10,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step350792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257857 : Forces 13 101 13 [1,2,0,8,6,0,10,5,12,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step170206 : Forces 13 101 12 [1,2,0,8,6,0,10,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step257854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257855⟩, True.intro⟩, True.intro⟩, step257856⟩, True.intro⟩, True.intro⟩, step257857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104566 : Forces 13 101 11 [1,2,0,8,6,0,10,5,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step170206
  decide +kernel

theorem step104567 : Forces 13 101 11 [1,2,0,8,6,0,0,5,10,9,7,4] [] Required := by
  refine priced 9999 [(833,p 0x1544831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x79a318a)] ?_
  decide +kernel

theorem step53609 : Forces 13 101 10 [1,2,0,8,6,0,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step104563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104564⟩, True.intro⟩, True.intro⟩, step104565⟩, step104566⟩, True.intro⟩, step104567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23959 : Forces 13 101 9 [1,2,0,8,6,0,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step53604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53605⟩, True.intro⟩, True.intro⟩, step53606⟩, step53607⟩, True.intro⟩, step53608⟩, step53609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53610 : Forces 13 101 10 [1,2,0,0,6,8,0,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step53611 : Forces 13 101 10 [1,2,9,0,6,8,0,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53612 : Forces 13 101 10 [1,2,0,9,6,8,0,5,0,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step53613 : Forces 13 101 10 [1,2,0,0,6,8,9,5,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step53614 : Forces 13 101 10 [1,2,0,0,6,8,0,5,9,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step104568 : Forces 13 101 11 [1,2,0,0,6,8,0,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104569 : Forces 13 101 11 [1,2,10,0,6,8,0,5,0,9,7,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step104570 : Forces 13 101 11 [1,2,0,10,6,8,0,5,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step257858 : Forces 13 101 13 [1,2,0,0,6,8,10,5,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step257859 : Forces 13 101 13 [1,2,12,0,6,8,10,5,0,9,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step257860 : Forces 13 101 13 [1,2,0,12,6,8,10,5,0,9,7,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step257861 : Forces 13 101 13 [1,2,0,0,6,8,10,5,12,9,7,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step170207 : Forces 13 101 12 [1,2,0,0,6,8,10,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step257858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257859⟩, step257860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104571 : Forces 13 101 11 [1,2,0,0,6,8,10,5,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step170207
  decide +kernel

theorem step104572 : Forces 13 101 11 [1,2,0,0,6,8,0,5,10,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step53615 : Forces 13 101 10 [1,2,0,0,6,8,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step104568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104569⟩, step104570⟩, True.intro⟩, True.intro⟩, step104571⟩, True.intro⟩, step104572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23960 : Forces 13 101 9 [1,2,0,0,6,8,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step53610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53611⟩, step53612⟩, True.intro⟩, True.intro⟩, step53613⟩, True.intro⟩, step53614⟩, step53615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53616 : Forces 13 101 10 [1,2,0,0,6,0,8,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53617 : Forces 13 101 10 [1,2,9,0,6,0,8,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104573 : Forces 13 101 11 [1,2,0,9,6,0,8,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104574 : Forces 13 101 11 [1,2,10,9,6,0,8,5,0,0,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104575 : Forces 13 101 11 [1,2,0,9,6,10,8,5,0,0,7,4] [] Required := by
  refine priced 9999 [(417,p 0x659312816938a4984a4a3c718838c2),(416,p 0x32c96940a49c4a4c2c518828c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step104576 : Forces 13 101 11 [1,2,0,9,6,0,8,5,10,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step257862 : Forces 13 101 13 [1,2,0,9,6,0,8,5,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257863 : Forces 13 101 13 [1,2,12,9,6,0,8,5,0,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step404764 : Forces 13 101 15 [1,2,0,9,6,12,8,5,0,10,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404765 : Forces 13 101 15 [1,2,14,9,6,12,8,5,0,10,7,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step404766 : Forces 13 101 15 [1,2,0,9,6,12,8,5,14,10,7,4] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step350795 : Forces 13 101 14 [1,2,0,9,6,12,8,5,0,10,7,4] [] Required := by
  refine splitGap ?_ step404764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257864 : Forces 13 101 13 [1,2,0,9,6,12,8,5,0,10,7,4] [] Required := by
  refine advance 6 8 ?_ step350795
  decide +kernel

theorem step257865 : Forces 13 101 13 [1,2,0,9,6,0,8,5,12,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170208 : Forces 13 101 12 [1,2,0,9,6,0,8,5,0,10,7,4] [] Required := by
  refine splitGap ?_ step257862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257863⟩, True.intro⟩, True.intro⟩, step257864⟩, True.intro⟩, True.intro⟩, step257865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104577 : Forces 13 101 11 [1,2,0,9,6,0,8,5,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step170208
  decide +kernel

theorem step53618 : Forces 13 101 10 [1,2,0,9,6,0,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step104573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104574⟩, True.intro⟩, True.intro⟩, step104575⟩, True.intro⟩, True.intro⟩, step104576⟩, step104577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104578 : Forces 13 101 11 [1,2,0,0,6,9,8,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step104579 : Forces 13 101 11 [1,2,10,0,6,9,8,5,0,0,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104580 : Forces 13 101 11 [1,2,0,10,6,9,8,5,0,0,7,4] [] Required := by
  refine priced 9999 [(417,p 0x659312816938a4984a4a3c718838c2),(416,p 0x32c96940a49c4a4c2c518828c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step104581 : Forces 13 101 11 [1,2,0,0,6,9,8,5,10,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step104582 : Forces 13 101 11 [1,2,0,0,6,9,8,5,0,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step53619 : Forces 13 101 10 [1,2,0,0,6,9,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step104578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104579⟩, step104580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104581⟩, step104582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53620 : Forces 13 101 10 [1,2,0,0,6,0,8,5,9,0,7,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step104583 : Forces 13 101 11 [1,2,0,0,6,0,8,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104584 : Forces 13 101 11 [1,2,10,0,6,0,8,5,0,9,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104585 : Forces 13 101 11 [1,2,0,10,6,0,8,5,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step104586 : Forces 13 101 11 [1,2,0,0,6,10,8,5,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step104587 : Forces 13 101 11 [1,2,0,0,6,0,8,5,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step53621 : Forces 13 101 10 [1,2,0,0,6,0,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step104583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104584⟩, step104585⟩, True.intro⟩, step104586⟩, True.intro⟩, True.intro⟩, step104587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23961 : Forces 13 101 9 [1,2,0,0,6,0,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step53616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53617⟩, step53618⟩, True.intro⟩, step53619⟩, True.intro⟩, True.intro⟩, step53620⟩, step53621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23962 : Forces 13 101 9 [1,2,0,0,6,0,0,5,8,0,7,4] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step53622 : Forces 13 101 10 [1,2,0,0,6,0,0,5,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step53623 : Forces 13 101 10 [1,2,9,0,6,0,0,5,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53624 : Forces 13 101 10 [1,2,0,9,6,0,0,5,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step53625 : Forces 13 101 10 [1,2,0,0,6,9,0,5,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step104588 : Forces 13 101 11 [1,2,0,0,6,0,9,5,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104589 : Forces 13 101 11 [1,2,10,0,6,0,9,5,0,8,7,4] [] Required := by
  refine priced 11 [(1,p 0x64b4a0524e44831468a41852082902),(2,p 0x4a523463142108)] ?_
  decide +kernel

theorem step257866 : Forces 13 101 13 [1,2,0,10,6,0,9,5,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257867 : Forces 13 101 13 [1,2,12,10,6,0,9,5,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step350796 : Forces 13 101 14 [1,2,0,10,6,12,9,5,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350797 : Forces 13 101 14 [1,2,13,10,6,12,9,5,0,8,7,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350798 : Forces 13 101 14 [1,2,0,10,6,12,9,5,13,8,7,4] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step257868 : Forces 13 101 13 [1,2,0,10,6,12,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step350796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257869 : Forces 13 101 13 [1,2,0,10,6,0,9,5,12,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step170209 : Forces 13 101 12 [1,2,0,10,6,0,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step257866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257867⟩, True.intro⟩, True.intro⟩, step257868⟩, True.intro⟩, True.intro⟩, step257869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104590 : Forces 13 101 11 [1,2,0,10,6,0,9,5,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step170209
  decide +kernel

theorem step104591 : Forces 13 101 11 [1,2,0,0,6,10,9,5,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step104592 : Forces 13 101 11 [1,2,0,0,6,0,9,5,10,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53626 : Forces 13 101 10 [1,2,0,0,6,0,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step104588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104589⟩, step104590⟩, True.intro⟩, step104591⟩, True.intro⟩, True.intro⟩, step104592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53627 : Forces 13 101 10 [1,2,0,0,6,0,0,5,9,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step23963 : Forces 13 101 9 [1,2,0,0,6,0,0,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step53622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53623⟩, step53624⟩, True.intro⟩, step53625⟩, step53626⟩, True.intro⟩, step53627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10900 : Forces 13 101 8 [1,2,0,0,6,0,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step23957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23958⟩, step23959⟩, True.intro⟩, step23960⟩, step23961⟩, True.intro⟩, step23962⟩, step23963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4332 : Forces 13 101 7 [1,2,0,0,6,0,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step10893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10894⟩, step10895⟩, True.intro⟩, step10896⟩, step10897⟩, True.intro⟩, step10898⟩, step10899⟩, step10900⟩, True.intro⟩
  decide +kernel

theorem step10901 : Forces 13 101 8 [1,2,0,0,0,6,0,5,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10902 : Forces 13 101 8 [1,2,7,0,0,6,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(519,p 0xcb2c98941524e62268c41862083102),(260,p 0xcb2a94941120e61a58841842082102),(130,p 0xcb2a92941120e61a58841842082102),(260,p 0xcb2a92941120e61a48841842082102),(649,p 0xcae99294111ce61a2108),(130,p 0x32aa64a5020e71a2108),(520,p 0x32a92948739c294a)] ?_
  decide +kernel

end Pure13L101
