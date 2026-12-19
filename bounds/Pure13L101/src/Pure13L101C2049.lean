import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97376 : Forces 13 101 10 [4,1,0,0,0,3,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97377 : Forces 13 101 10 [4,1,9,0,0,3,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(312,p 0x1955120e61a68841842082102),(313,p 0xca678e730d24420c2104),(1562,p 0xaa278e730d24420c2104),(938,p 0x1544f1ce61a2108),(1563,p 0x1344f1ce61a2108),(3750,p 0x4210)] ?_
  decide +kernel

theorem step163263 : Forces 13 101 11 [4,1,0,9,0,3,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163264 : Forces 13 101 11 [4,1,10,9,0,3,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step163265 : Forces 13 101 11 [4,1,0,9,10,3,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step163266 : Forces 13 101 11 [4,1,0,9,0,3,10,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step250011 : Forces 13 101 12 [4,1,0,9,0,3,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250012 : Forces 13 101 12 [4,1,11,9,0,3,0,10,0,7,6,2] [] Required := by
  refine priced 9999 [(333,p 0x64c4a0992731118a40c51862883142),(667,p 0xa92941120e61a2948),(667,p 0x2a4a50447398314a),(1333,p 0x264a503c7398314a)] ?_
  decide +kernel

theorem step347006 : Forces 13 101 13 [4,1,0,9,11,3,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347007 : Forces 13 101 13 [4,1,12,9,11,3,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347008 : Forces 13 101 13 [4,1,0,9,11,3,12,10,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step347009 : Forces 13 101 13 [4,1,0,9,11,3,0,10,12,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x44839839ca24418818c2)] ?_
  decide +kernel

theorem step250013 : Forces 13 101 12 [4,1,0,9,11,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step347006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347008⟩, True.intro⟩, step347009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347010 : Forces 13 101 13 [4,1,0,9,0,3,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347011 : Forces 13 101 13 [4,1,12,9,0,3,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347012 : Forces 13 101 13 [4,1,0,9,12,3,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step347013 : Forces 13 101 13 [4,1,0,9,0,3,11,10,12,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x1e314824418818c2)] ?_
  decide +kernel

theorem step250014 : Forces 13 101 12 [4,1,0,9,0,3,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step347010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347011⟩, True.intro⟩, step347012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250015 : Forces 13 101 12 [4,1,0,9,0,3,0,10,11,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x1120e61e314824418818c2)] ?_
  decide +kernel

theorem step163267 : Forces 13 101 11 [4,1,0,9,0,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step250011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250012⟩, True.intro⟩, step250013⟩, True.intro⟩, step250014⟩, True.intro⟩, step250015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163268 : Forces 13 101 11 [4,1,0,9,0,3,0,0,10,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step97378 : Forces 13 101 10 [4,1,0,9,0,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163264⟩, True.intro⟩, step163265⟩, True.intro⟩, step163266⟩, step163267⟩, step163268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97379 : Forces 13 101 10 [4,1,0,0,9,3,0,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1955120e60e728d24418818c2),(1428,p 0x4d13c739858e18c4)] ?_
  decide +kernel

theorem step97380 : Forces 13 101 10 [4,1,0,0,0,3,9,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1954841c420c3cd24418818c2),(1428,p 0x4d121071a48e18c4)] ?_
  decide +kernel

theorem step163269 : Forces 13 101 11 [4,1,0,0,0,3,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163270 : Forces 13 101 11 [4,1,10,0,0,3,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250016 : Forces 13 101 12 [4,1,0,10,0,3,0,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250017 : Forces 13 101 12 [4,1,11,10,0,3,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(333,p 0x64c4a0992731118a40c51862883142),(667,p 0xa92941120e61a2948),(667,p 0x2a4a50447398314a),(1333,p 0x264a503c7398314a)] ?_
  decide +kernel

theorem step347014 : Forces 13 101 13 [4,1,0,10,11,3,0,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347015 : Forces 13 101 13 [4,1,12,10,11,3,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347016 : Forces 13 101 13 [4,1,0,10,11,3,12,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step347017 : Forces 13 101 13 [4,1,0,10,11,3,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step250018 : Forces 13 101 12 [4,1,0,10,11,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step347014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347016⟩, True.intro⟩, step347017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347018 : Forces 13 101 13 [4,1,0,10,0,3,11,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347019 : Forces 13 101 13 [4,1,12,10,0,3,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347020 : Forces 13 101 13 [4,1,0,10,12,3,11,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step347021 : Forces 13 101 13 [4,1,0,10,0,3,11,9,12,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x1e314824418818c2)] ?_
  decide +kernel

theorem step250019 : Forces 13 101 12 [4,1,0,10,0,3,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step347018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347019⟩, True.intro⟩, step347020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250020 : Forces 13 101 12 [4,1,0,10,0,3,0,9,11,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x1120e61e314824418818c2)] ?_
  decide +kernel

theorem step163271 : Forces 13 101 11 [4,1,0,10,0,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step250016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250017⟩, True.intro⟩, step250018⟩, True.intro⟩, step250019⟩, True.intro⟩, step250020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163272 : Forces 13 101 11 [4,1,0,0,10,3,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step163273 : Forces 13 101 11 [4,1,0,0,0,3,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step163274 : Forces 13 101 11 [4,1,0,0,0,3,0,9,10,7,6,2] [] Required := by
  refine priced 9996 [(45,p 0x2e59cc4d13c618830c2),(128,p 0x2e59cc45134618830c2),(45,p 0x2a51cc44f34618830c2),(21,p 0x2241cc44f34418820c2),(12,p 0x2241cc44d24418820c2),(907,p 0x2241cc3cd24418820c2),(21,p 0x2241cc3cd24318818c2),(317,p 0x2241cc3cd1c318818c2),(66,p 0x2241cc3491c318818c2),(140,p 0x1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step97381 : Forces 13 101 10 [4,1,0,0,0,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step163269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163270⟩, step163271⟩, step163272⟩, True.intro⟩, step163273⟩, True.intro⟩, step163274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97382 : Forces 13 101 10 [4,1,0,0,0,3,0,0,9,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47456 : Forces 13 101 9 [4,1,0,0,0,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step97376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97377⟩, step97378⟩, step97379⟩, True.intro⟩, step97380⟩, step97381⟩, step97382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20696 : Forces 13 101 8 [4,1,0,0,0,3,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step47456
  decide +kernel

theorem step1084 : Forces 13 101 5 [0,1,4,0,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb2aa649cc44d1883084109),(1,p 0x196534cf1ce61a4884187)] ?_
  decide +kernel

theorem step1085 : Forces 13 101 5 [0,1,0,4,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(435,p 0x32cb2caa49cc44829068c310b),(869,p 0x32cb29a641cc3c62904883109),(435,p 0x19294a108405)] ?_
  decide +kernel

theorem step1086 : Forces 13 101 5 [0,1,0,0,4,3,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(215,p 0x32cb2ca649cc24e51e68c310d),(430,p 0x32cb2ca649cc20e51e58a310b),(968,p 0x32caa9a239cc1ce51a3863107),(107,p 0x32a92948739c3863105),(215,p 0x195494a43863105),(108,p 0x316b129485)] ?_
  decide +kernel

theorem step1087 : Forces 13 101 5 [0,1,0,0,0,3,4,0,0,0,0,2] [] Required := by
  refine priced 9996 [(135,p 0x32cb2c98838c4189a2890310f),(135,p 0x32cb2c98838c4189a278e310f),(811,p 0x32cb2992838841879a4883109),(270,p 0x32caa89083884187923863107)] ?_
  decide +kernel

theorem step3472 : Forces 13 101 6 [0,1,0,0,0,3,0,4,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504c939889e58a310b),(1,p 0x32cb24a504c839879a4883109),(1,p 0x32ca64a504473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step20697 : Forces 13 101 8 [5,1,0,0,0,3,0,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20698 : Forces 13 101 8 [5,1,7,0,0,3,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(435,p 0xcb2c98941524e62268c41862083102),(217,p 0xcb2a94941120e61e58841842082102),(435,p 0xcb2a94941120e61a58841842082102),(217,p 0xcb2a92941120e61a58841842082102),(435,p 0xcaa99294111ce61a2108),(1087,p 0x32a92948739c294a)] ?_
  decide +kernel

theorem step20699 : Forces 13 101 8 [5,1,0,7,0,3,0,4,0,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0xcb2c98941524e622414834618828c2),(588,p 0xcb2b94941320e61a314824418820c2),(589,p 0x64a52839ce)] ?_
  decide +kernel

theorem step20700 : Forces 13 101 8 [5,1,0,0,7,3,0,4,0,0,0,2] [] Required := by
  refine priced 10004 [(690,p 0xcb2c98941528e612729134618830c2),(344,p 0x6594c94a088e73091c318818c2),(345,p 0x65525290e18c4),(1035,p 0x325294)] ?_
  decide +kernel

theorem step20701 : Forces 13 101 8 [5,1,0,0,0,3,7,4,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step20702 : Forces 13 101 8 [5,1,0,0,0,3,0,4,7,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2629231482a51cc4cd34618830c2),(555,p 0xcb2629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step20703 : Forces 13 101 8 [5,1,0,0,0,3,0,4,0,7,0,2] [] Required := by
  refine priced 50 [(1,p 0xc98b51931282a51cc45134618830c2),(2,p 0xc98b51931282a51cc44f34618828c2),(2,p 0xc98b51529282241cc34d24418818c2),(2,p 0xc98b51525282241cc3491c318818c2)] ?_
  decide +kernel

theorem step47457 : Forces 13 101 9 [5,1,0,0,0,3,0,4,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47458 : Forces 13 101 9 [5,1,8,0,0,3,0,4,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47459 : Forces 13 101 9 [5,1,0,8,0,3,0,4,0,0,7,2] [] Required := by
  refine priced 10001 [(596,p 0x32c98941528e622414834618828c2),(92,p 0x32c98941324e61e314824418820c2),(138,p 0x32b94941120e61a314824418820c2),(413,p 0x32a92941120e61a294824418818c2),(137,p 0x5294)] ?_
  decide +kernel

theorem step47460 : Forces 13 101 9 [5,1,0,0,8,3,0,4,0,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98941524e610728f34618828c2),(277,p 0x32c98941324e610728d2c518820c2),(556,p 0x194c94a0890730b1c318818c2)] ?_
  decide +kernel

theorem step47461 : Forces 13 101 9 [5,1,0,0,0,3,8,4,0,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x32c94940949c4a4c44d24418820c2),(370,p 0x32a92940949c4a4c44d24418820c2),(1111,p 0xca64a5034b1c318818c2),(1111,p 0x2108)] ?_
  decide +kernel

theorem step47462 : Forces 13 101 9 [5,1,0,0,0,3,0,4,8,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d2c518820c2)] ?_
  decide +kernel

theorem step163275 : Forces 13 101 11 [5,1,0,0,0,3,0,4,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163276 : Forces 13 101 11 [5,1,10,0,0,3,0,4,0,8,7,2] [] Required := by
  refine priced 10000 [(435,p 0xc94941120e61a68841842082102),(435,p 0xa92941120e61a68841842082102),(434,p 0xa92941120e61a58841842082102),(1087,p 0xa9294111ce61a2108),(1522,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step163277 : Forces 13 101 11 [5,1,0,10,0,3,0,4,0,8,7,2] [] Required := by
  refine priced 10003 [(455,p 0xc98941528e622414834618828c2),(113,p 0xc98941324e622314824418820c2),(796,p 0xa94941120e61a314824418818c2),(113,p 0x264a50448398314a1c318818c2)] ?_
  decide +kernel

theorem step250021 : Forces 13 101 12 [5,1,0,0,10,3,0,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step250022 : Forces 13 101 12 [5,1,11,0,10,3,0,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step250023 : Forces 13 101 12 [5,1,0,11,10,3,0,4,0,8,7,2] [] Required := by
  refine priced 9999 [(533,p 0x64c4a0a94730939441c834618830c2),(267,p 0x64c4a0992730839439c834618830c2),(133,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step250024 : Forces 13 101 12 [5,1,0,0,10,3,11,4,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step250025 : Forces 13 101 12 [5,1,0,0,10,3,0,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step163278 : Forces 13 101 11 [5,1,0,0,10,3,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step250021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250022⟩, step250023⟩, True.intro⟩, True.intro⟩, step250024⟩, True.intro⟩, step250025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163279 : Forces 13 101 11 [5,1,0,0,0,3,10,4,0,8,7,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step163280 : Forces 13 101 11 [5,1,0,0,0,3,0,4,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97383 : Forces 13 101 10 [5,1,0,0,0,3,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step163275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163276⟩, step163277⟩, step163278⟩, True.intro⟩, step163279⟩, True.intro⟩, step163280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47463 : Forces 13 101 9 [5,1,0,0,0,3,0,4,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97383
  decide +kernel

theorem step20704 : Forces 13 101 8 [5,1,0,0,0,3,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step47457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47458⟩, step47459⟩, step47460⟩, True.intro⟩, step47461⟩, True.intro⟩, step47462⟩, step47463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9247 : Forces 13 101 7 [5,1,0,0,0,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step20697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20698⟩, step20699⟩, step20700⟩, True.intro⟩, step20701⟩, True.intro⟩, step20702⟩, step20703⟩, step20704⟩, True.intro⟩
  decide +kernel

theorem step3473 : Forces 13 101 6 [5,1,0,0,0,3,0,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step9247
  decide +kernel

theorem step3474 : Forces 13 101 6 [0,1,5,0,0,3,0,4,0,0,0,2] [] Required := by
  refine priced 10002 [(335,p 0x1965931282649cc45118830c410d),(104,p 0x1965931282649cc44d1883084109),(335,p 0x1965931282649cc44d1083084109),(105,p 0x1965931282241cc44d1083084109),(167,p 0x1965525282241cc34d1083084109),(126,p 0xcb2992941120e61a6884187),(334,p 0x32ca64a504483986884207),(42,p 0xc94a505),(188,p 0x18b585),(42,p 0x5),(3222,p 0x3)] ?_
  decide +kernel

theorem step3475 : Forces 13 101 6 [0,1,0,5,0,3,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(268,p 0x1965931283251cc44829068a310b),(17,p 0x1965931282649cc44729068a310b),(453,p 0x1965931282649cc44729058a310b),(17,p 0x1965931282241cc3c629058a310b),(470,p 0x1965525282241cc3462904883109),(25,p 0x64c52841ce2c52904883105),(59,p 0xc98a505),(4178,p 0x3)] ?_
  decide +kernel

theorem step3476 : Forces 13 101 6 [0,1,0,0,5,3,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x1965931282649cc20e51e58a310b),(834,p 0xcb299294111ce6163863107),(3333,p 0x3)] ?_
  decide +kernel

theorem step3477 : Forces 13 101 6 [0,1,0,0,0,3,5,4,0,0,0,2] [] Required := by
  refine priced 10000 [(86,p 0x19659312818938c498ca68903111),(29,p 0x19659312818938c4989a68903111),(86,p 0x19659312818938c49899e78e310f),(891,p 0xcb2c92940949c79a4883109),(431,p 0x6594c94a06963863107),(3621,p 0x3)] ?_
  decide +kernel

theorem step3478 : Forces 13 101 6 [0,1,0,0,0,3,0,4,5,0,0,2] [] Required := by
  refine priced 10002 [(441,p 0x1964c52462904c939899e68c3109),(147,p 0x1964c52462904c939879a4883109),(687,p 0xcb262924c839879a4883109),(49,p 0xcb262923c739879a3863107),(147,p 0x1954a52478e73062943863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step3479 : Forces 13 101 6 [0,1,0,0,0,3,0,4,0,5,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625054a3988a268c310d),(714,p 0x19316a2e525044839869a4883107),(715,p 0x19316a2a4a504483986963863107),(357,p 0x18b585)] ?_
  decide +kernel

theorem step3480 : Forces 13 101 6 [0,1,0,0,0,3,0,4,0,0,5,2] [] Required := by
  refine priced 10003 [(355,p 0xcb262505493988a268c310b),(178,p 0xcb262504c939889a68c3109),(355,p 0xcb262504c839889a4883109),(59,p 0xcaa4a5044839879a4883107),(236,p 0xca64a504483986964883107),(237,p 0xca64a504483986923863107),(2249,p 0x5)] ?_
  decide +kernel

theorem step1088 : Forces 13 101 5 [0,1,0,0,0,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step3472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3473⟩, True.intro⟩, step3474⟩, step3475⟩, step3476⟩, True.intro⟩, step3477⟩, True.intro⟩, step3478⟩, step3479⟩, step3480⟩, True.intro⟩
  decide +kernel

theorem step1089 : Forces 13 101 5 [0,1,0,0,0,3,0,0,4,0,0,2] [] Required := by
  refine priced 10002 [(448,p 0x32c98a49954939899e68c310b),(74,p 0x32c98a4994c939879a4883109),(75,p 0x32c98a4954c939879a4883109),(522,p 0x32c98a4934c839879a4883109),(75,p 0x32c98a4934c839879a4883107),(37,p 0x32c96a4933c73986923863107),(187,p 0x32b94a4933c73986923863107),(1045,p 0x16b585)] ?_
  decide +kernel

theorem step1090 : Forces 13 101 5 [0,1,0,0,0,3,0,0,0,4,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d465544839889a4883109)] ?_
  decide +kernel

theorem step3481 : Forces 13 101 6 [0,1,0,0,0,3,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594c939889e58a310b),(1,p 0x196534c839879a4883109),(1,p 0x194d34473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3482 : Forces 13 101 6 [5,1,0,0,0,3,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step3483 : Forces 13 101 6 [0,1,5,0,0,3,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 10 12 6 ?_
  decide +kernel

theorem step3484 : Forces 13 101 6 [0,1,0,5,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 10002 [(471,p 0xcb2cae49cc44829068a310b),(117,p 0xcb2ba641cc3c729058a3109),(118,p 0xcb29a641cc3c72905883109),(118,p 0xcb29a641cc3c62904883109),(117,p 0xcb29a241cc3c62904883109),(353,p 0xcae9a241cc3462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3485 : Forces 13 101 6 [0,1,0,0,5,3,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2ca649cc24e51e68c3109),(80,p 0xcb29a239cc1ce51a3863107),(238,p 0xcaa9a239cc1ce51a3863107),(79,p 0xcaa9a239cc1ce5163863107),(159,p 0x6534d11ce6163863107),(79,p 0x6534cf1ce6163863107),(238,p 0x65344f1ce6163863105),(80,p 0x65344f1ce6123863105),(4603,p 0x3)] ?_
  decide +kernel

theorem step3486 : Forces 13 101 6 [0,1,0,0,0,3,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(86,p 0xcb2c98838c418ca68903111),(29,p 0xcb2c98838c4189a68903111),(86,p 0xcb2c98838c41899e78e310f),(891,p 0xcb2992838841879a4883109),(431,p 0x6534c841c6963863107),(3621,p 0x3)] ?_
  decide +kernel

theorem step3487 : Forces 13 101 6 [0,1,0,0,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 10003 [(355,p 0xcb262505493988a268c310b),(178,p 0xcb262504c939889a68c3109),(355,p 0xcb262504c839889a4883109),(59,p 0xcaa4a5044839879a4883107),(236,p 0xca64a504483986964883107),(237,p 0xca64a504483986923863107),(2249,p 0x5)] ?_
  decide +kernel

theorem step3488 : Forces 13 101 6 [0,1,0,0,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(441,p 0xc98a4994c939899e68c3109),(147,p 0xc98a4994c939879a4883109),(687,p 0xc98a4934c839879a4883109),(49,p 0xc98a4933c739879a3863107),(147,p 0x1529492678e73062943863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step3489 : Forces 13 101 6 [0,1,0,0,0,3,0,0,0,5,4,2] [] Required := by
  refine priced 9998 [(45,p 0x6595cb3989a278c310d),(128,p 0x6595cb3988a268c310d),(45,p 0x65954a39889e68c310d),(21,p 0x65944839889e6883109),(12,p 0x65944839889a4883109),(145,p 0x65944839879a4883109),(160,p 0x65544839879a4883109),(602,p 0x5d544839879a4883109),(21,p 0x5d544839879a4863107),(157,p 0x5d544839879a3863107),(20,p 0x5d344839879a3863107),(140,p 0x5d144839879a3863107),(66,p 0x4d14483986923863107),(140,p 0x4d13c73986923863107),(3298,p 0x3)] ?_
  decide +kernel

theorem step1091 : Forces 13 101 5 [0,1,0,0,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step3481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3482⟩, True.intro⟩, step3483⟩, step3484⟩, step3485⟩, True.intro⟩, step3486⟩, step3487⟩, step3488⟩, step3489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1092 : Forces 13 101 5 [0,1,0,0,0,0,3,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x65965925072689e58a310b),(1,p 0x65965325072279a4883109),(1,p 0x6594d321071e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step9248 : Forces 13 101 7 [4,1,0,0,0,0,3,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f2c518828c2),(1,p 0x32cb299283913cd24418820c2),(1,p 0x32ca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step9249 : Forces 13 101 7 [4,1,6,0,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x1965954a41c9a268a41852082902),(834,p 0x6554c84207962108),(1666,p 0x6554c84206962108),(834,p 0x5294)] ?_
  decide +kernel

end Pure13L101
