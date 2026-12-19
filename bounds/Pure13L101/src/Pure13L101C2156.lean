import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1402 : Forces 13 101 5 [0,3,0,0,0,1,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594c939889e58a310b),(1,p 0x6596534c839879a4883109),(1,p 0x6594d34473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step4031 : Forces 13 101 6 [4,3,0,0,0,1,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step4032 : Forces 13 101 6 [4,3,5,0,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(323,p 0x1965965528e62268c41862083102),(161,p 0x1965965324e62268c41862083102),(322,p 0x196574d120e61a48841842082102),(323,p 0xcb2aa6890730d24420c2104),(323,p 0x6575533c73986922106),(161,p 0x6554d33c73986922106),(968,p 0x1955344f1ce61a2108)] ?_
  decide +kernel

theorem step4033 : Forces 13 101 6 [4,3,0,5,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(333,p 0x1965965528e622414834618830c2),(334,p 0x1965955324e61e394824418820c2),(333,p 0x1965955120e61e314824418820c2),(333,p 0x196574d120e61e314824418820c2),(334,p 0xc5ac4210)] ?_
  decide +kernel

theorem step4034 : Forces 13 101 6 [4,3,0,0,5,1,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(606,p 0x1965965324e612728f34618830c2),(253,p 0x1965955120e610728d1c318818c2),(454,p 0x196554511ce60e728d1c318818c2),(606,p 0x1955344739c18c6),(303,p 0x32aa64210),(51,p 0x5294)] ?_
  decide +kernel

theorem step4035 : Forces 13 101 6 [4,3,0,0,0,1,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(159,p 0x1965964c41c620c5533c718838c2),(158,p 0x196594c941c4a0c44f24418820c2),(794,p 0x196594c941c420c3cd24418820c2),(159,p 0x196574c941c420c3cd24418820c2),(317,p 0x1965344841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step10091 : Forces 13 101 7 [4,3,0,0,0,1,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10092 : Forces 13 101 7 [4,3,6,0,0,1,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0xcb2c98941324e62268c41862082102),(834,p 0x32ca64a504483986922106)] ?_
  decide +kernel

theorem step10093 : Forces 13 101 7 [4,3,0,6,0,1,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(625,p 0xcb2c98941528e622414834618820c2),(208,p 0xcb2c94941120e61a314824418820c2),(417,p 0xcb2a92941120e61a314824418820c2),(2083,p 0x5ad6)] ?_
  decide +kernel

theorem step10094 : Forces 13 101 7 [4,3,0,0,6,1,0,5,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step10095 : Forces 13 101 7 [4,3,0,0,0,1,6,5,0,0,0,2] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step10096 : Forces 13 101 7 [4,3,0,0,0,1,0,5,6,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4cf34618830c2),(571,p 0xcb2629231482649cc44d34418820c2),(286,p 0xcb25a9229482649cc3cd24418820c2),(286,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step10097 : Forces 13 101 7 [4,3,0,0,0,1,0,5,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0xc98b51729282241cc3cd24418818c2)] ?_
  decide +kernel

theorem step99535 : Forces 13 101 10 [4,3,0,0,0,1,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99536 : Forces 13 101 10 [4,3,9,0,0,1,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e62268c41862082102),(834,p 0xca64a504483986922106)] ?_
  decide +kernel

theorem step165648 : Forces 13 101 11 [4,3,0,9,0,1,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165649 : Forces 13 101 11 [4,3,10,9,0,1,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(270,p 0x1964c4a099273111ca40c51862883142),(541,p 0x65931282649cc4462903146),(270,p 0x32a92941120e61a3148),(541,p 0xca64a50448398314a)] ?_
  decide +kernel

theorem step165650 : Forces 13 101 11 [4,3,0,9,10,1,0,5,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c834618820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step165651 : Forces 13 101 11 [4,3,0,9,0,1,10,5,0,0,6,2] [] Required := by
  refine priced 10001 [(976,p 0x1964a4a04a4e252622394824418820c2),(244,p 0x65525281e314824418820c2),(243,p 0x65525281a314824418820c2),(244,p 0x65525281a314824418818c2),(244,p 0x5294)] ?_
  decide +kernel

theorem step165652 : Forces 13 101 11 [4,3,0,9,0,1,0,5,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step253025 : Forces 13 101 12 [4,3,0,9,0,1,0,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step253026 : Forces 13 101 12 [4,3,11,9,0,1,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step253027 : Forces 13 101 12 [4,3,0,9,11,1,0,5,0,10,6,2] [] Required := by
  refine priced 10000 [(263,p 0x64c4a0a94730939441c834618830c2),(395,p 0x64c4a0992730839441c834618830c2),(263,p 0x64c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step253028 : Forces 13 101 12 [4,3,0,9,0,1,11,5,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step253029 : Forces 13 101 12 [4,3,0,9,0,1,0,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step165653 : Forces 13 101 11 [4,3,0,9,0,1,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step253025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253026⟩, True.intro⟩, step253027⟩, True.intro⟩, step253028⟩, True.intro⟩, step253029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99537 : Forces 13 101 10 [4,3,0,9,0,1,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step165648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165649⟩, True.intro⟩, step165650⟩, True.intro⟩, step165651⟩, True.intro⟩, step165652⟩, step165653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253030 : Forces 13 101 12 [4,3,0,0,9,1,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step253031 : Forces 13 101 12 [4,3,11,0,9,1,0,5,0,0,6,2] [] Required := by
  refine priced 122 [(1,p 0x1964c4a0a94730939488c41862083102),(7,p 0x1964c4a0a94730939478c41862083102),(1,p 0x1964c4a0992730839478c41862083102),(4,p 0xca64a504483982108)] ?_
  decide +kernel

theorem step253032 : Forces 13 101 12 [4,3,0,11,9,1,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(263,p 0x1964c4a0a94730939441c834618830c2),(395,p 0x1964c4a0992730839441c834618830c2),(263,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step253033 : Forces 13 101 12 [4,3,0,0,9,1,11,5,0,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a0624e292612929134618828c2),(454,p 0x653252812938b24418818c2),(909,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step253034 : Forces 13 101 12 [4,3,0,0,9,1,0,5,11,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x19314918a41528e612728f34618830c2),(263,p 0x19314918a41324e612728f34418820c2),(527,p 0x19314918a41324e610728d34418820c2)] ?_
  decide +kernel

theorem step349019 : Forces 13 101 13 [4,3,0,0,9,1,0,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step349020 : Forces 13 101 13 [4,3,12,0,9,1,0,5,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step349021 : Forces 13 101 13 [4,3,0,12,9,1,0,5,0,11,6,2] [] Required := by
  refine priced 5001 [(435,p 0x64c4a0992730839439c834618820c2),(217,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step349022 : Forces 13 101 13 [4,3,0,0,9,1,12,5,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step349023 : Forces 13 101 13 [4,3,0,0,9,1,0,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step253035 : Forces 13 101 12 [4,3,0,0,9,1,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step349019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349020⟩, step349021⟩, True.intro⟩, True.intro⟩, step349022⟩, True.intro⟩, step349023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165654 : Forces 13 101 11 [4,3,0,0,9,1,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step253030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253031⟩, step253032⟩, True.intro⟩, True.intro⟩, step253033⟩, True.intro⟩, step253034⟩, step253035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99538 : Forces 13 101 10 [4,3,0,0,9,1,0,5,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step165654
  decide +kernel

theorem step99539 : Forces 13 101 10 [4,3,0,0,0,1,9,5,0,0,6,2] [] Required := by
  refine priced 10002 [(781,p 0x32c94940949c4a4c44f24418820c2),(313,p 0x32a92940949c4a4c44d24418820c2),(156,p 0xca64a503cd24318818c2),(938,p 0xca64a503491c318818c2),(1093,p 0x2108)] ?_
  decide +kernel

theorem step99540 : Forces 13 101 10 [4,3,0,0,0,1,0,5,9,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4cf34618830c2),(371,p 0x32629231482649cc44d34418820c2),(370,p 0x32629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step165655 : Forces 13 101 11 [4,3,0,0,0,1,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165656 : Forces 13 101 11 [4,3,10,0,0,1,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step253036 : Forces 13 101 12 [4,3,0,10,0,1,0,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step253037 : Forces 13 101 12 [4,3,11,10,0,1,0,5,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step253038 : Forces 13 101 12 [4,3,0,10,11,1,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(263,p 0x64c4a0a94730939441c834618830c2),(395,p 0x64c4a0992730839441c834618830c2),(263,p 0x64c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step253039 : Forces 13 101 12 [4,3,0,10,0,1,11,5,0,9,6,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step253040 : Forces 13 101 12 [4,3,0,10,0,1,0,5,11,9,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165657 : Forces 13 101 11 [4,3,0,10,0,1,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step253036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253037⟩, True.intro⟩, step253038⟩, True.intro⟩, step253039⟩, True.intro⟩, step253040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349024 : Forces 13 101 13 [4,3,0,0,10,1,0,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step349025 : Forces 13 101 13 [4,3,12,0,10,1,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349026 : Forces 13 101 13 [4,3,0,12,10,1,0,5,0,9,6,2] [] Required := by
  refine priced 125 [(8,p 0x64c4a0a94730939441c834618830c2),(2,p 0x64c4a0990730839439c834618830c2),(1,p 0x2a4a5044839839ca24418818c2)] ?_
  decide +kernel

theorem step349027 : Forces 13 101 13 [4,3,0,0,10,1,12,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step349028 : Forces 13 101 13 [4,3,0,0,10,1,0,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step253041 : Forces 13 101 12 [4,3,0,0,10,1,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step349024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349025⟩, step349026⟩, True.intro⟩, True.intro⟩, step349027⟩, True.intro⟩, step349028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165658 : Forces 13 101 11 [4,3,0,0,10,1,0,5,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step253041
  decide +kernel

theorem step165659 : Forces 13 101 11 [4,3,0,0,0,1,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step165660 : Forces 13 101 11 [4,3,0,0,0,1,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step99541 : Forces 13 101 10 [4,3,0,0,0,1,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step165655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165656⟩, step165657⟩, step165658⟩, True.intro⟩, step165659⟩, True.intro⟩, step165660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48870 : Forces 13 101 9 [4,3,0,0,0,1,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step99535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99536⟩, step99537⟩, step99538⟩, True.intro⟩, step99539⟩, True.intro⟩, step99540⟩, step99541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21465 : Forces 13 101 8 [4,3,0,0,0,1,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48870
  decide +kernel

theorem step10098 : Forces 13 101 7 [4,3,0,0,0,1,0,5,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21465
  decide +kernel

theorem step4036 : Forces 13 101 6 [4,3,0,0,0,1,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step10091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10092⟩, step10093⟩, step10094⟩, True.intro⟩, step10095⟩, True.intro⟩, step10096⟩, step10097⟩, step10098⟩, True.intro⟩
  decide +kernel

theorem step10099 : Forces 13 101 7 [4,3,0,0,0,1,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10100 : Forces 13 101 7 [4,3,6,0,0,1,0,0,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2629255324e61e68c41842082102),(1,p 0xcaa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step10101 : Forces 13 101 7 [4,3,0,6,0,1,0,0,5,0,0,2] [] Required := by
  refine priced 9997 [(102,p 0xcb2629265528e626414834618830c2),(204,p 0xcb2629265528e622394834618830c2),(102,p 0xcb2629265528e622394834618820c2),(204,p 0xcb2629265324e61e394834418820c2),(612,p 0xcb262924d320e61e314824418820c2),(1429,p 0x5ad6)] ?_
  decide +kernel

theorem step10102 : Forces 13 101 7 [4,3,0,0,6,1,0,0,5,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step10103 : Forces 13 101 7 [4,3,0,0,0,1,6,0,5,0,0,2] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step10104 : Forces 13 101 7 [4,3,0,0,0,1,0,6,5,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4cf34618830c2),(571,p 0xcb2629231482649cc44d34418820c2),(286,p 0xcb25a9229482649cc3cd24418820c2),(286,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step10105 : Forces 13 101 7 [4,3,0,0,0,1,0,0,5,6,0,2] [] Required := by
  refine priced 9999 [(238,p 0xc98b50c5a4caa51cc4cf34618830c2),(79,p 0xc98b50c5a4caa51cc4cf34418820c2),(900,p 0xc98b50c5a4aa241cc3cd24418820c2),(212,p 0xc98b50c5a4aa241cc3cd1c318818c2),(158,p 0xc98b50b5a499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step99542 : Forces 13 101 10 [4,3,0,0,0,1,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99543 : Forces 13 101 10 [4,3,9,0,0,1,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(347,p 0x32629265324e62678c41862083102),(556,p 0x32629255324e61e68841842082102),(278,p 0x3262924d320e61e68841842082102),(416,p 0x2e52924cf1ce61a2108),(70,p 0x529444f1ce61a2108)] ?_
  decide +kernel

theorem step99544 : Forces 13 101 10 [4,3,0,9,0,1,0,0,5,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e394834418820c2)] ?_
  decide +kernel

theorem step99545 : Forces 13 101 10 [4,3,0,0,9,1,0,0,5,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x32629265528e612728f34618830c2),(588,p 0x3262924d120e60e728d24318818c2),(589,p 0x18c6)] ?_
  decide +kernel

theorem step99546 : Forces 13 101 10 [4,3,0,0,0,1,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c4a0c3cd24418820c2),(833,p 0x314a)] ?_
  decide +kernel

theorem step99547 : Forces 13 101 10 [4,3,0,0,0,1,0,9,5,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4cf34618830c2),(371,p 0x32629231482649cc44d34418820c2),(370,p 0x32629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step99548 : Forces 13 101 10 [4,3,0,0,0,1,0,0,5,9,6,2] [] Required := by
  refine priced 10001 [(1667,p 0xaa241cc3cd24318818c2),(833,p 0x99e39cc34924318818c2)] ?_
  decide +kernel

theorem step48871 : Forces 13 101 9 [4,3,0,0,0,1,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step99542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99543⟩, step99544⟩, step99545⟩, True.intro⟩, step99546⟩, step99547⟩, True.intro⟩, step99548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21466 : Forces 13 101 8 [4,3,0,0,0,1,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48871
  decide +kernel

theorem step10106 : Forces 13 101 7 [4,3,0,0,0,1,0,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21466
  decide +kernel

theorem step4037 : Forces 13 101 6 [4,3,0,0,0,1,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step10099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10100⟩, step10101⟩, step10102⟩, True.intro⟩, step10103⟩, step10104⟩, True.intro⟩, step10105⟩, step10106⟩, True.intro⟩
  decide +kernel

theorem step4038 : Forces 13 101 6 [4,3,0,0,0,1,0,0,0,5,0,2] [] Required := by
  refine priced 10004 [(12,p 0x19316a32cb261cc55144818838c2),(7,p 0x19316a32cb261cc4d134618830c2),(74,p 0x19316a32caa51cc44f34618830c2),(489,p 0x19316a32aa241cc3cd24418820c2),(447,p 0x19316a32aa241cc3cd24418818c2),(489,p 0x19316a2aaa241cc3cd24418818c2),(56,p 0x19316a2a9a241cc3cd1c318818c2),(291,p 0x19316a2a9a241cc34d1c318818c2),(56,p 0x19316a2a9a241cc3491c318818c2)] ?_
  decide +kernel

theorem step4039 : Forces 13 101 6 [4,3,0,0,0,1,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step1403 : Forces 13 101 5 [4,3,0,0,0,1,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step4031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4032⟩, step4033⟩, step4034⟩, True.intro⟩, step4035⟩, step4036⟩, step4037⟩, step4038⟩, step4039⟩, True.intro⟩
  decide +kernel

theorem step1404 : Forces 13 101 5 [0,3,4,0,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb2aa649cc44d1883084109),(1,p 0x196534cf1ce61a4884187)] ?_
  decide +kernel

theorem step1405 : Forces 13 101 5 [0,3,0,4,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(161,p 0x32cb2caa51cc44829068c310d),(323,p 0x32cb2caa51cc44829068c3109),(161,p 0x32cb2aa641cc3c72904883109),(161,p 0x32cb29a641cc3c62904883109),(162,p 0x32cb29a241cc3c62904883109),(161,p 0x32cb29a241cc3462904883109),(161,p 0x32caa9a241cc3462904883109),(807,p 0x18b583)] ?_
  decide +kernel

theorem step1406 : Forces 13 101 5 [0,3,0,0,4,1,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(215,p 0x32cb2ca649cc24e51e68c310d),(430,p 0x32cb2ca649cc20e51e58a310b),(968,p 0x32caa9a239cc1ce51a3863107),(107,p 0x32a92948739c3863105),(215,p 0x195494a43863105),(108,p 0x316b129485)] ?_
  decide +kernel

theorem step1407 : Forces 13 101 5 [0,3,0,0,0,1,4,0,0,0,0,2] [] Required := by
  refine priced 9996 [(135,p 0x32cb2c98838c4189a2890310f),(135,p 0x32cb2c98838c4189a278e310f),(811,p 0x32cb2992838841879a4883109),(270,p 0x32caa89083884187923863107)] ?_
  decide +kernel

theorem step1408 : Forces 13 101 5 [0,3,0,0,0,1,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x32cb2625054a3988a268c310d),(357,p 0x32cb262504c939889a6883109),(357,p 0x32caa525044839869a4883107),(358,p 0x32ca64a504483986923863107),(1428,p 0x16b583)] ?_
  decide +kernel

theorem step1409 : Forces 13 101 5 [0,3,0,0,0,1,0,0,4,0,0,2] [] Required := by
  refine priced 10002 [(448,p 0x32c98a49954939899e68c310b),(74,p 0x32c98a4994c939879a4883109),(75,p 0x32c98a4954c939879a4883109),(522,p 0x32c98a4934c839879a4883109),(75,p 0x32c98a4934c839879a4883107),(37,p 0x32c96a4933c73986923863107),(187,p 0x32b94a4933c73986923863107),(1045,p 0x16b585)] ?_
  decide +kernel

theorem step1410 : Forces 13 101 5 [0,3,0,0,0,1,0,0,0,4,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d465544839889a4883109)] ?_
  decide +kernel

theorem step4040 : Forces 13 101 6 [0,3,0,0,0,1,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594c939889e58a310b),(1,p 0x196534c839879a4883109),(1,p 0x194d34473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step21467 : Forces 13 101 8 [5,3,0,0,0,1,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21468 : Forces 13 101 8 [5,3,7,0,0,1,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(545,p 0x65965324e62268c41862082102),(364,p 0x6594d320e61e68841842082102),(273,p 0x32aa6890730d24420c2104),(91,p 0x329a6890730d24420c2104),(272,p 0x194d33c73986922106),(728,p 0x55344f1ce61a2108)] ?_
  decide +kernel

theorem step21469 : Forces 13 101 8 [5,3,0,7,0,1,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(159,p 0x65965930e62641483c718830c2),(238,p 0x65965324e622394834618820c2),(79,p 0x65965324e622394834418820c2),(159,p 0x6594d320e61e314824418820c2),(635,p 0x6594d120e61e314824418820c2),(635,p 0x4210)] ?_
  decide +kernel

theorem step21470 : Forces 13 101 8 [5,3,0,0,7,1,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step21471 : Forces 13 101 8 [5,3,0,0,0,1,7,0,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

theorem step99549 : Forces 13 101 10 [5,3,0,0,0,1,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99550 : Forces 13 101 10 [5,3,9,0,0,1,0,7,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e62268c41862082102),(834,p 0xca64a504483986922106)] ?_
  decide +kernel

theorem step165661 : Forces 13 101 11 [5,3,0,9,0,1,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165662 : Forces 13 101 11 [5,3,10,9,0,1,0,7,0,0,4,2] [] Required := by
  refine priced 10002 [(270,p 0x1964c4a099273111ca40c51862883142),(541,p 0x65931282649cc4462903146),(270,p 0x32a92941120e61a3148),(541,p 0xca64a50448398314a)] ?_
  decide +kernel

theorem step165663 : Forces 13 101 11 [5,3,0,9,10,1,0,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c834618820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step165664 : Forces 13 101 11 [5,3,0,9,0,1,10,7,0,0,4,2] [] Required := by
  refine priced 10001 [(976,p 0x1964a4a04a4e252622394824418820c2),(244,p 0x65525281e314824418820c2),(243,p 0x65525281a314824418820c2),(244,p 0x65525281a314824418818c2),(244,p 0x5294)] ?_
  decide +kernel

theorem step165665 : Forces 13 101 11 [5,3,0,9,0,1,0,7,10,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step253042 : Forces 13 101 12 [5,3,0,9,0,1,0,7,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step253043 : Forces 13 101 12 [5,3,11,9,0,1,0,7,0,10,4,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253044 : Forces 13 101 12 [5,3,0,9,11,1,0,7,0,10,4,2] [] Required := by
  refine priced 10000 [(263,p 0x64c4a0a94730939441c834618830c2),(395,p 0x64c4a0992730839441c834618830c2),(263,p 0x64c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step253045 : Forces 13 101 12 [5,3,0,9,0,1,11,7,0,10,4,2] [] Required := by
  refine priced 10001 [(455,p 0x64c4a04a4e252622394824418820c2),(454,p 0x32525025271e314824418820c2),(2273,p 0x4a5218a50e18c4)] ?_
  decide +kernel

theorem step253046 : Forces 13 101 12 [5,3,0,9,0,1,0,7,11,10,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165666 : Forces 13 101 11 [5,3,0,9,0,1,0,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step253042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253043⟩, True.intro⟩, step253044⟩, True.intro⟩, step253045⟩, True.intro⟩, step253046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99551 : Forces 13 101 10 [5,3,0,9,0,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step165661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165662⟩, True.intro⟩, step165663⟩, True.intro⟩, step165664⟩, True.intro⟩, step165665⟩, step165666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99552 : Forces 13 101 10 [5,3,0,0,9,1,0,7,0,0,4,2] [] Required := by
  refine priced 10001 [(820,p 0x32c98941324e610728f34618820c2),(54,p 0x32c98941324e610728d24418818c2),(55,p 0x32a92941120e60e728d1c318818c2),(273,p 0x32a92941120e60e72891c318818c2),(273,p 0x324a523c739848e18c4)] ?_
  decide +kernel

theorem step99553 : Forces 13 101 10 [5,3,0,0,0,1,9,7,0,0,4,2] [] Required := by
  refine priced 10002 [(781,p 0x32c94940949c4a4c44f24418820c2),(313,p 0x32a92940949c4a4c44d24418820c2),(156,p 0xca64a503cd24318818c2),(938,p 0xca64a503491c318818c2),(1093,p 0x2108)] ?_
  decide +kernel

theorem step99554 : Forces 13 101 10 [5,3,0,0,0,1,0,7,9,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4cf34618830c2),(371,p 0x32629231482649cc44d34418820c2),(370,p 0x32629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step99555 : Forces 13 101 10 [5,3,0,0,0,1,0,7,0,9,4,2] [] Required := by
  refine priced 5 [(1,p 0x1925282241cc3cd24418818c2)] ?_
  decide +kernel

theorem step48872 : Forces 13 101 9 [5,3,0,0,0,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step99549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99550⟩, step99551⟩, step99552⟩, True.intro⟩, step99553⟩, True.intro⟩, step99554⟩, step99555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21472 : Forces 13 101 8 [5,3,0,0,0,1,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48872
  decide +kernel

theorem step99556 : Forces 13 101 10 [5,3,0,0,0,1,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99557 : Forces 13 101 10 [5,3,9,0,0,1,0,0,7,0,4,2] [] Required := by
  refine priced 10000 [(465,p 0x32629265324e62278c41862082102),(233,p 0x32629255324e61e68841842082102),(465,p 0x3262924d320e61e68841842082102),(697,p 0x5a944cf1ce61a2108)] ?_
  decide +kernel

theorem step99558 : Forces 13 101 10 [5,3,0,9,0,1,0,0,7,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e394834418820c2)] ?_
  decide +kernel

theorem step99559 : Forces 13 101 10 [5,3,0,0,9,1,0,0,7,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x32629265324e612728f34618820c2),(666,p 0x3262924d120e60e728d24318818c2),(667,p 0x18c6)] ?_
  decide +kernel

theorem step99560 : Forces 13 101 10 [5,3,0,0,0,1,9,0,7,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c4a0c3cd24418820c2),(833,p 0x314a)] ?_
  decide +kernel

theorem step99561 : Forces 13 101 10 [5,3,0,0,0,1,0,9,7,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4cf34618830c2),(371,p 0x32629231482649cc44d34418820c2),(370,p 0x32629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step99562 : Forces 13 101 10 [5,3,0,0,0,1,0,0,7,9,4,2] [] Required := by
  refine priced 10001 [(1667,p 0xaa241cc3cd24318818c2),(833,p 0x99e39cc34924318818c2)] ?_
  decide +kernel

theorem step48873 : Forces 13 101 9 [5,3,0,0,0,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step99556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99557⟩, step99558⟩, step99559⟩, True.intro⟩, step99560⟩, step99561⟩, True.intro⟩, step99562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21473 : Forces 13 101 8 [5,3,0,0,0,1,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48873
  decide +kernel

theorem step21474 : Forces 13 101 8 [5,3,0,0,0,1,0,0,0,7,4,2] [] Required := by
  refine priced 10000 [(1333,p 0x32aa241cc3cd24418820c2),(667,p 0x2a9a241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step10107 : Forces 13 101 7 [5,3,0,0,0,1,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step21467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21468⟩, step21469⟩, step21470⟩, True.intro⟩, step21471⟩, step21472⟩, step21473⟩, step21474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4041 : Forces 13 101 6 [5,3,0,0,0,1,0,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step10107
  decide +kernel

theorem step4042 : Forces 13 101 6 [0,3,5,0,0,1,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2ca649cc44d18830a410b),(555,p 0xcb29a641cc3cb1483084109),(556,p 0x6534d11ce61e4884187),(3333,p 0x3)] ?_
  decide +kernel

theorem step4043 : Forces 13 101 6 [0,3,0,5,0,1,0,0,0,0,4,2] [] Required := by
  refine priced 10002 [(471,p 0xcb2cae49cc44829068a310b),(117,p 0xcb2ba641cc3c729058a3109),(118,p 0xcb29a641cc3c72905883109),(118,p 0xcb29a641cc3c62904883109),(117,p 0xcb29a241cc3c62904883109),(353,p 0xcae9a241cc3462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step4044 : Forces 13 101 6 [0,3,0,0,5,1,0,0,0,0,4,2] [] Required := by
  refine collision 4 6 10 12 6 ?_
  decide +kernel

theorem step4045 : Forces 13 101 6 [0,3,0,0,0,1,5,0,0,0,4,2] [] Required := by
  refine collision 5 7 10 12 6 ?_
  decide +kernel

theorem step4046 : Forces 13 101 6 [0,3,0,0,0,1,0,5,0,0,4,2] [] Required := by
  refine priced 10003 [(355,p 0xcb262505493988a268c310b),(178,p 0xcb262504c939889a68c3109),(355,p 0xcb262504c839889a4883109),(59,p 0xcaa4a5044839879a4883107),(236,p 0xca64a504483986964883107),(237,p 0xca64a504483986923863107),(2249,p 0x5)] ?_
  decide +kernel

theorem step4047 : Forces 13 101 6 [0,3,0,0,0,1,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(441,p 0xc98a4994c939899e68c3109),(147,p 0xc98a4994c939879a4883109),(687,p 0xc98a4934c839879a4883109),(49,p 0xc98a4933c739879a3863107),(147,p 0x1529492678e73062943863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step4048 : Forces 13 101 6 [0,3,0,0,0,1,0,0,0,5,4,2] [] Required := by
  refine priced 9998 [(45,p 0x6595cb3989a278c310d),(128,p 0x6595cb3988a268c310d),(45,p 0x65954a39889e68c310d),(21,p 0x65944839889e6883109),(12,p 0x65944839889a4883109),(145,p 0x65944839879a4883109),(160,p 0x65544839879a4883109),(602,p 0x5d544839879a4883109),(21,p 0x5d544839879a4863107),(157,p 0x5d544839879a3863107),(20,p 0x5d344839879a3863107),(140,p 0x5d144839879a3863107),(66,p 0x4d14483986923863107),(140,p 0x4d13c73986923863107),(3298,p 0x3)] ?_
  decide +kernel

theorem step1411 : Forces 13 101 5 [0,3,0,0,0,1,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step4040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step4041⟩, True.intro⟩, step4042⟩, step4043⟩, step4044⟩, True.intro⟩, step4045⟩, step4046⟩, step4047⟩, step4048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370 : Forces 13 101 4 [0,3,0,0,0,1,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step1402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1403⟩, True.intro⟩, step1404⟩, step1405⟩, step1406⟩, True.intro⟩, step1407⟩, step1408⟩, step1409⟩, step1410⟩, step1411⟩, True.intro⟩
  decide +kernel

theorem step371 : Forces 13 101 4 [0,0,3,0,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x6596554c939889a3106249),(1,p 0x6594d33c739869221061c7)] ?_
  decide +kernel

theorem step372 : Forces 13 101 4 [0,0,0,3,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(161,p 0x65965954a398890520d34d),(323,p 0x65965954a398890520d349),(161,p 0x6596554c839878e5209249),(161,p 0x6596534c839878c5209249),(162,p 0x65965344839878c5209249),(161,p 0x65965344839868c5209249),(161,p 0x65955344839868c5209249),(807,p 0x62d6143)] ?_
  decide +kernel

theorem step373 : Forces 13 101 4 [0,0,0,0,3,1,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(22,p 0x65965964c39861ca4d13cf),(53,p 0x6596595ca39851ca44f3cf),(455,p 0x6596594c939849ca3cd34d),(553,p 0x65965544839841ca34b1c7),(209,p 0x1965544f1ce60e72871c7),(112,p 0x64a5284210145),(597,p 0x62d6143),(3638,p 0x3)] ?_
  decide +kernel

theorem step374 : Forces 13 101 4 [0,0,0,0,0,1,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(86,p 0x65965931071883194d1451),(29,p 0x65965931071883134d1451),(86,p 0x65965931071883133cf3cf),(891,p 0x659653250710830f349249),(431,p 0x32ca6990838d2c71c7),(3621,p 0x3)] ?_
  decide +kernel

theorem step375 : Forces 13 101 4 [0,0,0,0,0,1,0,3,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x65964c4a0992731134d249),(834,p 0x6594c94a0890730d3491c7),(1666,p 0x143)] ?_
  decide +kernel

theorem step376 : Forces 13 101 4 [0,0,0,0,0,1,0,0,3,0,0,2] [] Required := by
  refine priced 10005 [(308,p 0x65931493299273133cd34d),(77,p 0x659314932992731134d349),(461,p 0x65931492a992730f349249),(462,p 0x659314926990730f349247),(25,p 0x65931492678e730d2471c7),(129,p 0x65729492678e730d2471c7),(230,p 0x62d6143),(385,p 0x5ad6143)] ?_
  decide +kernel

theorem step377 : Forces 13 101 4 [0,0,0,0,0,1,0,0,0,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a8caa8907311349249)] ?_
  decide +kernel

theorem step1412 : Forces 13 101 5 [0,0,0,0,0,1,0,0,0,0,3,2] [4] Required := by
  refine priced 18 [(1,p 0x32cb299273113cb2cb),(1,p 0x32ca6990730f349249),(1,p 0x329a688e730d2c71c7),(6,p 0x3)] ?_
  decide +kernel

end Pure13L101
