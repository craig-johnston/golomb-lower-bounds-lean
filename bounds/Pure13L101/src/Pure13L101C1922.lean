import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46340 : Forces 13 101 9 [3,1,0,0,7,5,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step46341 : Forces 13 101 9 [3,1,8,0,7,5,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step46342 : Forces 13 101 9 [3,1,0,8,7,5,0,0,6,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step95069 : Forces 13 101 10 [3,1,0,0,7,5,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step95070 : Forces 13 101 10 [3,1,9,0,7,5,8,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step95071 : Forces 13 101 10 [3,1,0,9,7,5,8,0,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step95072 : Forces 13 101 10 [3,1,0,0,7,5,8,9,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step159446 : Forces 13 101 11 [3,1,0,0,7,5,8,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step159447 : Forces 13 101 11 [3,1,10,0,7,5,8,0,6,9,0,2] [] Required := by
  refine priced 3335 [(139,p 0x19316a18b499290714830a41478e41872083902),(1111,p 0x18b5884202108)] ?_
  decide +kernel

theorem step159448 : Forces 13 101 11 [3,1,0,10,7,5,8,0,6,9,0,2] [] Required := by
  refine priced 50 [(1,p 0x19316a18b499310718830a4144a083c718830c2),(6,p 0x64c5a862d24c941c420c24418820c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step159449 : Forces 13 101 11 [3,1,0,0,7,5,8,10,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step159450 : Forces 13 101 11 [3,1,0,0,7,5,8,0,6,9,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step95073 : Forces 13 101 10 [3,1,0,0,7,5,8,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step159446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159447⟩, step159448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159449⟩, True.intro⟩, True.intro⟩, step159450⟩, True.intro⟩
  decide +kernel

theorem step159451 : Forces 13 101 11 [3,1,0,0,7,5,8,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step159452 : Forces 13 101 11 [3,1,10,0,7,5,8,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159453 : Forces 13 101 11 [3,1,0,10,7,5,8,0,6,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a4992907128309414420834618830c2),(277,p 0x64c524c928389418420a34618830c2),(1945,p 0x5294)] ?_
  decide +kernel

theorem step159454 : Forces 13 101 11 [3,1,0,0,7,5,8,10,6,0,9,2] [] Required := by
  refine priced 9999 [(741,p 0x19314914a40f24418820c2),(370,p 0x19314914a40d24418820c2),(370,p 0xc96a48d24418820c2),(371,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step159455 : Forces 13 101 11 [3,1,0,0,7,5,8,0,6,10,9,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step95074 : Forces 13 101 10 [3,1,0,0,7,5,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step159451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159452⟩, step159453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159454⟩, True.intro⟩, step159455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46343 : Forces 13 101 9 [3,1,0,0,7,5,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step95069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95070⟩, step95071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95072⟩, True.intro⟩, step95073⟩, step95074⟩, True.intro⟩
  decide +kernel

theorem step46344 : Forces 13 101 9 [3,1,0,0,7,5,0,8,6,0,0,2] [] Required := by
  refine priced 25 [(2,p 0x659314918a41528e612728f34618828c2),(1,p 0x65729490e73891c318818c2)] ?_
  decide +kernel

theorem step95075 : Forces 13 101 10 [3,1,0,0,7,5,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step95076 : Forces 13 101 10 [3,1,9,0,7,5,0,0,6,8,0,2] [] Required := by
  refine priced 9999 [(588,p 0x3262d4316932a94730939478c41862083102),(98,p 0x3262d431692a990730739468c41862083102),(589,p 0xc96b5113c73982108),(588,p 0x325ad444739c2108),(588,p 0x316b2239ce)] ?_
  decide +kernel

theorem step95077 : Forces 13 101 10 [3,1,0,9,7,5,0,0,6,8,0,2] [] Required := by
  refine priced 10002 [(333,p 0x3262d4316932a94730939441c834618830c2),(334,p 0x3262d4316932992730839439c834618830c2),(666,p 0x19316a18b49344739839ca1c318818c2)] ?_
  decide +kernel

theorem step95078 : Forces 13 101 10 [3,1,0,0,7,5,9,0,6,8,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step95079 : Forces 13 101 10 [3,1,0,0,7,5,0,9,6,8,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step95080 : Forces 13 101 10 [3,1,0,0,7,5,0,0,6,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46345 : Forces 13 101 9 [3,1,0,0,7,5,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step95075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95076⟩, step95077⟩, True.intro⟩, True.intro⟩, step95078⟩, step95079⟩, True.intro⟩, True.intro⟩, step95080⟩, True.intro⟩
  decide +kernel

theorem step95081 : Forces 13 101 10 [3,1,0,0,7,5,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step95082 : Forces 13 101 10 [3,1,9,0,7,5,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95083 : Forces 13 101 10 [3,1,0,9,7,5,0,0,6,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730939439c834618830c2),(834,p 0xa52839ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step243442 : Forces 13 101 12 [3,1,0,0,7,5,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243443 : Forces 13 101 12 [3,1,11,0,7,5,9,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398623 : Forces 13 101 14 [3,1,0,11,7,5,9,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398624 : Forces 13 101 14 [3,1,13,11,7,5,9,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step398625 : Forces 13 101 14 [3,1,0,11,7,5,9,13,6,0,8,2] [] Required := by
  refine priced 14 [(1,p 0x19314918a40a51c528c3c718830c2)] ?_
  decide +kernel

theorem step398626 : Forces 13 101 14 [3,1,0,11,7,5,9,0,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step339320 : Forces 13 101 13 [3,1,0,11,7,5,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step398623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398625⟩, True.intro⟩, step398626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243444 : Forces 13 101 12 [3,1,0,11,7,5,9,0,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step339320
  decide +kernel

theorem step398627 : Forces 13 101 14 [3,1,0,0,7,5,9,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398628 : Forces 13 101 14 [3,1,13,0,7,5,9,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step398629 : Forces 13 101 14 [3,1,0,13,7,5,9,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step398630 : Forces 13 101 14 [3,1,0,0,7,5,9,11,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step339321 : Forces 13 101 13 [3,1,0,0,7,5,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step398627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398628⟩, step398629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243445 : Forces 13 101 12 [3,1,0,0,7,5,9,11,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step339321
  decide +kernel

theorem step243446 : Forces 13 101 12 [3,1,0,0,7,5,9,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step159456 : Forces 13 101 11 [3,1,0,0,7,5,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step243442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243443⟩, step243444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243445⟩, True.intro⟩, step243446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95084 : Forces 13 101 10 [3,1,0,0,7,5,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159456
  decide +kernel

theorem step243447 : Forces 13 101 12 [3,1,0,0,7,5,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243448 : Forces 13 101 12 [3,1,11,0,7,5,0,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step243449 : Forces 13 101 12 [3,1,0,11,7,5,0,9,6,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step398631 : Forces 13 101 14 [3,1,0,0,7,5,11,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398632 : Forces 13 101 14 [3,1,13,0,7,5,11,9,6,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40a51c78c41862083102),(2308,p 0x5294)] ?_
  decide +kernel

theorem step398633 : Forces 13 101 14 [3,1,0,13,7,5,11,9,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step398634 : Forces 13 101 14 [3,1,0,0,7,5,11,9,6,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step339322 : Forces 13 101 13 [3,1,0,0,7,5,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step398631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398632⟩, step398633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243450 : Forces 13 101 12 [3,1,0,0,7,5,11,9,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step339322
  decide +kernel

theorem step398635 : Forces 13 101 14 [3,1,0,0,7,5,0,9,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398636 : Forces 13 101 14 [3,1,13,0,7,5,0,9,6,11,8,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step398637 : Forces 13 101 14 [3,1,0,13,7,5,0,9,6,11,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step398638 : Forces 13 101 14 [3,1,0,0,7,5,13,9,6,11,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step339323 : Forces 13 101 13 [3,1,0,0,7,5,0,9,6,11,8,2] [] Required := by
  refine splitGap ?_ step398635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398636⟩, step398637⟩, True.intro⟩, True.intro⟩, step398638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243451 : Forces 13 101 12 [3,1,0,0,7,5,0,9,6,11,8,2] [] Required := by
  refine advance 4 6 ?_ step339323
  decide +kernel

theorem step159457 : Forces 13 101 11 [3,1,0,0,7,5,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step243447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243448⟩, step243449⟩, True.intro⟩, True.intro⟩, step243450⟩, True.intro⟩, True.intro⟩, step243451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95085 : Forces 13 101 10 [3,1,0,0,7,5,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159457
  decide +kernel

theorem step95086 : Forces 13 101 10 [3,1,0,0,7,5,0,0,6,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46346 : Forces 13 101 9 [3,1,0,0,7,5,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step95081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95082⟩, step95083⟩, True.intro⟩, True.intro⟩, step95084⟩, step95085⟩, True.intro⟩, step95086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20326 : Forces 13 101 8 [3,1,0,0,7,5,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step46340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46341⟩, step46342⟩, True.intro⟩, True.intro⟩, step46343⟩, step46344⟩, True.intro⟩, step46345⟩, step46346⟩, True.intro⟩
  decide +kernel

theorem step46347 : Forces 13 101 9 [3,1,0,0,0,5,7,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step46348 : Forces 13 101 9 [3,1,8,0,0,5,7,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step46349 : Forces 13 101 9 [3,1,0,8,0,5,7,0,6,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step95087 : Forces 13 101 10 [3,1,0,0,8,5,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step95088 : Forces 13 101 10 [3,1,9,0,8,5,7,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step95089 : Forces 13 101 10 [3,1,0,9,8,5,7,0,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step95090 : Forces 13 101 10 [3,1,0,0,8,5,7,9,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step159458 : Forces 13 101 11 [3,1,0,0,8,5,7,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step159459 : Forces 13 101 11 [3,1,10,0,8,5,7,0,6,9,0,2] [] Required := by
  refine priced 3335 [(139,p 0x19316a18b499290714830a41478e41872083902),(1111,p 0x18b5884202108)] ?_
  decide +kernel

theorem step159460 : Forces 13 101 11 [3,1,0,10,8,5,7,0,6,9,0,2] [] Required := by
  refine priced 50 [(1,p 0x19316a18b499310718830a4144a083c718830c2),(6,p 0x64c5a862d24c941c420c24418820c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step159461 : Forces 13 101 11 [3,1,0,0,8,5,7,10,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step159462 : Forces 13 101 11 [3,1,0,0,8,5,7,0,6,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step95091 : Forces 13 101 10 [3,1,0,0,8,5,7,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step159458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159459⟩, step159460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159461⟩, True.intro⟩, True.intro⟩, step159462⟩, True.intro⟩
  decide +kernel

theorem step159463 : Forces 13 101 11 [3,1,0,0,8,5,7,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step159464 : Forces 13 101 11 [3,1,10,0,8,5,7,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159465 : Forces 13 101 11 [3,1,0,10,8,5,7,0,6,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a4992907128309414420834618830c2),(277,p 0x64c524c928389418420a34618830c2),(1945,p 0x5294)] ?_
  decide +kernel

theorem step159466 : Forces 13 101 11 [3,1,0,0,8,5,7,10,6,0,9,2] [] Required := by
  refine priced 9999 [(147,p 0x64c5246290314718a3133c718830c2),(1029,p 0x19314914a40d24418820c2),(589,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step159467 : Forces 13 101 11 [3,1,0,0,8,5,7,0,6,10,9,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step95092 : Forces 13 101 10 [3,1,0,0,8,5,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step159463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159464⟩, step159465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159466⟩, True.intro⟩, step159467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46350 : Forces 13 101 9 [3,1,0,0,8,5,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step95087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95088⟩, step95089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95090⟩, True.intro⟩, step95091⟩, step95092⟩, True.intro⟩
  decide +kernel

theorem step46351 : Forces 13 101 9 [3,1,0,0,0,5,7,8,6,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step95093 : Forces 13 101 10 [3,1,0,0,0,5,7,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step95094 : Forces 13 101 10 [3,1,9,0,0,5,7,0,6,8,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d431692a520e29062278c41862082902),(115,p 0x3262d431692a520e25062268841842082102),(1035,p 0x3262d431692a4a0e21061e68841842082102),(1034,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step95095 : Forces 13 101 10 [3,1,0,9,0,5,7,0,6,8,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step95096 : Forces 13 101 10 [3,1,0,0,9,5,7,0,6,8,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step95097 : Forces 13 101 10 [3,1,0,0,0,5,7,9,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step95098 : Forces 13 101 10 [3,1,0,0,0,5,7,0,6,8,9,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46352 : Forces 13 101 9 [3,1,0,0,0,5,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step95093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95094⟩, step95095⟩, step95096⟩, True.intro⟩, True.intro⟩, step95097⟩, True.intro⟩, True.intro⟩, step95098⟩, True.intro⟩
  decide +kernel

theorem step95099 : Forces 13 101 10 [3,1,0,0,0,5,7,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step95100 : Forces 13 101 10 [3,1,9,0,0,5,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95101 : Forces 13 101 10 [3,1,0,9,0,5,7,0,6,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step243452 : Forces 13 101 12 [3,1,0,0,9,5,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243453 : Forces 13 101 12 [3,1,11,0,9,5,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398639 : Forces 13 101 14 [3,1,0,11,9,5,7,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398640 : Forces 13 101 14 [3,1,13,11,9,5,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step398641 : Forces 13 101 14 [3,1,0,11,9,5,7,13,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step398642 : Forces 13 101 14 [3,1,0,11,9,5,7,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step339324 : Forces 13 101 13 [3,1,0,11,9,5,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step398639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398641⟩, True.intro⟩, step398642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243454 : Forces 13 101 12 [3,1,0,11,9,5,7,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step339324
  decide +kernel

theorem step243455 : Forces 13 101 12 [3,1,0,0,9,5,7,11,6,0,8,2] [] Required := by
  refine priced 9999 [(476,p 0xc98a48c520628e314614a2933c718838c2),(476,p 0xc94a48b1c318818c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step243456 : Forces 13 101 12 [3,1,0,0,9,5,7,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step159468 : Forces 13 101 11 [3,1,0,0,9,5,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step243452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243453⟩, step243454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243455⟩, True.intro⟩, step243456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95102 : Forces 13 101 10 [3,1,0,0,9,5,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159468
  decide +kernel

theorem step95103 : Forces 13 101 10 [3,1,0,0,0,5,7,9,6,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95104 : Forces 13 101 10 [3,1,0,0,0,5,7,0,6,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46353 : Forces 13 101 9 [3,1,0,0,0,5,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step95099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95100⟩, step95101⟩, step95102⟩, True.intro⟩, True.intro⟩, step95103⟩, True.intro⟩, step95104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20327 : Forces 13 101 8 [3,1,0,0,0,5,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step46347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46348⟩, step46349⟩, step46350⟩, True.intro⟩, True.intro⟩, step46351⟩, True.intro⟩, step46352⟩, step46353⟩, True.intro⟩
  decide +kernel

theorem step46354 : Forces 13 101 9 [3,1,0,0,0,5,0,7,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46355 : Forces 13 101 9 [3,1,8,0,0,5,0,7,6,0,0,2] [] Required := by
  refine priced 10003 [(492,p 0x659314918a41528e62668c41862083102),(164,p 0x659314916a41324e61e68841842082102),(82,p 0x659314914a41324e61e58841842082102),(82,p 0x659294914a41324e61e58841842082102),(82,p 0x659294914a41320e61a58841842082102),(1885,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step46356 : Forces 13 101 9 [3,1,0,8,0,5,0,7,6,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step46357 : Forces 13 101 9 [3,1,0,0,8,5,0,7,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step46358 : Forces 13 101 9 [3,1,0,0,0,5,8,7,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step46359 : Forces 13 101 9 [3,1,0,0,0,5,0,7,6,8,0,2] [] Required := by
  refine priced 10000 [(312,p 0x64c5a862d231682a51cc4cd34618830c2),(313,p 0x64c5a862d231682a49cc44d2c518820c2),(625,p 0x64c5a862d231682641cc3cd24418820c2)] ?_
  decide +kernel

theorem step95105 : Forces 13 101 10 [3,1,0,0,0,5,0,7,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95106 : Forces 13 101 10 [3,1,9,0,0,5,0,7,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step243457 : Forces 13 101 12 [3,1,0,9,0,5,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step430122 : Forces 13 101 15 [3,1,11,9,0,5,0,7,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step430123 : Forces 13 101 15 [3,1,11,9,14,5,0,7,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step430124 : Forces 13 101 15 [3,1,11,9,0,5,14,7,6,0,8,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step430125 : Forces 13 101 15 [3,1,11,9,0,5,0,7,6,14,8,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step398643 : Forces 13 101 14 [3,1,11,9,0,5,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step430122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430123⟩, True.intro⟩, step430124⟩, True.intro⟩, True.intro⟩, step430125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339325 : Forces 13 101 13 [3,1,11,9,0,5,0,7,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step398643
  decide +kernel

theorem step243458 : Forces 13 101 12 [3,1,11,9,0,5,0,7,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step339325
  decide +kernel

theorem step243459 : Forces 13 101 12 [3,1,0,9,11,5,0,7,6,0,8,2] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520a94730939441c834618830c2),(257,p 0xc98a48c520a92730839439c834618828c2),(513,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step243460 : Forces 13 101 12 [3,1,0,9,0,5,11,7,6,0,8,2] [] Required := by
  refine priced 9996 [(79,p 0xc98a48c520628e314626494834618830c2),(238,p 0xc98a48c520528e294626414834618830c2),(1032,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step243461 : Forces 13 101 12 [3,1,0,9,0,5,0,7,6,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159469 : Forces 13 101 11 [3,1,0,9,0,5,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step243457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243458⟩, True.intro⟩, step243459⟩, True.intro⟩, step243460⟩, True.intro⟩, True.intro⟩, step243461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95107 : Forces 13 101 10 [3,1,0,9,0,5,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159469
  decide +kernel

theorem step243462 : Forces 13 101 12 [3,1,0,0,9,5,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243463 : Forces 13 101 12 [3,1,11,0,9,5,0,7,6,0,8,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step243464 : Forces 13 101 12 [3,1,0,11,9,5,0,7,6,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step243465 : Forces 13 101 12 [3,1,0,0,9,5,11,7,6,0,8,2] [] Required := by
  refine priced 9999 [(476,p 0x64c52462902d4714a31134618830c2),(476,p 0x19314916a40d24418820c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step243466 : Forces 13 101 12 [3,1,0,0,9,5,0,7,6,11,8,2] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step159470 : Forces 13 101 11 [3,1,0,0,9,5,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step243462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243463⟩, step243464⟩, True.intro⟩, True.intro⟩, step243465⟩, True.intro⟩, True.intro⟩, step243466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95108 : Forces 13 101 10 [3,1,0,0,9,5,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159470
  decide +kernel

theorem step95109 : Forces 13 101 10 [3,1,0,0,0,5,9,7,6,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95110 : Forces 13 101 10 [3,1,0,0,0,5,0,7,6,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46360 : Forces 13 101 9 [3,1,0,0,0,5,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step95105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95106⟩, step95107⟩, step95108⟩, True.intro⟩, step95109⟩, True.intro⟩, True.intro⟩, step95110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20328 : Forces 13 101 8 [3,1,0,0,0,5,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step46354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46355⟩, step46356⟩, step46357⟩, True.intro⟩, step46358⟩, True.intro⟩, True.intro⟩, step46359⟩, step46360⟩, True.intro⟩
  decide +kernel

theorem step46361 : Forces 13 101 9 [3,1,0,0,0,5,0,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46362 : Forces 13 101 9 [3,1,8,0,0,5,0,0,6,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d255320e61e68841842082102)] ?_
  decide +kernel

theorem step46363 : Forces 13 101 9 [3,1,0,8,0,5,0,0,6,7,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step46364 : Forces 13 101 9 [3,1,0,0,8,5,0,0,6,7,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step46365 : Forces 13 101 9 [3,1,0,0,0,5,8,0,6,7,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step46366 : Forces 13 101 9 [3,1,0,0,0,5,0,8,6,7,0,2] [] Required := by
  refine priced 10000 [(312,p 0x64c5a862d231682a51cc4cd34618830c2),(313,p 0x64c5a862d231682a49cc44d2c518820c2),(625,p 0x64c5a862d231682641cc3cd24418820c2)] ?_
  decide +kernel

theorem step46367 : Forces 13 101 9 [3,1,0,0,0,5,0,0,6,7,8,2] [] Required := by
  refine priced 6 [(1,p 0xaa641cc3cd24418820c2)] ?_
  decide +kernel

theorem step20329 : Forces 13 101 8 [3,1,0,0,0,5,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step46361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46362⟩, step46363⟩, step46364⟩, True.intro⟩, step46365⟩, step46366⟩, True.intro⟩, True.intro⟩, step46367⟩, True.intro⟩
  decide +kernel

end Pure13L101
