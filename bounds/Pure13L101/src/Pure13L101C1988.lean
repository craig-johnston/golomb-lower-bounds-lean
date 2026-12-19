import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47070 : Forces 13 101 9 [3,1,0,0,6,0,0,0,7,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47071 : Forces 13 101 9 [3,1,8,0,6,0,0,0,7,5,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step47072 : Forces 13 101 9 [3,1,0,8,6,0,0,0,7,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a862d26554c8314398834618828c2),(1,p 0x64c5a862d265544731439882c518828c2),(2,p 0x316b1e318c)] ?_
  decide +kernel

theorem step96557 : Forces 13 101 10 [3,1,0,0,6,8,0,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step96558 : Forces 13 101 10 [3,1,9,0,6,8,0,0,7,5,0,2] [] Required := by
  refine priced 9999 [(588,p 0x3262d4316932a94730939478c41862083102),(98,p 0x3262d431692a990730739468c41862083102),(589,p 0xc96b5113c73982108),(588,p 0x325ad444739c2108),(588,p 0x316b2239ce)] ?_
  decide +kernel

theorem step96559 : Forces 13 101 10 [3,1,0,9,6,8,0,0,7,5,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d4316932a92730939439c834618830c2),(143,p 0x3262d4316932a92730839439c834618828c2),(285,p 0x3262d431692a990730739439c824418820c2),(1000,p 0x19316a18b4954c739839ca24418818c2)] ?_
  decide +kernel

theorem step161501 : Forces 13 101 11 [3,1,0,0,6,8,9,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161502 : Forces 13 101 11 [3,1,10,0,6,8,9,0,7,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step161503 : Forces 13 101 11 [3,1,0,10,6,8,9,0,7,5,0,2] [] Required := by
  refine priced 10001 [(556,p 0xc98b50c5a4c948389418420a2c518828c2),(370,p 0x64c5a862d254941c420c2c518828c2),(555,p 0x3262d4316926420e1c318818c2)] ?_
  decide +kernel

theorem step161504 : Forces 13 101 11 [3,1,0,0,6,8,9,10,7,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step161505 : Forces 13 101 11 [3,1,0,0,6,8,9,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step96560 : Forces 13 101 10 [3,1,0,0,6,8,9,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step161501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161502⟩, step161503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161504⟩, True.intro⟩, True.intro⟩, step161505⟩, True.intro⟩
  decide +kernel

theorem step96561 : Forces 13 101 10 [3,1,0,0,6,8,0,9,7,5,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step96562 : Forces 13 101 10 [3,1,0,0,6,8,0,0,7,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step47073 : Forces 13 101 9 [3,1,0,0,6,8,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step96557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96558⟩, step96559⟩, True.intro⟩, True.intro⟩, step96560⟩, step96561⟩, True.intro⟩, True.intro⟩, step96562⟩, True.intro⟩
  decide +kernel

theorem step96563 : Forces 13 101 10 [3,1,0,0,6,0,8,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96564 : Forces 13 101 10 [3,1,9,0,6,0,8,0,7,5,0,2] [] Required := by
  refine priced 10003 [(536,p 0x3262d431692a520e4c831468a41852082902),(893,p 0x3262d431692a4a0e3c731458841842082102),(714,p 0xc5ac42103c63142108)] ?_
  decide +kernel

theorem step96565 : Forces 13 101 10 [3,1,0,9,6,0,8,0,7,5,0,2] [] Required := by
  refine priced 10001 [(476,p 0x3262d4316932520e4c831439882c518828c2),(476,p 0x3262d431692a520e44731439882c518828c2),(477,p 0x3262d4316926420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step161506 : Forces 13 101 11 [3,1,0,0,6,9,8,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161507 : Forces 13 101 11 [3,1,10,0,6,9,8,0,7,5,0,2] [] Required := by
  refine priced 9999 [(645,p 0x19316a18b499290714830941478c41862083102),(1613,p 0xc96b5084202108)] ?_
  decide +kernel

theorem step161508 : Forces 13 101 11 [3,1,0,10,6,9,8,0,7,5,0,2] [] Required := by
  refine priced 10001 [(556,p 0xc98b50c5a4c948389418420a2c518828c2),(370,p 0x64c5a862d254941c420c2c518828c2),(555,p 0x3262d4316926420e1c318818c2)] ?_
  decide +kernel

theorem step161509 : Forces 13 101 11 [3,1,0,0,6,9,8,10,7,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step161510 : Forces 13 101 11 [3,1,0,0,6,9,8,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step96566 : Forces 13 101 10 [3,1,0,0,6,9,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step161506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161507⟩, step161508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161509⟩, True.intro⟩, True.intro⟩, step161510⟩, True.intro⟩
  decide +kernel

theorem step96567 : Forces 13 101 10 [3,1,0,0,6,0,8,9,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step96568 : Forces 13 101 10 [3,1,0,0,6,0,8,0,7,5,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d24418818c2)] ?_
  decide +kernel

theorem step47074 : Forces 13 101 9 [3,1,0,0,6,0,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step96563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96564⟩, step96565⟩, True.intro⟩, step96566⟩, True.intro⟩, step96567⟩, True.intro⟩, True.intro⟩, step96568⟩, True.intro⟩
  decide +kernel

theorem step47075 : Forces 13 101 9 [3,1,0,0,6,0,0,8,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step47076 : Forces 13 101 9 [3,1,0,0,6,0,0,0,7,5,8,2] [] Required := by
  refine priced 5 [(1,p 0xaa678e628d24418818c2)] ?_
  decide +kernel

theorem step20521 : Forces 13 101 8 [3,1,0,0,6,0,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step47070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47071⟩, step47072⟩, True.intro⟩, step47073⟩, step47074⟩, step47075⟩, True.intro⟩, True.intro⟩, step47076⟩, True.intro⟩
  decide +kernel

theorem step47077 : Forces 13 101 9 [3,1,0,0,6,0,0,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47078 : Forces 13 101 9 [3,1,8,0,6,0,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47079 : Forces 13 101 9 [3,1,0,8,6,0,0,0,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step47080 : Forces 13 101 9 [3,1,0,0,6,8,0,0,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step161511 : Forces 13 101 11 [3,1,0,0,6,0,8,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step161512 : Forces 13 101 11 [3,1,10,0,6,0,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246607 : Forces 13 101 12 [3,1,0,10,6,0,8,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246608 : Forces 13 101 12 [3,1,11,10,6,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step246609 : Forces 13 101 12 [3,1,0,10,6,11,8,0,0,5,7,2] [] Required := by
  refine priced 2 [(1,p 0x55121070e18c4)] ?_
  decide +kernel

theorem step400787 : Forces 13 101 14 [3,1,0,10,6,0,8,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400788 : Forces 13 101 14 [3,1,13,10,6,0,8,11,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400789 : Forces 13 101 14 [3,1,0,10,6,13,8,11,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step400790 : Forces 13 101 14 [3,1,0,10,6,0,8,11,13,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step342785 : Forces 13 101 13 [3,1,0,10,6,0,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step400787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400788⟩, True.intro⟩, True.intro⟩, step400789⟩, True.intro⟩, True.intro⟩, step400790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246610 : Forces 13 101 12 [3,1,0,10,6,0,8,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342785
  decide +kernel

theorem step246611 : Forces 13 101 12 [3,1,0,10,6,0,8,0,11,5,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161513 : Forces 13 101 11 [3,1,0,10,6,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step246607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246608⟩, True.intro⟩, True.intro⟩, step246609⟩, True.intro⟩, step246610⟩, step246611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161514 : Forces 13 101 11 [3,1,0,0,6,10,8,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step246612 : Forces 13 101 12 [3,1,0,0,6,0,8,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step246613 : Forces 13 101 12 [3,1,11,0,6,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400791 : Forces 13 101 14 [3,1,0,11,6,0,8,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400792 : Forces 13 101 14 [3,1,13,11,6,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443916 : Forces 13 101 16 [3,1,0,11,6,13,8,10,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443917 : Forces 13 101 16 [3,1,15,11,6,13,8,10,0,5,7,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step443918 : Forces 13 101 16 [3,1,0,11,6,13,8,10,15,5,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step430896 : Forces 13 101 15 [3,1,0,11,6,13,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step443916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400793 : Forces 13 101 14 [3,1,0,11,6,13,8,10,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430896
  decide +kernel

theorem step400794 : Forces 13 101 14 [3,1,0,11,6,0,8,10,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step342786 : Forces 13 101 13 [3,1,0,11,6,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step400791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400792⟩, True.intro⟩, True.intro⟩, step400793⟩, True.intro⟩, True.intro⟩, step400794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246614 : Forces 13 101 12 [3,1,0,11,6,0,8,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342786
  decide +kernel

theorem step246615 : Forces 13 101 12 [3,1,0,0,6,11,8,10,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step246616 : Forces 13 101 12 [3,1,0,0,6,0,8,10,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step161515 : Forces 13 101 11 [3,1,0,0,6,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step246612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246613⟩, step246614⟩, True.intro⟩, step246615⟩, True.intro⟩, True.intro⟩, step246616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161516 : Forces 13 101 11 [3,1,0,0,6,0,8,0,10,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96569 : Forces 13 101 10 [3,1,0,0,6,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step161511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161512⟩, step161513⟩, True.intro⟩, step161514⟩, True.intro⟩, step161515⟩, step161516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47081 : Forces 13 101 9 [3,1,0,0,6,0,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96569
  decide +kernel

theorem step161517 : Forces 13 101 11 [3,1,0,0,6,0,0,8,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step161518 : Forces 13 101 11 [3,1,10,0,6,0,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246617 : Forces 13 101 12 [3,1,0,10,6,0,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step246618 : Forces 13 101 12 [3,1,11,10,6,0,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400795 : Forces 13 101 14 [3,1,0,10,6,11,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400796 : Forces 13 101 14 [3,1,13,10,6,11,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443919 : Forces 13 101 16 [3,1,0,10,6,11,13,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443920 : Forces 13 101 16 [3,1,15,10,6,11,13,8,0,5,7,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step443921 : Forces 13 101 16 [3,1,0,10,6,11,13,8,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step430897 : Forces 13 101 15 [3,1,0,10,6,11,13,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step443919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400797 : Forces 13 101 14 [3,1,0,10,6,11,13,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430897
  decide +kernel

theorem step400798 : Forces 13 101 14 [3,1,0,10,6,11,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step342787 : Forces 13 101 13 [3,1,0,10,6,11,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400797⟩, True.intro⟩, step400798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246619 : Forces 13 101 12 [3,1,0,10,6,11,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342787
  decide +kernel

theorem step400799 : Forces 13 101 14 [3,1,0,10,6,0,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400800 : Forces 13 101 14 [3,1,13,10,6,0,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400801 : Forces 13 101 14 [3,1,0,10,6,13,11,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step400802 : Forces 13 101 14 [3,1,0,10,6,0,11,8,13,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step342788 : Forces 13 101 13 [3,1,0,10,6,0,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400800⟩, True.intro⟩, True.intro⟩, step400801⟩, True.intro⟩, True.intro⟩, step400802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246620 : Forces 13 101 12 [3,1,0,10,6,0,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342788
  decide +kernel

theorem step246621 : Forces 13 101 12 [3,1,0,10,6,0,0,8,11,5,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161519 : Forces 13 101 11 [3,1,0,10,6,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step246617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246618⟩, True.intro⟩, True.intro⟩, step246619⟩, step246620⟩, True.intro⟩, step246621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246622 : Forces 13 101 12 [3,1,0,0,6,10,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step246623 : Forces 13 101 12 [3,1,11,0,6,10,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400803 : Forces 13 101 14 [3,1,0,11,6,10,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400804 : Forces 13 101 14 [3,1,13,11,6,10,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443922 : Forces 13 101 16 [3,1,0,11,6,10,13,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443923 : Forces 13 101 16 [3,1,15,11,6,10,13,8,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step443924 : Forces 13 101 16 [3,1,0,11,6,10,13,8,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step430898 : Forces 13 101 15 [3,1,0,11,6,10,13,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step443922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400805 : Forces 13 101 14 [3,1,0,11,6,10,13,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430898
  decide +kernel

theorem step400806 : Forces 13 101 14 [3,1,0,11,6,10,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step342789 : Forces 13 101 13 [3,1,0,11,6,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400805⟩, True.intro⟩, step400806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246624 : Forces 13 101 12 [3,1,0,11,6,10,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342789
  decide +kernel

theorem step400807 : Forces 13 101 14 [3,1,0,0,6,10,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step400808 : Forces 13 101 14 [3,1,13,0,6,10,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400809 : Forces 13 101 14 [3,1,0,13,6,10,11,8,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step400810 : Forces 13 101 14 [3,1,0,0,6,10,11,8,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step342790 : Forces 13 101 13 [3,1,0,0,6,10,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400808⟩, step400809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246625 : Forces 13 101 12 [3,1,0,0,6,10,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342790
  decide +kernel

theorem step246626 : Forces 13 101 12 [3,1,0,0,6,10,0,8,11,5,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161520 : Forces 13 101 11 [3,1,0,0,6,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step246622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246623⟩, step246624⟩, True.intro⟩, True.intro⟩, step246625⟩, True.intro⟩, step246626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246627 : Forces 13 101 12 [3,1,0,0,6,0,10,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step246628 : Forces 13 101 12 [3,1,11,0,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400811 : Forces 13 101 14 [3,1,0,11,6,0,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400812 : Forces 13 101 14 [3,1,13,11,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443925 : Forces 13 101 16 [3,1,0,11,6,13,10,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443926 : Forces 13 101 16 [3,1,15,11,6,13,10,8,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step443927 : Forces 13 101 16 [3,1,0,11,6,13,10,8,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step430899 : Forces 13 101 15 [3,1,0,11,6,13,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step443925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400813 : Forces 13 101 14 [3,1,0,11,6,13,10,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430899
  decide +kernel

theorem step400814 : Forces 13 101 14 [3,1,0,11,6,0,10,8,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step342791 : Forces 13 101 13 [3,1,0,11,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400812⟩, True.intro⟩, True.intro⟩, step400813⟩, True.intro⟩, True.intro⟩, step400814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246629 : Forces 13 101 12 [3,1,0,11,6,0,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342791
  decide +kernel

theorem step400815 : Forces 13 101 14 [3,1,0,0,6,11,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step400816 : Forces 13 101 14 [3,1,13,0,6,11,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443928 : Forces 13 101 16 [3,1,0,13,6,11,10,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443929 : Forces 13 101 16 [3,1,15,13,6,11,10,8,0,5,7,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step443930 : Forces 13 101 16 [3,1,0,13,6,11,10,8,15,5,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step430900 : Forces 13 101 15 [3,1,0,13,6,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step443928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400817 : Forces 13 101 14 [3,1,0,13,6,11,10,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430900
  decide +kernel

theorem step400818 : Forces 13 101 14 [3,1,0,0,6,11,10,8,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step342792 : Forces 13 101 13 [3,1,0,0,6,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400816⟩, step400817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246630 : Forces 13 101 12 [3,1,0,0,6,11,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342792
  decide +kernel

theorem step246631 : Forces 13 101 12 [3,1,0,0,6,0,10,8,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step161521 : Forces 13 101 11 [3,1,0,0,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step246627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246628⟩, step246629⟩, True.intro⟩, step246630⟩, True.intro⟩, True.intro⟩, step246631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161522 : Forces 13 101 11 [3,1,0,0,6,0,0,8,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96570 : Forces 13 101 10 [3,1,0,0,6,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step161517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161518⟩, step161519⟩, True.intro⟩, step161520⟩, step161521⟩, True.intro⟩, step161522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47082 : Forces 13 101 9 [3,1,0,0,6,0,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96570
  decide +kernel

theorem step47083 : Forces 13 101 9 [3,1,0,0,6,0,0,0,8,5,7,2] [] Required := by
  refine priced 5 [(1,p 0xaa678e628d24418818c2)] ?_
  decide +kernel

theorem step20522 : Forces 13 101 8 [3,1,0,0,6,0,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step47077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47078⟩, step47079⟩, True.intro⟩, step47080⟩, step47081⟩, step47082⟩, step47083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20523 : Forces 13 101 8 [3,1,0,0,0,6,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20524 : Forces 13 101 8 [3,1,7,0,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 10001 [(417,p 0xc98b51965528e62278c41862083102),(46,p 0xc98b51965524e62278c41862083102),(231,p 0xc98b51555120e61e58841842082102),(139,p 0xc98b51555120e61a58841842082102),(232,p 0xc98b5154d120e61a58841842082102),(370,p 0xc98b5154d11ce61a2108),(602,p 0xc98b51544f1ce61a2108)] ?_
  decide +kernel

theorem step47084 : Forces 13 101 9 [3,1,0,7,0,6,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47085 : Forces 13 101 9 [3,1,8,7,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step96571 : Forces 13 101 10 [3,1,0,7,8,6,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step96572 : Forces 13 101 10 [3,1,9,7,8,6,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step96573 : Forces 13 101 10 [3,1,0,7,8,6,9,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step96574 : Forces 13 101 10 [3,1,0,7,8,6,0,9,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96575 : Forces 13 101 10 [3,1,0,7,8,6,0,0,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step96576 : Forces 13 101 10 [3,1,0,7,8,6,0,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step47086 : Forces 13 101 9 [3,1,0,7,8,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96573⟩, step96574⟩, step96575⟩, True.intro⟩, step96576⟩, True.intro⟩
  decide +kernel

theorem step96577 : Forces 13 101 10 [3,1,0,7,0,6,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step96578 : Forces 13 101 10 [3,1,9,7,0,6,8,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step161523 : Forces 13 101 11 [3,1,0,7,9,6,8,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step161524 : Forces 13 101 11 [3,1,10,7,9,6,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step161525 : Forces 13 101 11 [3,1,0,7,9,6,8,10,0,5,0,2] [] Required := by
  refine priced 11 [(1,p 0x64c5a8c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step161526 : Forces 13 101 11 [3,1,0,7,9,6,8,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step161527 : Forces 13 101 11 [3,1,0,7,9,6,8,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96579 : Forces 13 101 10 [3,1,0,7,9,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step161523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161525⟩, step161526⟩, True.intro⟩, step161527⟩, True.intro⟩
  decide +kernel

theorem step161528 : Forces 13 101 11 [3,1,0,7,0,6,8,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161529 : Forces 13 101 11 [3,1,10,7,0,6,8,9,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step161530 : Forces 13 101 11 [3,1,0,7,10,6,8,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step161531 : Forces 13 101 11 [3,1,0,7,0,6,8,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step161532 : Forces 13 101 11 [3,1,0,7,0,6,8,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step96580 : Forces 13 101 10 [3,1,0,7,0,6,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step161528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161529⟩, True.intro⟩, step161530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161531⟩, True.intro⟩, step161532⟩, True.intro⟩
  decide +kernel

theorem step96581 : Forces 13 101 10 [3,1,0,7,0,6,8,0,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step96582 : Forces 13 101 10 [3,1,0,7,0,6,8,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step47087 : Forces 13 101 9 [3,1,0,7,0,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96578⟩, True.intro⟩, step96579⟩, True.intro⟩, True.intro⟩, step96580⟩, step96581⟩, True.intro⟩, step96582⟩, True.intro⟩
  decide +kernel

theorem step96583 : Forces 13 101 10 [3,1,0,7,0,6,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96584 : Forces 13 101 10 [3,1,9,7,0,6,0,8,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step96585 : Forces 13 101 10 [3,1,0,7,9,6,0,8,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step161533 : Forces 13 101 11 [3,1,0,7,0,6,9,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161534 : Forces 13 101 11 [3,1,10,7,0,6,9,8,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step161535 : Forces 13 101 11 [3,1,0,7,10,6,9,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step161536 : Forces 13 101 11 [3,1,0,7,0,6,9,8,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161537 : Forces 13 101 11 [3,1,0,7,0,6,9,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step96586 : Forces 13 101 10 [3,1,0,7,0,6,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step161533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161534⟩, True.intro⟩, step161535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161536⟩, True.intro⟩, step161537⟩, True.intro⟩
  decide +kernel

theorem step96587 : Forces 13 101 10 [3,1,0,7,0,6,0,8,9,5,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step161538 : Forces 13 101 11 [3,1,0,7,0,6,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161539 : Forces 13 101 11 [3,1,10,7,0,6,0,8,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161540 : Forces 13 101 11 [3,1,0,7,10,6,0,8,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step161541 : Forces 13 101 11 [3,1,0,7,0,6,10,8,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step161542 : Forces 13 101 11 [3,1,0,7,0,6,0,8,10,5,9,2] [] Required := by
  refine priced 10002 [(1111,p 0x1320e61e314824418820c2),(556,p 0x111ce61e314824418820c2),(1111,p 0x739c294a)] ?_
  decide +kernel

theorem step96588 : Forces 13 101 10 [3,1,0,7,0,6,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step161538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161539⟩, True.intro⟩, step161540⟩, True.intro⟩, step161541⟩, True.intro⟩, step161542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47088 : Forces 13 101 9 [3,1,0,7,0,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step96583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96584⟩, True.intro⟩, step96585⟩, True.intro⟩, step96586⟩, True.intro⟩, step96587⟩, True.intro⟩, step96588⟩, True.intro⟩
  decide +kernel

theorem step47089 : Forces 13 101 9 [3,1,0,7,0,6,0,0,8,5,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step96589 : Forces 13 101 10 [3,1,0,7,0,6,0,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96590 : Forces 13 101 10 [3,1,9,7,0,6,0,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step96591 : Forces 13 101 10 [3,1,0,7,9,6,0,0,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step96592 : Forces 13 101 10 [3,1,0,7,0,6,9,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step246632 : Forces 13 101 12 [3,1,0,7,0,6,0,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246633 : Forces 13 101 12 [3,1,11,7,0,6,0,9,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342793 : Forces 13 101 13 [3,1,0,7,11,6,0,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342794 : Forces 13 101 13 [3,1,12,7,11,6,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342795 : Forces 13 101 13 [3,1,0,7,11,6,12,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step342796 : Forces 13 101 13 [3,1,0,7,11,6,0,9,12,5,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step246634 : Forces 13 101 12 [3,1,0,7,11,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step342793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342795⟩, True.intro⟩, step342796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342797 : Forces 13 101 13 [3,1,0,7,0,6,11,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342798 : Forces 13 101 13 [3,1,12,7,0,6,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430901 : Forces 13 101 15 [3,1,0,7,12,6,11,9,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430902 : Forces 13 101 15 [3,1,14,7,12,6,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430903 : Forces 13 101 15 [3,1,0,7,12,6,11,9,14,5,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step400819 : Forces 13 101 14 [3,1,0,7,12,6,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step430901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342799 : Forces 13 101 13 [3,1,0,7,12,6,11,9,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400819
  decide +kernel

theorem step342800 : Forces 13 101 13 [3,1,0,7,0,6,11,9,12,5,8,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step246635 : Forces 13 101 12 [3,1,0,7,0,6,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step342797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342798⟩, True.intro⟩, step342799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246636 : Forces 13 101 12 [3,1,0,7,0,6,0,9,11,5,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step161543 : Forces 13 101 11 [3,1,0,7,0,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step246632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246633⟩, True.intro⟩, step246634⟩, True.intro⟩, step246635⟩, True.intro⟩, step246636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96593 : Forces 13 101 10 [3,1,0,7,0,6,0,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161543
  decide +kernel

theorem step96594 : Forces 13 101 10 [3,1,0,7,0,6,0,0,9,5,8,2] [] Required := by
  refine priced 10001 [(179,p 0x65520e61e39482c518820c2),(1071,p 0x55320e61e314824418820c2),(357,p 0x4d11ce61a314824418820c2),(893,p 0x111ce7162948)] ?_
  decide +kernel

theorem step47090 : Forces 13 101 9 [3,1,0,7,0,6,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step96589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96590⟩, True.intro⟩, step96591⟩, True.intro⟩, step96592⟩, step96593⟩, step96594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20525 : Forces 13 101 8 [3,1,0,7,0,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47085⟩, True.intro⟩, step47086⟩, True.intro⟩, step47087⟩, step47088⟩, step47089⟩, True.intro⟩, step47090⟩, True.intro⟩
  decide +kernel

theorem step47091 : Forces 13 101 9 [3,1,0,0,7,6,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step47092 : Forces 13 101 9 [3,1,8,0,7,6,0,0,0,5,0,2] [] Required := by
  refine priced 10004 [(698,p 0x64c5a8cb2a92730839478c41862083102),(930,p 0x3262d45513c73982108),(349,p 0x316b2689e39cc),(116,p 0x9a239ce),(349,p 0x2239ce)] ?_
  decide +kernel

theorem step96595 : Forces 13 101 10 [3,1,0,8,7,6,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step96596 : Forces 13 101 10 [3,1,9,8,7,6,0,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step96597 : Forces 13 101 10 [3,1,0,8,7,6,9,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step96598 : Forces 13 101 10 [3,1,0,8,7,6,0,9,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96599 : Forces 13 101 10 [3,1,0,8,7,6,0,0,9,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d4316932a92730839439c834618830c2),(834,p 0x64c5a889e39cc)] ?_
  decide +kernel

theorem step161544 : Forces 13 101 11 [3,1,0,8,7,6,0,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step161545 : Forces 13 101 11 [3,1,10,8,7,6,0,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161546 : Forces 13 101 11 [3,1,0,8,7,6,10,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step161547 : Forces 13 101 11 [3,1,0,8,7,6,0,10,0,5,9,2] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step161548 : Forces 13 101 11 [3,1,0,8,7,6,0,0,10,5,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step96600 : Forces 13 101 10 [3,1,0,8,7,6,0,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step161544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161546⟩, step161547⟩, step161548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47093 : Forces 13 101 9 [3,1,0,8,7,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96597⟩, step96598⟩, step96599⟩, True.intro⟩, step96600⟩, True.intro⟩
  decide +kernel

theorem step96601 : Forces 13 101 10 [3,1,0,0,7,6,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step96602 : Forces 13 101 10 [3,1,9,0,7,6,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step96603 : Forces 13 101 10 [3,1,0,9,7,6,8,0,0,5,0,2] [] Required := by
  refine priced 10000 [(444,p 0x3262d46592907148309414420834618830c2),(334,p 0xc98b51954841c420c24418818c2),(1000,p 0x64c5a8aa2420e1c318818c2),(111,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step96604 : Forces 13 101 10 [3,1,0,0,7,6,8,9,0,5,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a05a4e292612929134618830c2),(541,p 0x64c5a8a94940d24418818c2),(811,p 0x64c5a8a92940d1c318818c2),(540,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step96605 : Forces 13 101 10 [3,1,0,0,7,6,8,0,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step96606 : Forces 13 101 10 [3,1,0,0,7,6,8,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step47094 : Forces 13 101 9 [3,1,0,0,7,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96602⟩, step96603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96604⟩, step96605⟩, True.intro⟩, step96606⟩, True.intro⟩
  decide +kernel

theorem step96607 : Forces 13 101 10 [3,1,0,0,7,6,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step96608 : Forces 13 101 10 [3,1,9,0,7,6,0,8,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step96609 : Forces 13 101 10 [3,1,0,9,7,6,0,8,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96610 : Forces 13 101 10 [3,1,0,0,7,6,9,8,0,5,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a05a4e292612929134618830c2),(541,p 0x64c5a8a94940d24418818c2),(811,p 0x64c5a8a92940d1c318818c2),(540,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step96611 : Forces 13 101 10 [3,1,0,0,7,6,0,8,9,5,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step161549 : Forces 13 101 11 [3,1,0,0,7,6,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step161550 : Forces 13 101 11 [3,1,10,0,7,6,0,8,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342801 : Forces 13 101 13 [3,1,0,10,7,6,0,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342802 : Forces 13 101 13 [3,1,12,10,7,6,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443931 : Forces 13 101 16 [3,1,0,10,7,6,12,8,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443932 : Forces 13 101 16 [3,1,15,10,7,6,12,8,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443933 : Forces 13 101 16 [3,1,0,10,7,6,12,8,15,5,9,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step430904 : Forces 13 101 15 [3,1,0,10,7,6,12,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step443931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400820 : Forces 13 101 14 [3,1,0,10,7,6,12,8,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step430904
  decide +kernel

theorem step342803 : Forces 13 101 13 [3,1,0,10,7,6,12,8,0,5,9,2] [] Required := by
  refine advance 4 6 ?_ step400820
  decide +kernel

theorem step342804 : Forces 13 101 13 [3,1,0,10,7,6,0,8,12,5,9,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246637 : Forces 13 101 12 [3,1,0,10,7,6,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step342801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342803⟩, True.intro⟩, step342804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161551 : Forces 13 101 11 [3,1,0,10,7,6,0,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246637
  decide +kernel

theorem step161552 : Forces 13 101 11 [3,1,0,0,7,6,10,8,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step161553 : Forces 13 101 11 [3,1,0,0,7,6,0,8,10,5,9,2] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step96612 : Forces 13 101 10 [3,1,0,0,7,6,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step161549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161550⟩, step161551⟩, True.intro⟩, True.intro⟩, step161552⟩, True.intro⟩, step161553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47095 : Forces 13 101 9 [3,1,0,0,7,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step96607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96608⟩, step96609⟩, True.intro⟩, True.intro⟩, step96610⟩, True.intro⟩, step96611⟩, True.intro⟩, step96612⟩, True.intro⟩
  decide +kernel

theorem step47096 : Forces 13 101 9 [3,1,0,0,7,6,0,0,8,5,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step47097 : Forces 13 101 9 [3,1,0,0,7,6,0,0,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step20526 : Forces 13 101 8 [3,1,0,0,7,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47092⟩, step47093⟩, True.intro⟩, True.intro⟩, step47094⟩, step47095⟩, step47096⟩, True.intro⟩, step47097⟩, True.intro⟩
  decide +kernel

end Pure13L101
