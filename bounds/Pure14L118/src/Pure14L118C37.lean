import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12538 : Forces 14 118 10 [1,5,0,0,2,0,0,0,0,8,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step12539 : Forces 14 118 10 [1,5,9,0,2,0,0,0,0,8,0,4,3] [] Required := by
  refine priced 10003 [(299,p 0xd9ab51b5d54c831478c41852082902),(447,p 0xd9ab51b55544831468a41852082902),(299,p 0xd9ab51755344831468a41852082902),(895,p 0xb5ac9a279a318a),(448,p 0x2239ce)] ?_
  decide +kernel

theorem step12540 : Forces 14 118 10 [1,5,0,9,2,0,0,0,0,8,0,4,3] [] Required := by
  refine priced 9997 [(305,p 0xd9ab51b5d54c8314418834618828c2),(458,p 0xd9ab51b5d54c8314398834518828c2),(229,p 0xd9ab51755344731439882c518828c2),(153,p 0x356b2689e318c),(305,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step12541 : Forces 14 118 10 [1,5,0,0,2,9,0,0,0,8,0,4,3] [] Required := by
  refine priced 10000 [(41,p 0xd9ab51b6d728e61472913c618830c2),(560,p 0xd9ab51b65524e612728f34618830c2),(55,p 0xd9ab51955320e610728f34518828c2),(136,p 0xd9ab5154d120e610728d2c318818c2),(410,p 0xd98b5154d11ce60e728b1c318818c2),(287,p 0x44739c18c6)] ?_
  decide +kernel

theorem step23486 : Forces 14 118 11 [1,5,0,0,2,0,9,0,0,8,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44120 : Forces 14 118 12 [1,5,10,0,2,0,9,0,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step44121 : Forces 14 118 12 [1,5,10,11,2,0,9,0,0,8,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step44122 : Forces 14 118 12 [1,5,10,0,2,11,9,0,0,8,0,4,3] [] Required := by
  refine priced 10003 [(455,p 0x366ad46d5290712830941478c41852082902),(454,p 0x366ad45d5250710830841468a41852082902),(455,p 0xd96b5154c841c2908),(909,p 0x2d6b264210)] ?_
  decide +kernel

theorem step83052 : Forces 14 118 13 [1,5,10,0,2,0,9,11,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83053 : Forces 14 118 13 [1,5,10,12,2,0,9,11,0,8,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131028 : Forces 14 118 14 [1,5,10,0,2,12,9,11,0,8,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131029 : Forces 14 118 14 [1,5,10,13,2,12,9,11,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step131030 : Forces 14 118 14 [1,5,10,0,2,12,9,11,13,8,0,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step131031 : Forces 14 118 14 [1,5,10,0,2,12,9,11,0,8,13,4,3] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step83054 : Forces 14 118 13 [1,5,10,0,2,12,9,11,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step131028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131030⟩, True.intro⟩, step131031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83055 : Forces 14 118 13 [1,5,10,0,2,0,9,11,12,8,0,4,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83056 : Forces 14 118 13 [1,5,10,0,2,0,9,11,0,8,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44123 : Forces 14 118 12 [1,5,10,0,2,0,9,11,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83053⟩, True.intro⟩, step83054⟩, True.intro⟩, True.intro⟩, step83055⟩, True.intro⟩, step83056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44124 : Forces 14 118 12 [1,5,10,0,2,0,9,0,11,8,0,4,3] [] Required := by
  refine priced 33 [(2,p 0x366ad435692e520e4c931478c41852082902),(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step44125 : Forces 14 118 12 [1,5,10,0,2,0,9,0,0,8,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23487 : Forces 14 118 11 [1,5,10,0,2,0,9,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44121⟩, True.intro⟩, step44122⟩, True.intro⟩, step44123⟩, step44124⟩, True.intro⟩, step44125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23488 : Forces 14 118 11 [1,5,0,10,2,0,9,0,0,8,0,4,3] [] Required := by
  refine priced 9999 [(88,p 0x6cd5a8dae520e4c831439883c618830c2),(797,p 0x6cd5a8dae520e4c8314398834518828c2),(88,p 0x6cd5a8aa6420e448314398834518828c2)] ?_
  decide +kernel

theorem step23489 : Forces 14 118 11 [1,5,0,0,2,10,9,0,0,8,0,4,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e250612828f34618828c2),(715,p 0x3662d4553210710830b1c318818c2)] ?_
  decide +kernel

theorem step44126 : Forces 14 118 12 [1,5,0,0,2,0,9,10,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step83057 : Forces 14 118 13 [1,5,11,0,2,0,9,10,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83058 : Forces 14 118 13 [1,5,11,12,2,0,9,10,0,8,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131032 : Forces 14 118 14 [1,5,11,0,2,12,9,10,0,8,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131033 : Forces 14 118 14 [1,5,11,13,2,12,9,10,0,8,0,4,3] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step131034 : Forces 14 118 14 [1,5,11,0,2,12,9,10,13,8,0,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step131035 : Forces 14 118 14 [1,5,11,0,2,12,9,10,0,8,13,4,3] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step83059 : Forces 14 118 13 [1,5,11,0,2,12,9,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step131032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131034⟩, True.intro⟩, step131035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83060 : Forces 14 118 13 [1,5,11,0,2,0,9,10,12,8,0,4,3] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step83061 : Forces 14 118 13 [1,5,11,0,2,0,9,10,0,8,12,4,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44127 : Forces 14 118 12 [1,5,11,0,2,0,9,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83058⟩, True.intro⟩, step83059⟩, True.intro⟩, True.intro⟩, step83060⟩, True.intro⟩, step83061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44128 : Forces 14 118 12 [1,5,0,11,2,0,9,10,0,8,0,4,3] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step83062 : Forces 14 118 13 [1,5,0,0,2,11,9,10,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step159741 : Forces 14 118 15 [1,5,12,0,2,11,9,10,0,8,0,4,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step159742 : Forces 14 118 15 [1,5,12,14,2,11,9,10,0,8,0,4,3] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step159743 : Forces 14 118 15 [1,5,12,0,2,11,9,10,14,8,0,4,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step159744 : Forces 14 118 15 [1,5,12,0,2,11,9,10,0,8,14,4,3] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step131036 : Forces 14 118 14 [1,5,12,0,2,11,9,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step159741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159743⟩, True.intro⟩, step159744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83063 : Forces 14 118 13 [1,5,12,0,2,11,9,10,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step131036
  decide +kernel

theorem step83064 : Forces 14 118 13 [1,5,0,12,2,11,9,10,0,8,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step83065 : Forces 14 118 13 [1,5,0,0,2,11,9,10,12,8,0,4,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step83066 : Forces 14 118 13 [1,5,0,0,2,11,9,10,0,8,12,4,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44129 : Forces 14 118 12 [1,5,0,0,2,11,9,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83063⟩, step83064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83065⟩, True.intro⟩, step83066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44130 : Forces 14 118 12 [1,5,0,0,2,0,9,10,11,8,0,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step44131 : Forces 14 118 12 [1,5,0,0,2,0,9,10,0,8,11,4,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step23490 : Forces 14 118 11 [1,5,0,0,2,0,9,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44127⟩, step44128⟩, True.intro⟩, step44129⟩, True.intro⟩, True.intro⟩, step44130⟩, True.intro⟩, step44131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23491 : Forces 14 118 11 [1,5,0,0,2,0,9,0,10,8,0,4,3] [] Required := by
  refine priced 10000 [(727,p 0x6cd5a86ad25ca41c992628f34518828c2),(182,p 0x6cd5a86ad254941c890628d2c518828c2),(182,p 0x366ad44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step23492 : Forces 14 118 11 [1,5,0,0,2,0,9,0,0,8,10,4,3] [] Required := by
  refine priced 10000 [(500,p 0x1b5ca41c990628f34518828c2),(167,p 0x1b54941c890628f2c518828c2),(166,p 0x1954941c88e628d2c518828c2),(667,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12542 : Forces 14 118 10 [1,5,0,0,2,0,9,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step23486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23487⟩, step23488⟩, True.intro⟩, step23489⟩, True.intro⟩, step23490⟩, step23491⟩, True.intro⟩, step23492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23493 : Forces 14 118 11 [1,5,0,0,2,0,0,9,0,8,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step44132 : Forces 14 118 12 [1,5,10,0,2,0,0,9,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step44133 : Forces 14 118 12 [1,5,10,11,2,0,0,9,0,8,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step44134 : Forces 14 118 12 [1,5,10,0,2,11,0,9,0,8,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0x366ad46cc4a0a92730939478c41862083102),(645,p 0x366ad45ca4a0990730839468a41852082902),(1935,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step83067 : Forces 14 118 13 [1,5,10,0,2,0,11,9,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83068 : Forces 14 118 13 [1,5,10,12,2,0,11,9,0,8,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131037 : Forces 14 118 14 [1,5,10,0,2,12,11,9,0,8,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131038 : Forces 14 118 14 [1,5,10,13,2,12,11,9,0,8,0,4,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step131039 : Forces 14 118 14 [1,5,10,0,2,12,11,9,13,8,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48b5a078c41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step131040 : Forces 14 118 14 [1,5,10,0,2,12,11,9,0,8,13,4,3] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step83069 : Forces 14 118 13 [1,5,10,0,2,12,11,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step131037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131039⟩, True.intro⟩, step131040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83070 : Forces 14 118 13 [1,5,10,0,2,0,11,9,12,8,0,4,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83071 : Forces 14 118 13 [1,5,10,0,2,0,11,9,0,8,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44135 : Forces 14 118 12 [1,5,10,0,2,0,11,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83068⟩, True.intro⟩, step83069⟩, True.intro⟩, True.intro⟩, step83070⟩, True.intro⟩, step83071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44136 : Forces 14 118 12 [1,5,10,0,2,0,0,9,11,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step44137 : Forces 14 118 12 [1,5,10,0,2,0,0,9,0,8,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23494 : Forces 14 118 11 [1,5,10,0,2,0,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44133⟩, True.intro⟩, step44134⟩, step44135⟩, True.intro⟩, step44136⟩, True.intro⟩, step44137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23495 : Forces 14 118 11 [1,5,0,10,2,0,0,9,0,8,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x6cd5a8d9694154c8314418834618828c2),(1,p 0x6cd5a8d9694154c831439882c518828c2),(1,p 0x6cd5a8b94941344731439882c518828c2),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step44138 : Forces 14 118 12 [1,5,0,0,2,10,0,9,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44139 : Forces 14 118 12 [1,5,11,0,2,10,0,9,0,8,0,4,3] [] Required := by
  refine priced 10005 [(579,p 0x366ad46cc4a0a92730939478c41862083102),(165,p 0x366ad45ca4a0990730839468a41852082902),(496,p 0x3662d45494a088e73073942908),(496,p 0x39ce)] ?_
  decide +kernel

theorem step44140 : Forces 14 118 12 [1,5,0,11,2,10,0,9,0,8,0,4,3] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44141 : Forces 14 118 12 [1,5,0,0,2,10,11,9,0,8,0,4,3] [] Required := by
  refine priced 10007 [(426,p 0x366ad46cd4a0524e29261492913c618830c2),(638,p 0x6cd5a8a94940d2c318818c2),(213,p 0x6cc5a8a92940b1c318818c2),(638,p 0x18c6)] ?_
  decide +kernel

theorem step44142 : Forces 14 118 12 [1,5,0,0,2,10,0,9,11,8,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44143 : Forces 14 118 12 [1,5,0,0,2,10,0,9,0,8,11,4,3] [] Required := by
  refine priced 9999 [(476,p 0xd98941524e612729134618830c2),(238,p 0xa94941120e610728d24418820c2),(953,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23496 : Forces 14 118 11 [1,5,0,0,2,10,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44139⟩, step44140⟩, True.intro⟩, True.intro⟩, step44141⟩, True.intro⟩, step44142⟩, True.intro⟩, step44143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44144 : Forces 14 118 12 [1,5,0,0,2,0,10,9,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step83072 : Forces 14 118 13 [1,5,11,0,2,0,10,9,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83073 : Forces 14 118 13 [1,5,11,12,2,0,10,9,0,8,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131041 : Forces 14 118 14 [1,5,11,0,2,12,10,9,0,8,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131042 : Forces 14 118 14 [1,5,11,13,2,12,10,9,0,8,0,4,3] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step131043 : Forces 14 118 14 [1,5,11,0,2,12,10,9,13,8,0,4,3] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step131044 : Forces 14 118 14 [1,5,11,0,2,12,10,9,0,8,13,4,3] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step83074 : Forces 14 118 13 [1,5,11,0,2,12,10,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step131041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131043⟩, True.intro⟩, step131044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83075 : Forces 14 118 13 [1,5,11,0,2,0,10,9,12,8,0,4,3] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step83076 : Forces 14 118 13 [1,5,11,0,2,0,10,9,0,8,12,4,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44145 : Forces 14 118 12 [1,5,11,0,2,0,10,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83073⟩, True.intro⟩, step83074⟩, True.intro⟩, True.intro⟩, step83075⟩, True.intro⟩, step83076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44146 : Forces 14 118 12 [1,5,0,11,2,0,10,9,0,8,0,4,3] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step83077 : Forces 14 118 13 [1,5,0,0,2,11,10,9,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step159745 : Forces 14 118 15 [1,5,12,0,2,11,10,9,0,8,0,4,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step159746 : Forces 14 118 15 [1,5,12,14,2,11,10,9,0,8,0,4,3] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step159747 : Forces 14 118 15 [1,5,12,0,2,11,10,9,14,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step159748 : Forces 14 118 15 [1,5,12,0,2,11,10,9,0,8,14,4,3] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step131045 : Forces 14 118 14 [1,5,12,0,2,11,10,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step159745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159747⟩, True.intro⟩, step159748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83078 : Forces 14 118 13 [1,5,12,0,2,11,10,9,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step131045
  decide +kernel

theorem step83079 : Forces 14 118 13 [1,5,0,12,2,11,10,9,0,8,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step83080 : Forces 14 118 13 [1,5,0,0,2,11,10,9,12,8,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step83081 : Forces 14 118 13 [1,5,0,0,2,11,10,9,0,8,12,4,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44147 : Forces 14 118 12 [1,5,0,0,2,11,10,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83078⟩, step83079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83080⟩, True.intro⟩, step83081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44148 : Forces 14 118 12 [1,5,0,0,2,0,10,9,11,8,0,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step44149 : Forces 14 118 12 [1,5,0,0,2,0,10,9,0,8,11,4,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step23497 : Forces 14 118 11 [1,5,0,0,2,0,10,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44145⟩, step44146⟩, True.intro⟩, step44147⟩, True.intro⟩, True.intro⟩, step44148⟩, True.intro⟩, step44149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23498 : Forces 14 118 11 [1,5,0,0,2,0,0,9,10,8,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step23499 : Forces 14 118 11 [1,5,0,0,2,0,0,9,0,8,10,4,3] [] Required := by
  refine priced 10003 [(667,p 0x1b2d282a890628f2c518828c2),(222,p 0x17292826890628d2c518828c2),(222,p 0x1525282288e628b1c318818c2),(445,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step12543 : Forces 14 118 10 [1,5,0,0,2,0,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step23493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23494⟩, step23495⟩, True.intro⟩, step23496⟩, step23497⟩, True.intro⟩, step23498⟩, True.intro⟩, step23499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12544 : Forces 14 118 10 [1,5,0,0,2,0,0,0,9,8,0,4,3] [] Required := by
  refine priced 119 [(2,p 0xd9ab50d5a4caaa92628f34518828c2),(6,p 0xd9ab50d5a4baa992628f34518828c2),(3,p 0xd9ab50d5a4aa6890628d2c518828c2),(2,p 0x6cc5a89a278e628b1c318818c2)] ?_
  decide +kernel

theorem step12545 : Forces 14 118 10 [1,5,0,0,2,0,0,0,0,8,9,4,3] [] Required := by
  refine priced 10001 [(248,p 0x36caa992628f34618828c2),(249,p 0x36baa992628f2c518828c2),(404,p 0x2eaa6890628d2c518828c2),(31,p 0x2aaa278e628b1c318818c2),(310,p 0x2a9a278e628b1c318818c2),(62,p 0x2a9a278c628b1c318818c2),(31,p 0x269a278c628b1c318818c2),(31,p 0x269a268c62891c318818c2),(32,p 0x4210)] ?_
  decide +kernel

theorem step5885 : Forces 14 118 9 [1,5,0,0,2,0,0,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step12538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12539⟩, step12540⟩, True.intro⟩, step12541⟩, step12542⟩, step12543⟩, step12544⟩, True.intro⟩, step12545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5886 : Forces 14 118 9 [1,5,0,0,2,0,0,0,0,0,8,4,3] [] Required := by
  refine priced 25 [(1,p 0xdb6caa992628f34518828c2),(1,p 0xdb6aa6890628f2c518828c2),(2,p 0xba69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step494 : Forces 14 118 6 [1,0,5,0,2,0,0,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(240,p 0x36db6baa992628f1883162882),(137,p 0x36db6baa990628f1883162882),(34,p 0x36db6baa990628d1883162882),(103,p 0x36db6aaa990628d1883162882),(137,p 0x36db2aaa890628d1483162882),(308,p 0x36daeaa6890628d1483162882),(240,p 0xdaeaa689e398a14840e1882),(205,p 0x6d54d344d18c50e1882),(137,p 0x5d54d13cd18c50e1882)] ?_
  decide +kernel

theorem step495 : Forces 14 118 6 [1,0,0,5,2,0,0,0,0,0,0,4,3] [] Required := by
  refine collision 3 5 11 13 7 ?_
  decide +kernel

theorem step496 : Forces 14 118 6 [1,0,0,0,2,5,0,0,0,0,0,4,3] [] Required := by
  refine collision 4 6 11 13 7 ?_
  decide +kernel

theorem step497 : Forces 14 118 6 [1,0,0,0,2,0,5,0,0,0,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x36db2a94839120c51e5962882),(834,p 0x36baa992838f1cc51638e1882)] ?_
  decide +kernel

theorem step1305 : Forces 14 118 7 [1,0,0,0,2,0,0,5,0,0,0,4,3] [6] Required := by
  refine priced 58 [(4,p 0x36db65a5055320c51e6962882),(2,p 0x36daa52504d11cc51a4922082),(2,p 0x36aa64a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1306 : Forces 14 118 7 [1,6,0,0,2,0,0,5,0,0,0,4,3] [] Required := by
  refine collision 0 2 11 13 7 ?_
  decide +kernel

theorem step1307 : Forces 14 118 7 [1,0,6,0,2,0,0,5,0,0,0,4,3] [] Required := by
  refine priced 10000 [(754,p 0x1b6d92d282a990628d1883162882),(188,p 0x1b6d5292826890628d1883162882),(138,p 0x1b6d5292826890628b14830e1882),(26,p 0x6d74c94a089a318a10840e1882),(351,p 0x36aa64a5044d18c50e1882),(25,p 0xbaa4a5244d18c50e1882),(51,p 0x2ea92949118c60e1882),(25,p 0xb94a50f18c60e1882)] ?_
  decide +kernel

theorem step1308 : Forces 14 118 7 [1,0,0,6,2,0,0,5,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873106962882),(2,p 0x1b6d529282688e62863104922082),(2,p 0xdaa99294113c631438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1309 : Forces 14 118 7 [1,0,0,0,2,6,0,5,0,0,0,4,3] [] Required := by
  refine priced 10000 [(444,p 0x1b6db35282a49cc24e51e6962882),(112,p 0x1b6d529282641cc20e51a5962882),(555,p 0x1b6d529282641cc20e51a5922082),(222,p 0x36aa64a5020e71238e1882),(667,p 0xa1082)] ?_
  decide +kernel

theorem step1310 : Forces 14 118 7 [1,0,0,0,2,0,6,5,0,0,0,4,3] [] Required := by
  refine priced 10000 [(265,p 0x1b6db2d2816939324c5225962882),(266,p 0x1b6d72d2814939324c51e5962882),(221,p 0x1b6d7292814939120c51a5962882),(155,p 0x1b6d7292812939120c51a5962882),(221,p 0x1b6d5292812939120c51658e1882),(155,p 0xdaa992940f18c51238e1882),(89,p 0x5ca52838e1882),(442,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1311 : Forces 14 118 7 [1,0,0,0,2,0,0,5,6,0,0,4,3] [] Required := by
  refine priced 9999 [(156,p 0x1b6cd5246a9055524c52269a3082),(365,p 0x1b6cd5246a9055324c5226962882),(156,p 0x1b6cd5246a9055324c51a6962882),(208,p 0x1b54a52452904d118c5164922082),(157,p 0x36529444f18c51248e1882),(104,p 0xd94a51118c61248e1882),(156,p 0xd94a51118c61238e1882),(156,p 0x18c61238a1082),(521,p 0xa1082)] ?_
  decide +kernel

theorem step1312 : Forces 14 118 7 [1,0,0,0,2,0,0,5,0,6,0,4,3] [] Required := by
  refine priced 9999 [(556,p 0x1b356a365a5055320c51e6962882),(277,p 0x1b356a365a5055120c51e6962882),(278,p 0x1b356a2a52504511cc51648e1882),(556,p 0x3c631838a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step1313 : Forces 14 118 7 [1,0,0,0,2,0,0,5,0,0,6,4,3] [] Required := by
  refine priced 10001 [(72,p 0xdb66a505d324c52269a3082),(290,p 0xdb66a505d324c5226962882),(73,p 0xdb66a504d324c51a6962882),(72,p 0xdae5a504d120c51a6962882),(218,p 0xdae52504d120c51a5962882),(72,p 0xdae525045120c51a5962882),(725,p 0xba64a5044f18c51638e1882),(290,p 0xa1082)] ?_
  decide +kernel

theorem step498 : Forces 14 118 6 [1,0,0,0,2,0,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step1305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1306⟩, step1307⟩, step1308⟩, True.intro⟩, step1309⟩, step1310⟩, True.intro⟩, step1311⟩, step1312⟩, step1313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step499 : Forces 14 118 6 [1,0,0,0,2,0,0,0,5,0,0,4,3] [] Required := by
  refine priced 10000 [(909,p 0x36d9aa49755324c51e6962882),(909,p 0xb5ac38a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step500 : Forces 14 118 6 [1,0,0,0,2,0,0,0,0,5,0,4,3] [] Required := by
  refine priced 10000 [(192,p 0x366ad46d755320c51e69a3082),(577,p 0x366ad46d755320c51e6962882),(128,p 0x366ad455545120c51a58e1882),(257,p 0x366ad455544f1cc51638e1882),(513,p 0x44739c38a1082),(448,p 0xa1082)] ?_
  decide +kernel

theorem step501 : Forces 14 118 6 [1,0,0,0,2,0,0,0,0,0,5,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1b6d74d320c51e5962882),(834,p 0x174d344f18c51638e1882)] ?_
  decide +kernel

theorem step60 : Forces 14 118 4 [1,0,0,0,0,2,0,0,0,0,0,0,0] [3] Required := by
  refine priced 58 [(4,p 0x6db6db6d754939889e6962882),(2,p 0x6db6db5554c839879a4922082),(2,p 0x6db6d54d344739869238e1882),(3,p 0x1b358c0a1082),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step61 : Forces 14 118 4 [1,3,0,0,0,2,0,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(65,p 0x36db6db6daa51cc4d13c618830c2),(97,p 0x36db6db6daa51cc4d134618830c2),(97,p 0x36db6db6daa51cc4cf34618830c2),(65,p 0x36db6db6baa51cc4cf34618830c2),(97,p 0x36db6db6aa649cc44f34618830c2),(420,p 0x36db6daeaa649cc3cd24418820c2),(195,p 0x36db6daaaa641cc3cd24418820c2),(64,p 0x36db6daa9a241cc3cd24418818c2),(292,p 0x36db6aa689e39cc3491c318818c2),(873,p 0x366318),(3075,p 0x6b5a)] ?_
  decide +kernel

theorem step62 : Forces 14 118 4 [1,0,3,0,0,2,0,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(30,p 0x36db6db6daa51cc4cf1c831a3082),(31,p 0x36db6db6baa51cc4cf1c831a3082),(427,p 0x36db6db6aaa49cc44d1883162882),(183,p 0x36db6db2aa649cc44d1883162882),(183,p 0x36db6daaaa641cc44b1483122082),(122,p 0x36db6daaaa641cc3cb1483122082),(365,p 0x36db6baa9a239cc34910830e1882),(244,p 0x36db6aaa9a239cc34910830e1882),(61,p 0x1b358c2a9a239ce14a50e1882),(366,p 0x366318)] ?_
  decide +kernel

theorem step63 : Forces 14 118 4 [1,0,0,3,0,2,0,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(65,p 0x36db6db6daa51cc4c829079a3082),(97,p 0x36db6db6daa51cc4c829069a3082),(97,p 0x36db6db6daa51cc4c729069a3082),(65,p 0x36db6db6baa51cc4c729069a3082),(97,p 0x36db6db6aa649cc44729069a3082),(420,p 0x36db6daeaa649cc3c62904922082),(195,p 0x36db6daaaa641cc3c62904922082),(64,p 0x36db6daa9a241cc3c62904921882),(292,p 0xdb6daa9a278e730629438e1882),(614,p 0x6cc6301084),(259,p 0x366318),(3075,p 0x6b5a)] ?_
  decide +kernel

theorem step64 : Forces 14 118 4 [1,0,0,0,3,2,0,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(65,p 0x36db6db6daa51cc24e52279a3082),(97,p 0x36db6db6daa51cc24e52269a3082),(97,p 0x36db6db6daa51cc24e51e69a3082),(65,p 0x36db6db6baa51cc24e51e69a3082),(97,p 0x36db6db6aa649cc20e51e69a3082),(420,p 0x36db6daeaa649cc1ce51a4922082),(195,p 0x36db6daaaa641cc1ce51a4922082),(64,p 0x36db6daa9a241cc1ce51a4921882),(292,p 0x1b6db55344f1ce61238e1882),(614,p 0x6cc6301084),(259,p 0x366318),(3075,p 0x6b5a)] ?_
  decide +kernel

theorem step65 : Forces 14 118 4 [1,0,0,0,0,2,3,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(575,p 0x36db6db6a94838941899e5962882),(230,p 0x36db6daea92838841879a5922082),(344,p 0x36db6daa99283884187964922082),(115,p 0x36db6daa99283884187964921882),(115,p 0x36db6baa99283884187964921882),(403,p 0x1b358c0a1082),(3218,p 0x6b5a)] ?_
  decide +kernel

theorem step66 : Forces 14 118 4 [1,0,0,0,0,2,0,3,0,0,0,0,0] [] Required := by
  refine priced 10003 [(65,p 0x36db6db66a5054a3989a279a3082),(97,p 0x36db6db66a5054a3989a269a3082),(97,p 0x36db6db66a5054a39899e69a3082),(65,p 0x36db6db65a5054a39899e69a3082),(97,p 0x36db6db652504c939889e69a3082),(420,p 0x36db6dae52504c939879a4922082),(195,p 0x36db6daa52504c839879a4922082),(64,p 0x36db6daa4a5044839879a4921882),(292,p 0xdb6daa4a523c739869238e1882),(614,p 0x6cc6301084),(259,p 0x366318),(3075,p 0x6b5a)] ?_
  decide +kernel

theorem step67 : Forces 14 118 4 [1,0,0,0,0,2,0,0,3,0,0,0,0] [] Required := by
  refine priced 10003 [(65,p 0x36db6d9aa49b54a3989a279a3082),(97,p 0x36db6d9aa49b54a3989a269a3082),(97,p 0x36db6d9aa49b54a39899e69a3082),(65,p 0x36db6d9aa49754a39899e69a3082),(97,p 0x36db6d9aa4954c939889e69a3082),(420,p 0x36db6d96a4954c939879a4922082),(195,p 0x36db6d94a4954c839879a4922082),(64,p 0x36db6d94a49344839879a4921882),(292,p 0xdb6d94a5113c739869238e1882),(614,p 0x6cc6301084),(259,p 0x366318),(3075,p 0x6b5a)] ?_
  decide +kernel

theorem step68 : Forces 14 118 4 [1,0,0,0,0,2,0,0,0,3,0,0,0] [] Required := by
  refine priced 10003 [(65,p 0x36db66ad46db54a3989a279a3082),(97,p 0x36db66ad46db54a3989a269a3082),(97,p 0x36db66ad46db54a39899e69a3082),(65,p 0x36db66ad46d754a39899e69a3082),(97,p 0x36db66ad46d54c939889e69a3082),(420,p 0x36db66ad45d54c939879a4922082),(195,p 0x36db66ad45554c839879a4922082),(64,p 0x36db66ad455344839879a4921882),(292,p 0xdb66ad64d13c739869238e1882),(614,p 0x6cc6301084),(259,p 0x366318),(3075,p 0x6b5a)] ?_
  decide +kernel

theorem step69 : Forces 14 118 4 [1,0,0,0,0,2,0,0,0,0,3,0,0] [] Required := by
  refine priced 10000 [(593,p 0x36d9ac59b6d74c939889e5962882),(85,p 0x36d9ac59b5d74c939879a5922082),(169,p 0x36d9ac59b5d54c939879a4922082),(170,p 0x36d9ac59b5d34c839879a4922082),(169,p 0x36d9ac5974d344739869648e1882),(424,p 0x36d9ac5974d344739869638e1882),(85,p 0x36d9ac5934c739c59238a1082),(85,p 0x35ad0a1082)] ?_
  decide +kernel

end Pure14L118
