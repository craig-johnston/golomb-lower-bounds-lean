import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32246 : Forces 13 101 9 [1,3,0,0,6,5,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step32247 : Forces 13 101 9 [1,3,8,0,6,5,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step32248 : Forces 13 101 9 [1,3,0,8,6,5,7,0,0,0,0,2] [] Required := by
  refine priced 5001 [(64,p 0x65965931071483094144a083c718838c2),(449,p 0x32cb2a928388418420a2c518828c2),(769,p 0x32aa64210),(64,p 0xcaa4a52)] ?_
  decide +kernel

theorem step32249 : Forces 13 101 9 [1,3,0,0,6,5,7,8,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step68682 : Forces 13 101 10 [1,3,0,0,6,5,7,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step68683 : Forces 13 101 10 [1,3,9,0,6,5,7,0,8,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step68684 : Forces 13 101 10 [1,3,0,9,6,5,7,0,8,0,0,2] [] Required := by
  refine priced 10000 [(351,p 0x32c98a499310714830a4144a083c718838c2),(526,p 0x1964c524a928388418420a2c518828c2),(1404,p 0x2e5294)] ?_
  decide +kernel

theorem step68685 : Forces 13 101 10 [1,3,0,0,6,5,7,9,8,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step125482 : Forces 13 101 11 [1,3,0,0,6,5,7,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125483 : Forces 13 101 11 [1,3,10,0,6,5,7,0,8,9,0,2] [] Required := by
  refine priced 10006 [(385,p 0x19316a18b499290714830a41488e41872083902),(3461,p 0x18b5884202108)] ?_
  decide +kernel

theorem step125484 : Forces 13 101 11 [1,3,0,10,6,5,7,0,8,9,0,2] [] Required := by
  refine priced 9998 [(833,p 0xc98b50c5a4c9483894184a0a34618830c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step125485 : Forces 13 101 11 [1,3,0,0,6,5,7,10,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step125486 : Forces 13 101 11 [1,3,0,0,6,5,7,0,8,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step68686 : Forces 13 101 10 [1,3,0,0,6,5,7,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step125482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125483⟩, step125484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125485⟩, True.intro⟩, True.intro⟩, step125486⟩, True.intro⟩
  decide +kernel

theorem step68687 : Forces 13 101 10 [1,3,0,0,6,5,7,0,8,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32250 : Forces 13 101 9 [1,3,0,0,6,5,7,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step68682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68683⟩, step68684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68685⟩, True.intro⟩, step68686⟩, step68687⟩, True.intro⟩
  decide +kernel

theorem step68688 : Forces 13 101 10 [1,3,0,0,6,5,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step68689 : Forces 13 101 10 [1,3,9,0,6,5,7,0,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step68690 : Forces 13 101 10 [1,3,0,9,6,5,7,0,0,8,0,2] [] Required := by
  refine priced 5001 [(52,p 0x3262d4659310714830a4144a083c718838c2),(469,p 0x19316a32a928388418420a2c518828c2),(781,p 0x316b264210),(52,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step68691 : Forces 13 101 10 [1,3,0,0,6,5,7,9,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step125487 : Forces 13 101 11 [1,3,0,0,6,5,7,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125488 : Forces 13 101 11 [1,3,10,0,6,5,7,0,9,8,0,2] [] Required := by
  refine priced 10006 [(385,p 0x19316a18b499290714830a41488e41872083902),(3461,p 0x18b5884202108)] ?_
  decide +kernel

theorem step125489 : Forces 13 101 11 [1,3,0,10,6,5,7,0,9,8,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step125490 : Forces 13 101 11 [1,3,0,0,6,5,7,10,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step125491 : Forces 13 101 11 [1,3,0,0,6,5,7,0,9,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step68692 : Forces 13 101 10 [1,3,0,0,6,5,7,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step125487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125488⟩, step125489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125490⟩, True.intro⟩, True.intro⟩, step125491⟩, True.intro⟩
  decide +kernel

theorem step68693 : Forces 13 101 10 [1,3,0,0,6,5,7,0,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32251 : Forces 13 101 9 [1,3,0,0,6,5,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step68688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68689⟩, step68690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68691⟩, step68692⟩, True.intro⟩, step68693⟩, True.intro⟩
  decide +kernel

theorem step68694 : Forces 13 101 10 [1,3,0,0,6,5,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step68695 : Forces 13 101 10 [1,3,9,0,6,5,7,0,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step68696 : Forces 13 101 10 [1,3,0,9,6,5,7,0,0,0,8,2] [] Required := by
  refine priced 10002 [(526,p 0x196552507128308414420834618830c2),(527,p 0x6594c841c420c2c418820c2),(3158,p 0xaa64210)] ?_
  decide +kernel

theorem step68697 : Forces 13 101 10 [1,3,0,0,6,5,7,9,0,0,8,2] [] Required := by
  refine priced 4999 [(128,p 0x1964c4a0524e25261292933c718838c2),(641,p 0x655252812938d1c318818c2),(385,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step368994 : Forces 13 101 14 [1,3,0,0,6,5,7,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step368995 : Forces 13 101 14 [1,3,13,0,6,5,7,0,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step414114 : Forces 13 101 15 [1,3,0,13,6,5,7,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414115 : Forces 13 101 15 [1,3,14,13,6,5,7,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step436421 : Forces 13 101 16 [1,3,0,13,6,5,7,14,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436422 : Forces 13 101 16 [1,3,15,13,6,5,7,14,9,0,8,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step436423 : Forces 13 101 16 [1,3,0,13,6,5,7,14,9,15,8,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step414116 : Forces 13 101 15 [1,3,0,13,6,5,7,14,9,0,8,2] [] Required := by
  refine splitGap ?_ step436421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414117 : Forces 13 101 15 [1,3,0,13,6,5,7,0,9,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step368996 : Forces 13 101 14 [1,3,0,13,6,5,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step414114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414116⟩, True.intro⟩, step414117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414118 : Forces 13 101 15 [1,3,0,0,6,5,7,13,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414119 : Forces 13 101 15 [1,3,14,0,6,5,7,13,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step414120 : Forces 13 101 15 [1,3,0,14,6,5,7,13,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step414121 : Forces 13 101 15 [1,3,0,0,6,5,7,13,9,14,8,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step368997 : Forces 13 101 14 [1,3,0,0,6,5,7,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step414118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414119⟩, step414120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414122 : Forces 13 101 15 [1,3,0,0,6,5,7,0,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step414123 : Forces 13 101 15 [1,3,14,0,6,5,7,0,9,13,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step414124 : Forces 13 101 15 [1,3,0,14,6,5,7,0,9,13,8,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step414125 : Forces 13 101 15 [1,3,0,0,6,5,7,14,9,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step368998 : Forces 13 101 14 [1,3,0,0,6,5,7,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step414122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414123⟩, step414124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289550 : Forces 13 101 13 [1,3,0,0,6,5,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step368994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368995⟩, step368996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368997⟩, True.intro⟩, step368998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199633 : Forces 13 101 12 [1,3,0,0,6,5,7,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step289550
  decide +kernel

theorem step125492 : Forces 13 101 11 [1,3,0,0,6,5,7,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step199633
  decide +kernel

theorem step68698 : Forces 13 101 10 [1,3,0,0,6,5,7,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125492
  decide +kernel

theorem step68699 : Forces 13 101 10 [1,3,0,0,6,5,7,0,0,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step32252 : Forces 13 101 9 [1,3,0,0,6,5,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step68694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68695⟩, step68696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68697⟩, step68698⟩, step68699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14462 : Forces 13 101 8 [1,3,0,0,6,5,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32247⟩, step32248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32249⟩, step32250⟩, step32251⟩, step32252⟩, True.intro⟩
  decide +kernel

theorem step32253 : Forces 13 101 9 [1,3,0,0,6,5,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step32254 : Forces 13 101 9 [1,3,8,0,6,5,0,7,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step32255 : Forces 13 101 9 [1,3,0,8,6,5,0,7,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step32256 : Forces 13 101 9 [1,3,0,0,6,5,8,7,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step68700 : Forces 13 101 10 [1,3,0,0,6,5,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step68701 : Forces 13 101 10 [1,3,9,0,6,5,0,7,8,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step68702 : Forces 13 101 10 [1,3,0,9,6,5,0,7,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step68703 : Forces 13 101 10 [1,3,0,0,6,5,9,7,8,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step125493 : Forces 13 101 11 [1,3,0,0,6,5,0,7,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125494 : Forces 13 101 11 [1,3,10,0,6,5,0,7,8,9,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125495 : Forces 13 101 11 [1,3,0,10,6,5,0,7,8,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step125496 : Forces 13 101 11 [1,3,0,0,6,5,10,7,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step368999 : Forces 13 101 14 [1,3,0,0,6,5,0,7,8,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369000 : Forces 13 101 14 [1,3,13,0,6,5,0,7,8,9,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step369001 : Forces 13 101 14 [1,3,0,13,6,5,0,7,8,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step369002 : Forces 13 101 14 [1,3,0,0,6,5,13,7,8,9,10,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step289551 : Forces 13 101 13 [1,3,0,0,6,5,0,7,8,9,10,2] [] Required := by
  refine splitGap ?_ step368999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369000⟩, step369001⟩, True.intro⟩, True.intro⟩, step369002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199634 : Forces 13 101 12 [1,3,0,0,6,5,0,7,8,9,10,2] [] Required := by
  refine advance 10 12 ?_ step289551
  decide +kernel

theorem step125497 : Forces 13 101 11 [1,3,0,0,6,5,0,7,8,9,10,2] [] Required := by
  refine advance 4 6 ?_ step199634
  decide +kernel

theorem step68704 : Forces 13 101 10 [1,3,0,0,6,5,0,7,8,9,0,2] [] Required := by
  refine splitGap ?_ step125493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125494⟩, step125495⟩, True.intro⟩, True.intro⟩, step125496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125497⟩, True.intro⟩
  decide +kernel

theorem step68705 : Forces 13 101 10 [1,3,0,0,6,5,0,7,8,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32257 : Forces 13 101 9 [1,3,0,0,6,5,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step68700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68701⟩, step68702⟩, True.intro⟩, True.intro⟩, step68703⟩, True.intro⟩, True.intro⟩, step68704⟩, step68705⟩, True.intro⟩
  decide +kernel

theorem step68706 : Forces 13 101 10 [1,3,0,0,6,5,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step125498 : Forces 13 101 11 [1,3,9,0,6,5,0,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step125499 : Forces 13 101 11 [1,3,9,10,6,5,0,7,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step125500 : Forces 13 101 11 [1,3,9,0,6,5,10,7,0,8,0,2] [] Required := by
  refine priced 10005 [(385,p 0x19316a326250292714930949488e41872083902),(1538,p 0x3262d45494a02908),(192,p 0xc98b50a4a42908)] ?_
  decide +kernel

theorem step125501 : Forces 13 101 11 [1,3,9,0,6,5,0,7,10,8,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125502 : Forces 13 101 11 [1,3,9,0,6,5,0,7,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68707 : Forces 13 101 10 [1,3,9,0,6,5,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step125498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125499⟩, True.intro⟩, True.intro⟩, step125500⟩, True.intro⟩, step125501⟩, True.intro⟩, step125502⟩, True.intro⟩
  decide +kernel

theorem step68708 : Forces 13 101 10 [1,3,0,9,6,5,0,7,0,8,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step68709 : Forces 13 101 10 [1,3,0,0,6,5,9,7,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step125503 : Forces 13 101 11 [1,3,0,0,6,5,0,7,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125504 : Forces 13 101 11 [1,3,10,0,6,5,0,7,9,8,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125505 : Forces 13 101 11 [1,3,0,10,6,5,0,7,9,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step125506 : Forces 13 101 11 [1,3,0,0,6,5,10,7,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step369003 : Forces 13 101 14 [1,3,0,0,6,5,0,7,9,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369004 : Forces 13 101 14 [1,3,13,0,6,5,0,7,9,8,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step369005 : Forces 13 101 14 [1,3,0,13,6,5,0,7,9,8,10,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step369006 : Forces 13 101 14 [1,3,0,0,6,5,13,7,9,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step289552 : Forces 13 101 13 [1,3,0,0,6,5,0,7,9,8,10,2] [] Required := by
  refine splitGap ?_ step369003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369004⟩, step369005⟩, True.intro⟩, True.intro⟩, step369006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199635 : Forces 13 101 12 [1,3,0,0,6,5,0,7,9,8,10,2] [] Required := by
  refine advance 10 12 ?_ step289552
  decide +kernel

theorem step125507 : Forces 13 101 11 [1,3,0,0,6,5,0,7,9,8,10,2] [] Required := by
  refine advance 4 6 ?_ step199635
  decide +kernel

theorem step68710 : Forces 13 101 10 [1,3,0,0,6,5,0,7,9,8,0,2] [] Required := by
  refine splitGap ?_ step125503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125504⟩, step125505⟩, True.intro⟩, True.intro⟩, step125506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125507⟩, True.intro⟩
  decide +kernel

theorem step68711 : Forces 13 101 10 [1,3,0,0,6,5,0,7,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32258 : Forces 13 101 9 [1,3,0,0,6,5,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step68706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68707⟩, step68708⟩, True.intro⟩, True.intro⟩, step68709⟩, True.intro⟩, step68710⟩, True.intro⟩, step68711⟩, True.intro⟩
  decide +kernel

theorem step68712 : Forces 13 101 10 [1,3,0,0,6,5,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step68713 : Forces 13 101 10 [1,3,9,0,6,5,0,7,0,0,8,2] [] Required := by
  refine priced 9998 [(526,p 0x1964b4a0992730839478c41862083102),(2632,p 0x2a4a523c73982108),(526,p 0x5494a42108),(2105,p 0x2a4a52),(527,p 0x5294)] ?_
  decide +kernel

theorem step68714 : Forces 13 101 10 [1,3,0,9,6,5,0,7,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step68715 : Forces 13 101 10 [1,3,0,0,6,5,9,7,0,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x655252812938d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step289553 : Forces 13 101 13 [1,3,0,0,6,5,0,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step289554 : Forces 13 101 13 [1,3,12,0,6,5,0,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step289555 : Forces 13 101 13 [1,3,0,12,6,5,0,7,9,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step369007 : Forces 13 101 14 [1,3,0,0,6,5,12,7,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369008 : Forces 13 101 14 [1,3,13,0,6,5,12,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step369009 : Forces 13 101 14 [1,3,0,13,6,5,12,7,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step369010 : Forces 13 101 14 [1,3,0,0,6,5,12,7,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step289556 : Forces 13 101 13 [1,3,0,0,6,5,12,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step369007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369008⟩, step369009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369011 : Forces 13 101 14 [1,3,0,0,6,5,0,7,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369012 : Forces 13 101 14 [1,3,13,0,6,5,0,7,9,12,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step414126 : Forces 13 101 15 [1,3,0,13,6,5,0,7,9,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414127 : Forces 13 101 15 [1,3,14,13,6,5,0,7,9,12,8,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step414128 : Forces 13 101 15 [1,3,0,13,6,5,14,7,9,12,8,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step369013 : Forces 13 101 14 [1,3,0,13,6,5,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step414126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369014 : Forces 13 101 14 [1,3,0,0,6,5,13,7,9,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step289557 : Forces 13 101 13 [1,3,0,0,6,5,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step369011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369012⟩, step369013⟩, True.intro⟩, True.intro⟩, step369014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199636 : Forces 13 101 12 [1,3,0,0,6,5,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step289553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289554⟩, step289555⟩, True.intro⟩, True.intro⟩, step289556⟩, True.intro⟩, True.intro⟩, step289557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125508 : Forces 13 101 11 [1,3,0,0,6,5,0,7,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step199636
  decide +kernel

theorem step68716 : Forces 13 101 10 [1,3,0,0,6,5,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125508
  decide +kernel

theorem step289558 : Forces 13 101 13 [1,3,0,0,6,5,0,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step369015 : Forces 13 101 14 [1,3,12,0,6,5,0,7,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step369016 : Forces 13 101 14 [1,3,12,13,6,5,0,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step369017 : Forces 13 101 14 [1,3,12,0,6,5,13,7,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step414129 : Forces 13 101 15 [1,3,12,0,6,5,0,7,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step414130 : Forces 13 101 15 [1,3,12,14,6,5,0,7,13,9,8,2] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step414131 : Forces 13 101 15 [1,3,12,0,6,5,14,7,13,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step369018 : Forces 13 101 14 [1,3,12,0,6,5,0,7,13,9,8,2] [] Required := by
  refine splitGap ?_ step414129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414130⟩, True.intro⟩, True.intro⟩, step414131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289559 : Forces 13 101 13 [1,3,12,0,6,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step369015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369016⟩, True.intro⟩, True.intro⟩, step369017⟩, True.intro⟩, step369018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369019 : Forces 13 101 14 [1,3,0,12,6,5,0,7,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step369020 : Forces 13 101 14 [1,3,13,12,6,5,0,7,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369021 : Forces 13 101 14 [1,3,0,12,6,5,13,7,0,9,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step414132 : Forces 13 101 15 [1,3,0,12,6,5,0,7,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414133 : Forces 13 101 15 [1,3,14,12,6,5,0,7,13,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414134 : Forces 13 101 15 [1,3,0,12,6,5,14,7,13,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step369022 : Forces 13 101 14 [1,3,0,12,6,5,0,7,13,9,8,2] [] Required := by
  refine splitGap ?_ step414132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289560 : Forces 13 101 13 [1,3,0,12,6,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step369019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369021⟩, True.intro⟩, step369022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289561 : Forces 13 101 13 [1,3,0,0,6,5,12,7,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step289562 : Forces 13 101 13 [1,3,0,0,6,5,0,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199637 : Forces 13 101 12 [1,3,0,0,6,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step289558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289559⟩, step289560⟩, True.intro⟩, True.intro⟩, step289561⟩, True.intro⟩, step289562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125509 : Forces 13 101 11 [1,3,0,0,6,5,0,7,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step199637
  decide +kernel

theorem step68717 : Forces 13 101 10 [1,3,0,0,6,5,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125509
  decide +kernel

theorem step32259 : Forces 13 101 9 [1,3,0,0,6,5,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step68712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68713⟩, step68714⟩, True.intro⟩, True.intro⟩, step68715⟩, True.intro⟩, step68716⟩, step68717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14463 : Forces 13 101 8 [1,3,0,0,6,5,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step32253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32254⟩, step32255⟩, True.intro⟩, True.intro⟩, step32256⟩, True.intro⟩, step32257⟩, step32258⟩, step32259⟩, True.intro⟩
  decide +kernel

end Pure13L101
