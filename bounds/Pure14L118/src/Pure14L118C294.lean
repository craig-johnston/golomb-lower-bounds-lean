import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7690 : Forces 14 118 9 [1,3,0,0,0,0,7,5,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d2814939344f34518828c2),(2,p 0x366b166d529281293913cd24418820c2),(2,p 0x1b358b2a992940f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7691 : Forces 14 118 9 [1,3,8,0,0,0,7,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step15849 : Forces 14 118 10 [1,3,0,8,0,0,7,5,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15850 : Forces 14 118 10 [1,3,9,8,0,0,7,5,0,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step15851 : Forces 14 118 10 [1,3,0,8,9,0,7,5,0,0,6,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15852 : Forces 14 118 10 [1,3,0,8,0,9,7,5,0,0,6,0,2] [] Required := by
  refine priced 10000 [(886,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(380,p 0xd9ac59b5ca4a04a4e25261e314824418820c2),(126,p 0x6cd62cdaa525025271e314824418820c2),(127,p 0x6cd62cbaa4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step15853 : Forces 14 118 10 [1,3,0,8,0,0,7,5,9,0,6,0,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ac59b354916a40b51c9a641482c518828c2),(666,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step15854 : Forces 14 118 10 [1,3,0,8,0,0,7,5,0,9,6,0,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ac58d628d9a940c49caa241482c518828c2),(351,p 0xd9ac58d628b96940a49c8a239482c518828c2),(878,p 0xd9ac58d628a94940949c89e314824418820c2),(175,p 0xd630294a)] ?_
  decide +kernel

theorem step29392 : Forces 14 118 11 [1,3,0,8,0,0,7,5,0,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step29393 : Forces 14 118 11 [1,3,10,8,0,0,7,5,0,0,6,9,2] [] Required := by
  refine priced 10000 [(110,p 0x1b54a4a0524e4d118a40a51852882942),(663,p 0x1b54a4a04a4e44f18a40a51852882942),(56,p 0x36a94940949c89e3148),(552,p 0x36a94940949c89a2948),(111,p 0x2ea94940949c89a2948),(276,p 0x2aa92940949c89a2948),(166,p 0x2aa92940949c8962948),(276,p 0x55325281e294a)] ?_
  decide +kernel

theorem step29394 : Forces 14 118 11 [1,3,0,8,10,0,7,5,0,0,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x1b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step29395 : Forces 14 118 11 [1,3,0,8,0,10,7,5,0,0,6,9,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step29396 : Forces 14 118 11 [1,3,0,8,0,0,7,5,10,0,6,9,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step29397 : Forces 14 118 11 [1,3,0,8,0,0,7,5,0,10,6,9,2] [] Required := by
  refine priced 9997 [(270,p 0xd9a940a49c9a2414834518828c2),(811,p 0xb94940949c89e31482c418820c2),(270,p 0xb94940949c89e314824418820c2),(541,p 0x1a294a)] ?_
  decide +kernel

theorem step15855 : Forces 14 118 10 [1,3,0,8,0,0,7,5,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step29392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29393⟩, True.intro⟩, step29394⟩, step29395⟩, True.intro⟩, True.intro⟩, step29396⟩, step29397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7692 : Forces 14 118 9 [1,3,0,8,0,0,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step15849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15850⟩, True.intro⟩, step15851⟩, step15852⟩, True.intro⟩, True.intro⟩, step15853⟩, step15854⟩, True.intro⟩, step15855⟩, True.intro⟩
  decide +kernel

theorem step15856 : Forces 14 118 10 [1,3,0,0,8,0,7,5,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15857 : Forces 14 118 10 [1,3,9,0,8,0,7,5,0,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step15858 : Forces 14 118 10 [1,3,0,9,8,0,7,5,0,0,6,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15859 : Forces 14 118 10 [1,3,0,0,8,9,7,5,0,0,6,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step15860 : Forces 14 118 10 [1,3,0,0,8,0,7,5,9,0,6,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step15861 : Forces 14 118 10 [1,3,0,0,8,0,7,5,0,9,6,0,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ac58d628d96940a49c990628f2c518828c2),(371,p 0xd9ac58d628c96940a49c890628f2c518828c2),(370,p 0xd9ac58d628b96940a49c890628d2c518828c2),(555,p 0x6cd62c6b145494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step29398 : Forces 14 118 11 [1,3,0,0,8,0,7,5,0,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step29399 : Forces 14 118 11 [1,3,10,0,8,0,7,5,0,0,6,9,2] [] Required := by
  refine priced 9999 [(833,p 0x1b5ca4a0524e44831468a41852082902),(417,p 0x175494a04a4e44731458841842082102),(417,p 0xa9294863182108),(1666,p 0x5494a4318c)] ?_
  decide +kernel

theorem step29400 : Forces 14 118 11 [1,3,0,10,8,0,7,5,0,0,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x1b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step29401 : Forces 14 118 11 [1,3,0,0,8,10,7,5,0,0,6,9,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step29402 : Forces 14 118 11 [1,3,0,0,8,0,7,5,10,0,6,9,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step29403 : Forces 14 118 11 [1,3,0,0,8,0,7,5,0,10,6,9,2] [] Required := by
  refine priced 10001 [(238,p 0xd96940a49c990628f2c518828c2),(476,p 0xb96940a49c890628d2c518828c2),(476,p 0xb94940949c890628d24418820c2),(239,p 0x5494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step15862 : Forces 14 118 10 [1,3,0,0,8,0,7,5,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step29398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29399⟩, step29400⟩, True.intro⟩, step29401⟩, True.intro⟩, True.intro⟩, step29402⟩, step29403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7693 : Forces 14 118 9 [1,3,0,0,8,0,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step15856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15857⟩, step15858⟩, True.intro⟩, step15859⟩, True.intro⟩, True.intro⟩, step15860⟩, step15861⟩, True.intro⟩, step15862⟩, True.intro⟩
  decide +kernel

theorem step7694 : Forces 14 118 9 [1,3,0,0,0,8,7,5,0,0,6,0,2] [] Required := by
  refine priced 9999 [(76,p 0x1b358b36d9a940d49c5a4c55344818840c2),(229,p 0x1b358b36c96940a49c4a4c4512c418820c2),(39,p 0x1b358b36b94940949c4a4c4512c418820c2),(229,p 0x1b358b36b94940949c4a4c44f24418820c2),(648,p 0xd9ac59b54a4a04a4e3cd24418820c2),(497,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step7695 : Forces 14 118 9 [1,3,0,0,0,0,7,5,8,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b366a922d4816a3934d12c518828c2),(1,p 0x6cd62cb94a4912cb24318818c2),(1,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step7696 : Forces 14 118 9 [1,3,0,0,0,0,7,5,0,8,6,0,2] [] Required := by
  refine priced 10000 [(324,p 0x1b358b1ac5172d2814939144f2c518828c2),(96,p 0x1b358b1ac5172d2814939144d2c418820c2),(420,p 0x1b358b1ac5172d2814939144d24418820c2),(95,p 0x1b358b1ac51729281293913cd24418820c2),(401,p 0x1b358b1ac51529281293913cd24418820c2),(95,p 0x1b358b1ac51529281293913cb24418820c2),(115,p 0x6cd62c992940f3491c318818c2),(477,p 0xd630294a)] ?_
  decide +kernel

theorem step15863 : Forces 14 118 10 [1,3,0,0,0,0,7,5,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step15864 : Forces 14 118 10 [1,3,9,0,0,0,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step54110 : Forces 14 118 12 [1,3,0,9,0,0,7,5,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54111 : Forces 14 118 12 [1,3,11,9,0,0,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step136546 : Forces 14 118 14 [1,3,0,9,11,0,7,5,0,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136547 : Forces 14 118 14 [1,3,13,9,11,0,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step136548 : Forces 14 118 14 [1,3,0,9,11,13,7,5,0,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step174582 : Forces 14 118 16 [1,3,0,9,11,0,7,5,13,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step174583 : Forces 14 118 16 [1,3,15,9,11,0,7,5,13,0,6,8,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step185151 : Forces 14 118 18 [1,3,0,9,11,15,7,5,13,0,6,8,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185152 : Forces 14 118 18 [1,3,17,9,11,15,7,5,13,0,6,8,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step185153 : Forces 14 118 18 [1,3,0,9,11,15,7,5,13,17,6,8,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step181296 : Forces 14 118 17 [1,3,0,9,11,15,7,5,13,0,6,8,2] [] Required := by
  refine splitGap ?_ step185151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174584 : Forces 14 118 16 [1,3,0,9,11,15,7,5,13,0,6,8,2] [] Required := by
  refine advance 10 13 ?_ step181296
  decide +kernel

theorem step174585 : Forces 14 118 16 [1,3,0,9,11,0,7,5,13,15,6,8,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step162960 : Forces 14 118 15 [1,3,0,9,11,0,7,5,13,0,6,8,2] [] Required := by
  refine splitGap ?_ step174582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174583⟩, True.intro⟩, True.intro⟩, step174584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136549 : Forces 14 118 14 [1,3,0,9,11,0,7,5,13,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162960
  decide +kernel

theorem step174586 : Forces 14 118 16 [1,3,0,9,11,0,7,5,0,13,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step174587 : Forces 14 118 16 [1,3,15,9,11,0,7,5,0,13,6,8,2] [] Required := by
  refine collision 1 4 9 12 27 ?_
  decide +kernel

theorem step174588 : Forces 14 118 16 [1,3,0,9,11,15,7,5,0,13,6,8,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step174589 : Forces 14 118 16 [1,3,0,9,11,0,7,5,15,13,6,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step162961 : Forces 14 118 15 [1,3,0,9,11,0,7,5,0,13,6,8,2] [] Required := by
  refine splitGap ?_ step174586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174587⟩, True.intro⟩, True.intro⟩, step174588⟩, True.intro⟩, True.intro⟩, step174589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136550 : Forces 14 118 14 [1,3,0,9,11,0,7,5,0,13,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162961
  decide +kernel

theorem step93882 : Forces 14 118 13 [1,3,0,9,11,0,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step136546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136547⟩, True.intro⟩, True.intro⟩, step136548⟩, True.intro⟩, True.intro⟩, step136549⟩, step136550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54112 : Forces 14 118 12 [1,3,0,9,11,0,7,5,0,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step93882
  decide +kernel

theorem step54113 : Forces 14 118 12 [1,3,0,9,0,11,7,5,0,0,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x1b5ca4a04a4e252622314824418820c2),(1,p 0x5d325281a29481c318818c2)] ?_
  decide +kernel

theorem step54114 : Forces 14 118 12 [1,3,0,9,0,0,7,5,11,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step54115 : Forces 14 118 12 [1,3,0,9,0,0,7,5,0,11,6,8,2] [] Required := by
  refine priced 10002 [(833,p 0xb94940a49c8a2314824418820c2),(834,p 0xa94940949c89e294824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step29404 : Forces 14 118 11 [1,3,0,9,0,0,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step54110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54111⟩, True.intro⟩, step54112⟩, step54113⟩, True.intro⟩, True.intro⟩, step54114⟩, step54115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15865 : Forces 14 118 10 [1,3,0,9,0,0,7,5,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step29404
  decide +kernel

theorem step54116 : Forces 14 118 12 [1,3,0,0,9,0,7,5,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54117 : Forces 14 118 12 [1,3,11,0,9,0,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step136551 : Forces 14 118 14 [1,3,0,11,9,0,7,5,0,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136552 : Forces 14 118 14 [1,3,13,11,9,0,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step136553 : Forces 14 118 14 [1,3,0,11,9,13,7,5,0,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step174590 : Forces 14 118 16 [1,3,0,11,9,0,7,5,13,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step174591 : Forces 14 118 16 [1,3,15,11,9,0,7,5,13,0,6,8,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step174592 : Forces 14 118 16 [1,3,0,11,9,15,7,5,13,0,6,8,2] [] Required := by
  refine priced 9999 [(476,p 0xd9aa48c5205a8e2c518828c2),(1905,p 0x5a941c318818c2)] ?_
  decide +kernel

theorem step174593 : Forces 14 118 16 [1,3,0,11,9,0,7,5,13,15,6,8,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step162962 : Forces 14 118 15 [1,3,0,11,9,0,7,5,13,0,6,8,2] [] Required := by
  refine splitGap ?_ step174590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174591⟩, True.intro⟩, True.intro⟩, step174592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136554 : Forces 14 118 14 [1,3,0,11,9,0,7,5,13,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162962
  decide +kernel

theorem step174594 : Forces 14 118 16 [1,3,0,11,9,0,7,5,0,13,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step174595 : Forces 14 118 16 [1,3,15,11,9,0,7,5,0,13,6,8,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step174596 : Forces 14 118 16 [1,3,0,11,9,15,7,5,0,13,6,8,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step174597 : Forces 14 118 16 [1,3,0,11,9,0,7,5,15,13,6,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step162963 : Forces 14 118 15 [1,3,0,11,9,0,7,5,0,13,6,8,2] [] Required := by
  refine splitGap ?_ step174594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174595⟩, True.intro⟩, True.intro⟩, step174596⟩, True.intro⟩, True.intro⟩, step174597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136555 : Forces 14 118 14 [1,3,0,11,9,0,7,5,0,13,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162963
  decide +kernel

theorem step93883 : Forces 14 118 13 [1,3,0,11,9,0,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step136551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136552⟩, True.intro⟩, True.intro⟩, step136553⟩, True.intro⟩, True.intro⟩, step136554⟩, step136555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54118 : Forces 14 118 12 [1,3,0,11,9,0,7,5,0,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step93883
  decide +kernel

theorem step54119 : Forces 14 118 12 [1,3,0,0,9,11,7,5,0,0,6,8,2] [] Required := by
  refine priced 10000 [(667,p 0xdae5250252712930f24418820c2),(666,p 0x6d5292812938d24418820c2),(667,p 0x5d3252812938b1c318818c2)] ?_
  decide +kernel

theorem step54120 : Forces 14 118 12 [1,3,0,0,9,0,7,5,11,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step54121 : Forces 14 118 12 [1,3,0,0,9,0,7,5,0,11,6,8,2] [] Required := by
  refine priced 9999 [(333,p 0xd9a940b49c99062912c518828c2),(334,p 0xb94940949c88e628b24418820c2),(1666,p 0x4c94a078c628b1c318818c2),(1334,p 0x2108)] ?_
  decide +kernel

theorem step29405 : Forces 14 118 11 [1,3,0,0,9,0,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step54116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54117⟩, step54118⟩, True.intro⟩, step54119⟩, True.intro⟩, True.intro⟩, step54120⟩, step54121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15866 : Forces 14 118 10 [1,3,0,0,9,0,7,5,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step29405
  decide +kernel

theorem step15867 : Forces 14 118 10 [1,3,0,0,0,9,7,5,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step15868 : Forces 14 118 10 [1,3,0,0,0,0,7,5,9,0,6,8,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step15869 : Forces 14 118 10 [1,3,0,0,0,0,7,5,0,9,6,8,2] [] Required := by
  refine priced 10002 [(556,p 0x1729281293913cd24418820c2),(555,p 0x1729281293913cb24418820c2),(556,p 0x1529281293913cb24418820c2),(555,p 0x94a47962108),(2222,p 0x294a)] ?_
  decide +kernel

theorem step7697 : Forces 14 118 9 [1,3,0,0,0,0,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step15863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15864⟩, step15865⟩, step15866⟩, step15867⟩, True.intro⟩, True.intro⟩, step15868⟩, step15869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3278 : Forces 14 118 8 [1,3,0,0,0,0,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step7690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7691⟩, step7692⟩, step7693⟩, step7694⟩, True.intro⟩, True.intro⟩, step7695⟩, step7696⟩, True.intro⟩, step7697⟩, True.intro⟩
  decide +kernel

theorem step7698 : Forces 14 118 9 [1,3,0,0,0,0,0,5,7,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd5245a9055344f34518828c2),(2,p 0x366b166ca52452904d13cd24418820c2),(2,p 0x6cd62c529444f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7699 : Forces 14 118 9 [1,3,8,0,0,0,0,5,7,0,6,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step15870 : Forces 14 118 10 [1,3,0,8,0,0,0,5,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a9a2394834518828c2),(2,p 0x1b358b36529229482689e314824418820c2),(2,p 0xd9ac58a52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15871 : Forces 14 118 10 [1,3,9,8,0,0,0,5,7,0,6,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step15872 : Forces 14 118 10 [1,3,0,8,9,0,0,5,7,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ac59b354916a4154c8314398834518828c2),(527,p 0xd9ac59b2d4916a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step15873 : Forces 14 118 10 [1,3,0,8,0,9,0,5,7,0,6,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41724e626414834618830c2),(1,p 0xd9ac59b2d4914a41320e61a314824418820c2),(2,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step15874 : Forces 14 118 10 [1,3,0,8,0,0,9,5,7,0,6,0,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ac59b354916a40b51c9a641482c518828c2),(666,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step15875 : Forces 14 118 10 [1,3,0,8,0,0,0,5,7,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a9a2394834518828c2),(2,p 0x366b16358a2689e314824418820c2),(2,p 0x6cd62c89e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step29406 : Forces 14 118 11 [1,3,0,8,0,0,0,5,7,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step29407 : Forces 14 118 11 [1,3,10,8,0,0,0,5,7,0,6,9,2] [] Required := by
  refine priced 10001 [(1429,p 0x2e529229482689a2948),(1428,p 0x2a529229482269a2948)] ?_
  decide +kernel

theorem step29408 : Forces 14 118 11 [1,3,0,8,10,0,0,5,7,0,6,9,2] [] Required := by
  refine priced 196 [(10,p 0x1b35491aa4174c9314418834618830c2),(1,p 0x1b354916a4154c8314398834518828c2),(3,p 0x1b314916a4154c831439882c518828c2),(2,p 0x17294914a41344731431882c518828c2),(7,p 0x294a22318c1c318818c2)] ?_
  decide +kernel

theorem step136556 : Forces 14 118 14 [1,3,0,8,0,10,0,5,7,0,6,9,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136557 : Forces 14 118 14 [1,3,13,8,0,10,0,5,7,0,6,9,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136558 : Forces 14 118 14 [1,3,0,8,13,10,0,5,7,0,6,9,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492641cc24418820c2)] ?_
  decide +kernel

theorem step162964 : Forces 14 118 15 [1,3,0,8,0,10,13,5,7,0,6,9,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162965 : Forces 14 118 15 [1,3,14,8,0,10,13,5,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162966 : Forces 14 118 15 [1,3,0,8,14,10,13,5,7,0,6,9,2] [] Required := by
  refine priced 10002 [(625,p 0xd9aa48d5205a8e34618830c2),(417,p 0x2e529224418820c2)] ?_
  decide +kernel

theorem step162967 : Forces 14 118 15 [1,3,0,8,0,10,13,5,7,14,6,9,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step136559 : Forces 14 118 14 [1,3,0,8,0,10,13,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step162964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162965⟩, True.intro⟩, step162966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136560 : Forces 14 118 14 [1,3,0,8,0,10,0,5,7,13,6,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step93884 : Forces 14 118 13 [1,3,0,8,0,10,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step136556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136557⟩, True.intro⟩, step136558⟩, True.intro⟩, step136559⟩, True.intro⟩, True.intro⟩, step136560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54122 : Forces 14 118 12 [1,3,0,8,0,10,0,5,7,0,6,9,2] [] Required := by
  refine advance 7 9 ?_ step93884
  decide +kernel

theorem step29409 : Forces 14 118 11 [1,3,0,8,0,10,0,5,7,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step54122
  decide +kernel

theorem step29410 : Forces 14 118 11 [1,3,0,8,0,0,10,5,7,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step29411 : Forces 14 118 11 [1,3,0,8,0,0,0,5,7,10,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step15876 : Forces 14 118 10 [1,3,0,8,0,0,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step29406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29407⟩, True.intro⟩, step29408⟩, step29409⟩, step29410⟩, True.intro⟩, True.intro⟩, step29411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7700 : Forces 14 118 9 [1,3,0,8,0,0,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step15870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15871⟩, True.intro⟩, step15872⟩, step15873⟩, step15874⟩, True.intro⟩, True.intro⟩, step15875⟩, True.intro⟩, step15876⟩, True.intro⟩
  decide +kernel

theorem step7701 : Forces 14 118 9 [1,3,0,0,8,0,0,5,7,0,6,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step15877 : Forces 14 118 10 [1,3,0,0,0,8,0,5,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15878 : Forces 14 118 10 [1,3,9,0,0,8,0,5,7,0,6,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step15879 : Forces 14 118 10 [1,3,0,9,0,8,0,5,7,0,6,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41724e626414834618830c2),(1,p 0xd9ac59b2d4914a41320e61a314824418820c2),(2,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step15880 : Forces 14 118 10 [1,3,0,0,9,8,0,5,7,0,6,0,2] [] Required := by
  refine priced 10002 [(43,p 0xd9ac59b35491aa41728e612729134618830c2),(433,p 0xd9ac59b35491aa41728e612728f34618830c2),(217,p 0xd9ac59b354916a41324e612728f34618830c2),(43,p 0xd9ac59b2d4914a41324e612728f34618830c2),(390,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step15881 : Forces 14 118 10 [1,3,0,0,0,8,9,5,7,0,6,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step15882 : Forces 14 118 10 [1,3,0,0,0,8,0,5,7,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step29412 : Forces 14 118 11 [1,3,0,0,0,8,0,5,7,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29413 : Forces 14 118 11 [1,3,10,0,0,8,0,5,7,0,6,9,2] [] Required := by
  refine priced 9996 [(571,p 0x1b35491aa41528e62678c41862083102),(286,p 0x17294914a41320e61a58841842082102),(857,p 0x529420e7162108),(286,p 0x162108)] ?_
  decide +kernel

theorem step136561 : Forces 14 118 14 [1,3,0,10,0,8,0,5,7,0,6,9,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136562 : Forces 14 118 14 [1,3,13,10,0,8,0,5,7,0,6,9,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136563 : Forces 14 118 14 [1,3,0,10,13,8,0,5,7,0,6,9,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162968 : Forces 14 118 15 [1,3,0,10,0,8,13,5,7,0,6,9,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162969 : Forces 14 118 15 [1,3,14,10,0,8,13,5,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181297 : Forces 14 118 17 [1,3,0,10,14,8,13,5,7,0,6,9,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181298 : Forces 14 118 17 [1,3,16,10,14,8,13,5,7,0,6,9,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step181299 : Forces 14 118 17 [1,3,0,10,14,8,13,5,7,16,6,9,2] [] Required := by
  refine collision 5 9 9 13 33 ?_
  decide +kernel

theorem step174598 : Forces 14 118 16 [1,3,0,10,14,8,13,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step181297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162970 : Forces 14 118 15 [1,3,0,10,14,8,13,5,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step174598
  decide +kernel

theorem step162971 : Forces 14 118 15 [1,3,0,10,0,8,13,5,7,14,6,9,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step136564 : Forces 14 118 14 [1,3,0,10,0,8,13,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step162968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162969⟩, True.intro⟩, step162970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136565 : Forces 14 118 14 [1,3,0,10,0,8,0,5,7,13,6,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step93885 : Forces 14 118 13 [1,3,0,10,0,8,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step136561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136562⟩, True.intro⟩, step136563⟩, True.intro⟩, step136564⟩, True.intro⟩, True.intro⟩, step136565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54123 : Forces 14 118 12 [1,3,0,10,0,8,0,5,7,0,6,9,2] [] Required := by
  refine advance 7 9 ?_ step93885
  decide +kernel

theorem step29414 : Forces 14 118 11 [1,3,0,10,0,8,0,5,7,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step54123
  decide +kernel

theorem step29415 : Forces 14 118 11 [1,3,0,0,10,8,0,5,7,0,6,9,2] [] Required := by
  refine priced 10001 [(235,p 0x1b35491aa41728e612729134618830c2),(118,p 0x1b35491aa41524e612729134618830c2),(235,p 0x1b35491aa41524e612728f34618830c2),(118,p 0x1b354918a41524e612728f34618830c2),(470,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step29416 : Forces 14 118 11 [1,3,0,0,0,8,10,5,7,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step29417 : Forces 14 118 11 [1,3,0,0,0,8,0,5,7,10,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step15883 : Forces 14 118 10 [1,3,0,0,0,8,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step29412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29413⟩, step29414⟩, step29415⟩, True.intro⟩, step29416⟩, True.intro⟩, True.intro⟩, step29417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7702 : Forces 14 118 9 [1,3,0,0,0,8,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step15877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15878⟩, step15879⟩, step15880⟩, True.intro⟩, step15881⟩, True.intro⟩, True.intro⟩, step15882⟩, True.intro⟩, step15883⟩, True.intro⟩
  decide +kernel

theorem step7703 : Forces 14 118 9 [1,3,0,0,0,0,8,5,7,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b366a922d4816a3934d12c518828c2),(1,p 0x6cd62cb94a4912cb24318818c2),(1,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step7704 : Forces 14 118 9 [1,3,0,0,0,0,0,5,7,8,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b1255344f34518828c2),(2,p 0x6cd62c6b144d13cd24418820c2),(2,p 0x366b1644f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15884 : Forces 14 118 10 [1,3,0,0,0,0,0,5,7,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd5245a9055344f34518828c2),(2,p 0x6ca52452904d13cd24418820c2),(2,p 0x529444f3491c318818c2)] ?_
  decide +kernel

theorem step15885 : Forces 14 118 10 [1,3,9,0,0,0,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step54124 : Forces 14 118 12 [1,3,0,9,0,0,0,5,7,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step54125 : Forces 14 118 12 [1,3,11,9,0,0,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step54126 : Forces 14 118 12 [1,3,0,9,11,0,0,5,7,0,6,8,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa4174c9314418834618830c2),(666,p 0x294a22318c1c318818c2)] ?_
  decide +kernel

theorem step136566 : Forces 14 118 14 [1,3,0,9,0,11,0,5,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136567 : Forces 14 118 14 [1,3,13,9,0,11,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step174599 : Forces 14 118 16 [1,3,0,9,13,11,0,5,7,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step174600 : Forces 14 118 16 [1,3,15,9,13,11,0,5,7,0,6,8,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step185154 : Forces 14 118 18 [1,3,0,9,13,11,15,5,7,0,6,8,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185155 : Forces 14 118 18 [1,3,17,9,13,11,15,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step185156 : Forces 14 118 18 [1,3,0,9,13,11,15,5,7,17,6,8,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step181300 : Forces 14 118 17 [1,3,0,9,13,11,15,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step185154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174601 : Forces 14 118 16 [1,3,0,9,13,11,15,5,7,0,6,8,2] [] Required := by
  refine advance 10 13 ?_ step181300
  decide +kernel

theorem step174602 : Forces 14 118 16 [1,3,0,9,13,11,0,5,7,15,6,8,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step162972 : Forces 14 118 15 [1,3,0,9,13,11,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step174599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174601⟩, True.intro⟩, True.intro⟩, step174602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136568 : Forces 14 118 14 [1,3,0,9,13,11,0,5,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162972
  decide +kernel

theorem step174603 : Forces 14 118 16 [1,3,0,9,0,11,13,5,7,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step174604 : Forces 14 118 16 [1,3,15,9,0,11,13,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step174605 : Forces 14 118 16 [1,3,0,9,15,11,13,5,7,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step174606 : Forces 14 118 16 [1,3,0,9,0,11,13,5,7,15,6,8,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step162973 : Forces 14 118 15 [1,3,0,9,0,11,13,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step174603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174604⟩, True.intro⟩, step174605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136569 : Forces 14 118 14 [1,3,0,9,0,11,13,5,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162973
  decide +kernel

theorem step136570 : Forces 14 118 14 [1,3,0,9,0,11,0,5,7,13,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step93886 : Forces 14 118 13 [1,3,0,9,0,11,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step136566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136567⟩, True.intro⟩, step136568⟩, True.intro⟩, step136569⟩, True.intro⟩, True.intro⟩, step136570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54127 : Forces 14 118 12 [1,3,0,9,0,11,0,5,7,0,6,8,2] [] Required := by
  refine advance 7 9 ?_ step93886
  decide +kernel

theorem step54128 : Forces 14 118 12 [1,3,0,9,0,0,11,5,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step54129 : Forces 14 118 12 [1,3,0,9,0,0,0,5,7,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step29418 : Forces 14 118 11 [1,3,0,9,0,0,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step54124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54125⟩, True.intro⟩, step54126⟩, step54127⟩, step54128⟩, True.intro⟩, True.intro⟩, step54129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15886 : Forces 14 118 10 [1,3,0,9,0,0,0,5,7,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step29418
  decide +kernel

theorem step15887 : Forces 14 118 10 [1,3,0,0,9,0,0,5,7,0,6,8,2] [] Required := by
  refine priced 10002 [(417,p 0x366a9235482e992629134618830c2),(208,p 0x366a9235482e992628f2c518828c2),(104,p 0x1729492268c628b1c318818c2),(938,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step54130 : Forces 14 118 12 [1,3,0,0,0,9,0,5,7,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54131 : Forces 14 118 12 [1,3,11,0,0,9,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step136571 : Forces 14 118 14 [1,3,0,11,0,9,0,5,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136572 : Forces 14 118 14 [1,3,13,11,0,9,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step174607 : Forces 14 118 16 [1,3,0,11,13,9,0,5,7,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step185157 : Forces 14 118 18 [1,3,15,11,13,9,0,5,7,0,6,8,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step185158 : Forces 14 118 18 [1,3,15,11,13,9,17,5,7,0,6,8,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step185159 : Forces 14 118 18 [1,3,15,11,13,9,0,5,7,17,6,8,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step181301 : Forces 14 118 17 [1,3,15,11,13,9,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step185157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185158⟩, True.intro⟩, True.intro⟩, step185159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174608 : Forces 14 118 16 [1,3,15,11,13,9,0,5,7,0,6,8,2] [] Required := by
  refine advance 10 13 ?_ step181301
  decide +kernel

theorem step174609 : Forces 14 118 16 [1,3,0,11,13,9,15,5,7,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step174610 : Forces 14 118 16 [1,3,0,11,13,9,0,5,7,15,6,8,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step162974 : Forces 14 118 15 [1,3,0,11,13,9,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step174607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174609⟩, True.intro⟩, True.intro⟩, step174610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136573 : Forces 14 118 14 [1,3,0,11,13,9,0,5,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162974
  decide +kernel

theorem step136574 : Forces 14 118 14 [1,3,0,11,0,9,13,5,7,0,6,8,2] [] Required := by
  refine priced 10000 [(256,p 0xd9aa48d5205a8e294626414834618830c2),(770,p 0x365a922d481e314824418820c2),(2307,p 0x529418c6)] ?_
  decide +kernel

theorem step136575 : Forces 14 118 14 [1,3,0,11,0,9,0,5,7,13,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step93887 : Forces 14 118 13 [1,3,0,11,0,9,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step136571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136572⟩, True.intro⟩, step136573⟩, True.intro⟩, step136574⟩, True.intro⟩, True.intro⟩, step136575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54132 : Forces 14 118 12 [1,3,0,11,0,9,0,5,7,0,6,8,2] [] Required := by
  refine advance 7 9 ?_ step93887
  decide +kernel

theorem step54133 : Forces 14 118 12 [1,3,0,0,11,9,0,5,7,0,6,8,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41724e612729134618830c2),(666,p 0x294a1073891c318818c2)] ?_
  decide +kernel

theorem step54134 : Forces 14 118 12 [1,3,0,0,0,9,11,5,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step54135 : Forces 14 118 12 [1,3,0,0,0,9,0,5,7,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29419 : Forces 14 118 11 [1,3,0,0,0,9,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step54130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54131⟩, step54132⟩, step54133⟩, True.intro⟩, step54134⟩, True.intro⟩, True.intro⟩, step54135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15888 : Forces 14 118 10 [1,3,0,0,0,9,0,5,7,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step29419
  decide +kernel

theorem step15889 : Forces 14 118 10 [1,3,0,0,0,0,9,5,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step15890 : Forces 14 118 10 [1,3,0,0,0,0,0,5,7,9,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step7705 : Forces 14 118 9 [1,3,0,0,0,0,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step15884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15885⟩, step15886⟩, step15887⟩, step15888⟩, step15889⟩, True.intro⟩, True.intro⟩, step15890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3279 : Forces 14 118 8 [1,3,0,0,0,0,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step7698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7699⟩, step7700⟩, step7701⟩, step7702⟩, step7703⟩, True.intro⟩, True.intro⟩, step7704⟩, True.intro⟩, step7705⟩, True.intro⟩
  decide +kernel

theorem step3280 : Forces 14 118 8 [1,3,0,0,0,0,0,5,0,7,6,0,2] [] Required := by
  refine priced 10000 [(153,p 0x366b16358a3662505514512c518828c2),(245,p 0x366b16358a2e5a5055144d2c518828c2),(397,p 0x366b16358a2e5a504d144d24418820c2),(92,p 0x366b16358a2e52504d144d24418820c2),(397,p 0x366b16358a2e52504513cd24418820c2),(123,p 0x366b16358a2a525045134b24318818c2),(61,p 0x366b16358a2a4a5045134b24318818c2),(122,p 0x366b16358a2a4a5044f34b1c318818c2)] ?_
  decide +kernel

end Pure14L118
