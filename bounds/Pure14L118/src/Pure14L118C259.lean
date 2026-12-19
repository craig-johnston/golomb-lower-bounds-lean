import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7419 : Forces 14 118 9 [1,3,0,0,0,0,5,7,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d2814939344f34518828c2),(2,p 0x366b166d529281293913cd24418820c2),(2,p 0x1b358b2a992940f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7420 : Forces 14 118 9 [1,3,8,0,0,0,5,7,0,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step15302 : Forces 14 118 10 [1,3,0,8,0,0,5,7,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15303 : Forces 14 118 10 [1,3,9,8,0,0,5,7,0,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step15304 : Forces 14 118 10 [1,3,0,8,9,0,5,7,0,0,6,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15305 : Forces 14 118 10 [1,3,0,8,0,9,5,7,0,0,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(769,p 0x6cd62cdaa525025271e314824418820c2),(770,p 0xc6304a52)] ?_
  decide +kernel

theorem step15306 : Forces 14 118 10 [1,3,0,8,0,0,5,7,9,0,6,0,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ac59b354916a40b51c9a641482c518828c2),(666,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step15307 : Forces 14 118 10 [1,3,0,8,0,0,5,7,0,9,6,0,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ac58d628d9a940c49caa241482c518828c2),(351,p 0xd9ac58d628b96940a49c8a239482c518828c2),(878,p 0xd9ac58d628a94940949c89e314824418820c2),(175,p 0xd630294a)] ?_
  decide +kernel

theorem step28677 : Forces 14 118 11 [1,3,0,8,0,0,5,7,0,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step28678 : Forces 14 118 11 [1,3,10,8,0,0,5,7,0,0,6,9,2] [] Required := by
  refine priced 10000 [(110,p 0x1b54a4a0524e4d118a40a51852882942),(663,p 0x1b54a4a04a4e44f18a40a51852882942),(56,p 0x36a94940949c89e3148),(552,p 0x36a94940949c89a2948),(111,p 0x2ea94940949c89a2948),(276,p 0x2aa92940949c89a2948),(166,p 0x2aa92940949c8962948),(276,p 0x55325281e294a)] ?_
  decide +kernel

theorem step28679 : Forces 14 118 11 [1,3,0,8,10,0,5,7,0,0,6,9,2] [] Required := by
  refine priced 9999 [(370,p 0x1b6cb4a0524e4c831441882c518828c2),(556,p 0x1b5ca4a0524e4c831439882c518828c2),(185,p 0x1b5ca4a0524e44731439882c518828c2),(185,p 0x4a52)] ?_
  decide +kernel

theorem step28680 : Forces 14 118 11 [1,3,0,8,0,10,5,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28681 : Forces 14 118 11 [1,3,0,8,0,0,5,7,10,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step28682 : Forces 14 118 11 [1,3,0,8,0,0,5,7,0,10,6,9,2] [] Required := by
  refine priced 10002 [(357,p 0xd96940a49c8a239482c518828c2),(357,p 0xb94940949c89e39482c418820c2),(357,p 0xb94940949c89e394824418820c2),(358,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step15308 : Forces 14 118 10 [1,3,0,8,0,0,5,7,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step28677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28678⟩, True.intro⟩, step28679⟩, step28680⟩, True.intro⟩, True.intro⟩, step28681⟩, step28682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7421 : Forces 14 118 9 [1,3,0,8,0,0,5,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step15302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15303⟩, True.intro⟩, step15304⟩, step15305⟩, True.intro⟩, True.intro⟩, step15306⟩, step15307⟩, True.intro⟩, step15308⟩, True.intro⟩
  decide +kernel

theorem step15309 : Forces 14 118 10 [1,3,0,0,8,0,5,7,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15310 : Forces 14 118 10 [1,3,9,0,8,0,5,7,0,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step15311 : Forces 14 118 10 [1,3,0,9,8,0,5,7,0,0,6,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15312 : Forces 14 118 10 [1,3,0,0,8,9,5,7,0,0,6,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step15313 : Forces 14 118 10 [1,3,0,0,8,0,5,7,9,0,6,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step15314 : Forces 14 118 10 [1,3,0,0,8,0,5,7,0,9,6,0,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ac58d628d96940a49c990628f2c518828c2),(371,p 0xd9ac58d628c96940a49c890628f2c518828c2),(370,p 0xd9ac58d628b96940a49c890628d2c518828c2),(555,p 0x6cd62c6b145494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step28683 : Forces 14 118 11 [1,3,0,0,8,0,5,7,0,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step28684 : Forces 14 118 11 [1,3,10,0,8,0,5,7,0,0,6,9,2] [] Required := by
  refine priced 11 [(1,p 0x1b5ca4a04a4e44831468a41852082902),(1,p 0xba64a503463142908),(1,p 0x154c94a0318c),(1,p 0x5494a4318c)] ?_
  decide +kernel

theorem step28685 : Forces 14 118 11 [1,3,0,10,8,0,5,7,0,0,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x1b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step28686 : Forces 14 118 11 [1,3,0,0,8,10,5,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28687 : Forces 14 118 11 [1,3,0,0,8,0,5,7,10,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step28688 : Forces 14 118 11 [1,3,0,0,8,0,5,7,0,10,6,9,2] [] Required := by
  refine priced 10002 [(222,p 0xd96940a49c890628f2c518828c2),(445,p 0xc96940a49c890628f2c518828c2),(222,p 0xc96940a49c890628d2c518828c2),(555,p 0x5494a088e628b1c318818c2),(112,p 0x94a478c628b1c318818c2)] ?_
  decide +kernel

theorem step15315 : Forces 14 118 10 [1,3,0,0,8,0,5,7,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step28683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28684⟩, step28685⟩, True.intro⟩, step28686⟩, True.intro⟩, True.intro⟩, step28687⟩, step28688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7422 : Forces 14 118 9 [1,3,0,0,8,0,5,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step15309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15310⟩, step15311⟩, True.intro⟩, step15312⟩, True.intro⟩, True.intro⟩, step15313⟩, step15314⟩, True.intro⟩, step15315⟩, True.intro⟩
  decide +kernel

theorem step7423 : Forces 14 118 9 [1,3,0,0,0,8,5,7,0,0,6,0,2] [] Required := by
  refine priced 9999 [(76,p 0x1b358b36d9a940d49c5a4c55344818840c2),(229,p 0x1b358b36c96940a49c4a4c4512c418820c2),(39,p 0x1b358b36b94940949c4a4c4512c418820c2),(229,p 0x1b358b36b94940949c4a4c44f24418820c2),(648,p 0xd9ac59b54a4a04a4e3cd24418820c2),(497,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step7424 : Forces 14 118 9 [1,3,0,0,0,0,5,7,8,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b366a922d4816a3934d12c518828c2),(1,p 0x6cd62cb94a4912cb24318818c2),(1,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step7425 : Forces 14 118 9 [1,3,0,0,0,0,5,7,0,8,6,0,2] [] Required := by
  refine priced 10000 [(324,p 0x1b358b1ac5172d2814939144f2c518828c2),(96,p 0x1b358b1ac5172d2814939144d2c418820c2),(420,p 0x1b358b1ac5172d2814939144d24418820c2),(95,p 0x1b358b1ac51729281293913cd24418820c2),(401,p 0x1b358b1ac51529281293913cd24418820c2),(95,p 0x1b358b1ac51529281293913cb24418820c2),(115,p 0x6cd62c992940f3491c318818c2),(477,p 0xd630294a)] ?_
  decide +kernel

theorem step15316 : Forces 14 118 10 [1,3,0,0,0,0,5,7,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step15317 : Forces 14 118 10 [1,3,9,0,0,0,5,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step52874 : Forces 14 118 12 [1,3,0,9,0,0,5,7,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step52875 : Forces 14 118 12 [1,3,11,9,0,0,5,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step135640 : Forces 14 118 14 [1,3,0,9,11,0,5,7,0,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135641 : Forces 14 118 14 [1,3,13,9,11,0,5,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step174317 : Forces 14 118 16 [1,3,0,9,11,13,5,7,0,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step174318 : Forces 14 118 16 [1,3,15,9,11,13,5,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step185078 : Forces 14 118 18 [1,3,0,9,11,13,5,7,15,0,6,8,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185079 : Forces 14 118 18 [1,3,17,9,11,13,5,7,15,0,6,8,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step185080 : Forces 14 118 18 [1,3,0,9,11,13,5,7,15,17,6,8,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step181132 : Forces 14 118 17 [1,3,0,9,11,13,5,7,15,0,6,8,2] [] Required := by
  refine splitGap ?_ step185078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174319 : Forces 14 118 16 [1,3,0,9,11,13,5,7,15,0,6,8,2] [] Required := by
  refine advance 10 13 ?_ step181132
  decide +kernel

theorem step174320 : Forces 14 118 16 [1,3,0,9,11,13,5,7,0,15,6,8,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step162224 : Forces 14 118 15 [1,3,0,9,11,13,5,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step174317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174319⟩, step174320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135642 : Forces 14 118 14 [1,3,0,9,11,13,5,7,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162224
  decide +kernel

theorem step135643 : Forces 14 118 14 [1,3,0,9,11,0,5,7,13,0,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step135644 : Forces 14 118 14 [1,3,0,9,11,0,5,7,0,13,6,8,2] [] Required := by
  refine priced 10004 [(556,p 0x6cb4a05a4e4c831441882c518828c2),(833,p 0x2a4a50252722398a24418820c2),(278,p 0x318c)] ?_
  decide +kernel

theorem step92230 : Forces 14 118 13 [1,3,0,9,11,0,5,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step135640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135641⟩, True.intro⟩, True.intro⟩, step135642⟩, True.intro⟩, True.intro⟩, step135643⟩, step135644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52876 : Forces 14 118 12 [1,3,0,9,11,0,5,7,0,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step92230
  decide +kernel

theorem step52877 : Forces 14 118 12 [1,3,0,9,0,11,5,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step135645 : Forces 14 118 14 [1,3,0,9,0,0,5,7,11,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step135646 : Forces 14 118 14 [1,3,13,9,0,0,5,7,11,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step135647 : Forces 14 118 14 [1,3,0,9,13,0,5,7,11,0,6,8,2] [] Required := by
  refine priced 10004 [(556,p 0xd9aa48b5205a8e4c831439882c518828c2),(1666,p 0xb528398c1c318818c2),(1667,p 0x318c)] ?_
  decide +kernel

theorem step135648 : Forces 14 118 14 [1,3,0,9,0,13,5,7,11,0,6,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135649 : Forces 14 118 14 [1,3,0,9,0,0,5,7,11,13,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step92231 : Forces 14 118 13 [1,3,0,9,0,0,5,7,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step135645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135646⟩, True.intro⟩, step135647⟩, step135648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52878 : Forces 14 118 12 [1,3,0,9,0,0,5,7,11,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step92231
  decide +kernel

theorem step52879 : Forces 14 118 12 [1,3,0,9,0,0,5,7,0,11,6,8,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a239482c518828c2),(641,p 0xa94940949c89e314824418820c2),(513,p 0x294a)] ?_
  decide +kernel

theorem step28689 : Forces 14 118 11 [1,3,0,9,0,0,5,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step52874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52875⟩, True.intro⟩, step52876⟩, step52877⟩, True.intro⟩, True.intro⟩, step52878⟩, step52879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15318 : Forces 14 118 10 [1,3,0,9,0,0,5,7,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step28689
  decide +kernel

theorem step52880 : Forces 14 118 12 [1,3,0,0,9,0,5,7,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step52881 : Forces 14 118 12 [1,3,11,0,9,0,5,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step135650 : Forces 14 118 14 [1,3,0,11,9,0,5,7,0,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135651 : Forces 14 118 14 [1,3,13,11,9,0,5,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step135652 : Forces 14 118 14 [1,3,0,11,9,13,5,7,0,0,6,8,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step135653 : Forces 14 118 14 [1,3,0,11,9,0,5,7,13,0,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step174321 : Forces 14 118 16 [1,3,0,11,9,0,5,7,0,13,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step174322 : Forces 14 118 16 [1,3,15,11,9,0,5,7,0,13,6,8,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step174323 : Forces 14 118 16 [1,3,0,11,9,15,5,7,0,13,6,8,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step174324 : Forces 14 118 16 [1,3,0,11,9,0,5,7,15,13,6,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step162225 : Forces 14 118 15 [1,3,0,11,9,0,5,7,0,13,6,8,2] [] Required := by
  refine splitGap ?_ step174321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174322⟩, True.intro⟩, True.intro⟩, step174323⟩, True.intro⟩, True.intro⟩, step174324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135654 : Forces 14 118 14 [1,3,0,11,9,0,5,7,0,13,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162225
  decide +kernel

theorem step92232 : Forces 14 118 13 [1,3,0,11,9,0,5,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step135650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135651⟩, True.intro⟩, True.intro⟩, step135652⟩, True.intro⟩, True.intro⟩, step135653⟩, step135654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52882 : Forces 14 118 12 [1,3,0,11,9,0,5,7,0,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step92232
  decide +kernel

theorem step52883 : Forces 14 118 12 [1,3,0,0,9,11,5,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step52884 : Forces 14 118 12 [1,3,0,0,9,0,5,7,11,0,6,8,2] [] Required := by
  refine priced 5002 [(278,p 0x1b354916a40b51c99262912c518828c2),(833,p 0x2d4a0e630b1c318818c2),(278,p 0x63182108)] ?_
  decide +kernel

theorem step52885 : Forces 14 118 12 [1,3,0,0,9,0,5,7,0,11,6,8,2] [] Required := by
  refine priced 10003 [(556,p 0xd96940b49c990628f2c518828c2),(555,p 0xa92940949c88e628b1c318818c2),(1111,p 0x25290e630b1c318818c2),(1111,p 0x2108)] ?_
  decide +kernel

theorem step28690 : Forces 14 118 11 [1,3,0,0,9,0,5,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step52880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52881⟩, step52882⟩, True.intro⟩, step52883⟩, True.intro⟩, True.intro⟩, step52884⟩, step52885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15319 : Forces 14 118 10 [1,3,0,0,9,0,5,7,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step28690
  decide +kernel

theorem step15320 : Forces 14 118 10 [1,3,0,0,0,9,5,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step15321 : Forces 14 118 10 [1,3,0,0,0,0,5,7,9,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step15322 : Forces 14 118 10 [1,3,0,0,0,0,5,7,0,9,6,8,2] [] Required := by
  refine priced 10002 [(556,p 0x1729281293913cd24418820c2),(555,p 0x1729281293913cb24418820c2),(556,p 0x1529281293913cb24418820c2),(555,p 0x94a47962108),(2222,p 0x294a)] ?_
  decide +kernel

theorem step7426 : Forces 14 118 9 [1,3,0,0,0,0,5,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step15316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15317⟩, step15318⟩, step15319⟩, step15320⟩, True.intro⟩, True.intro⟩, step15321⟩, step15322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3206 : Forces 14 118 8 [1,3,0,0,0,0,5,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step7419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7420⟩, step7421⟩, step7422⟩, step7423⟩, True.intro⟩, True.intro⟩, step7424⟩, step7425⟩, True.intro⟩, step7426⟩, True.intro⟩
  decide +kernel

theorem step7427 : Forces 14 118 9 [1,3,0,0,0,0,5,0,7,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524b94839344f34518828c2),(2,p 0x366b166ca524a9283913cd24418820c2),(2,p 0xd9ac58a528990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7428 : Forces 14 118 9 [1,3,8,0,0,0,5,0,7,0,6,0,2] [] Required := by
  refine priced 10002 [(116,p 0x1b358b366a925ca41c9a678e41862083102),(175,p 0x1b358b366a925ca41c9a268a41852082902),(1221,p 0x1b358b2e5a924c941c79e58841842082102),(610,p 0x1b358b2e52924c841c79a2108),(87,p 0x6cd62c52944c841c79a2108)] ?_
  decide +kernel

theorem step15323 : Forces 14 118 10 [1,3,0,8,0,0,5,0,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15324 : Forces 14 118 10 [1,3,9,8,0,0,5,0,7,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step15325 : Forces 14 118 10 [1,3,0,8,9,0,5,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ac59b35492e520e4c8314398834518828c2),(170,p 0xd9ac5972d49264a0e4c831439882c518828c2),(339,p 0xc6304210)] ?_
  decide +kernel

theorem step15326 : Forces 14 118 10 [1,3,0,8,0,9,5,0,7,0,6,0,2] [] Required := by
  refine priced 10002 [(476,p 0xd9ac59b35492a520e25062239482c518828c2),(238,p 0xd9ac59b2d492a4a0e25061e394824418820c2),(238,p 0xd9ac5992d49264a0e25061e394824418820c2),(238,p 0xd9ac5992d49264a0e25061e314824418820c2),(239,p 0xd9ac5992d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step15327 : Forces 14 118 10 [1,3,0,8,0,0,5,9,7,0,6,0,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ac59b354916a40b51c9a641482c518828c2),(666,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step15328 : Forces 14 118 10 [1,3,0,8,0,0,5,0,7,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28691 : Forces 14 118 11 [1,3,0,8,0,0,5,0,7,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28692 : Forces 14 118 11 [1,3,10,8,0,0,5,0,7,0,6,9,2] [] Required := by
  refine priced 8 [(1,p 0x325a924c941c79e2948),(1,p 0xa94a49321071e294a),(1,p 0x529421081e294a)] ?_
  decide +kernel

theorem step28693 : Forces 14 118 11 [1,3,0,8,10,0,5,0,7,0,6,9,2] [] Required := by
  refine priced 10001 [(556,p 0x1b35492e520e4c831439882c518828c2),(555,p 0x1b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step28694 : Forces 14 118 11 [1,3,0,8,0,10,5,0,7,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28695 : Forces 14 118 11 [1,3,0,8,0,0,5,10,7,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step28696 : Forces 14 118 11 [1,3,0,8,0,0,5,0,7,10,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step15329 : Forces 14 118 10 [1,3,0,8,0,0,5,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step28691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28692⟩, True.intro⟩, step28693⟩, step28694⟩, True.intro⟩, step28695⟩, True.intro⟩, step28696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7429 : Forces 14 118 9 [1,3,0,8,0,0,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step15323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15324⟩, True.intro⟩, step15325⟩, step15326⟩, True.intro⟩, step15327⟩, True.intro⟩, step15328⟩, True.intro⟩, step15329⟩, True.intro⟩
  decide +kernel

theorem step15330 : Forces 14 118 10 [1,3,0,0,8,0,5,0,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15331 : Forces 14 118 10 [1,3,9,0,8,0,5,0,7,0,6,0,2] [] Required := by
  refine priced 10003 [(167,p 0xd9ac59b35492e5a0e4c931478c41852082902),(1500,p 0xd9ac5972d49264a0e3c731458841842082102),(166,p 0xd9ac597294926420e3c73142108),(500,p 0xd9ac597294926420e3c63142108)] ?_
  decide +kernel

theorem step15332 : Forces 14 118 10 [1,3,0,9,8,0,5,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ac59b35492e520e4c8314398834518828c2),(170,p 0xd9ac5972d49264a0e4c831439882c518828c2),(339,p 0xc6304210)] ?_
  decide +kernel

theorem step15333 : Forces 14 118 10 [1,3,0,0,8,9,5,0,7,0,6,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step15334 : Forces 14 118 10 [1,3,0,0,8,0,5,9,7,0,6,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step15335 : Forces 14 118 10 [1,3,0,0,8,0,5,0,7,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28697 : Forces 14 118 11 [1,3,0,0,8,0,5,0,7,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28698 : Forces 14 118 11 [1,3,10,0,8,0,5,0,7,0,6,9,2] [] Required := by
  refine priced 8 [(1,p 0x192d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step28699 : Forces 14 118 11 [1,3,0,10,8,0,5,0,7,0,6,9,2] [] Required := by
  refine priced 10001 [(556,p 0x1b35492e520e4c831439882c518828c2),(555,p 0x1b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step28700 : Forces 14 118 11 [1,3,0,0,8,10,5,0,7,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28701 : Forces 14 118 11 [1,3,0,0,8,0,5,10,7,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step28702 : Forces 14 118 11 [1,3,0,0,8,0,5,0,7,10,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step15336 : Forces 14 118 10 [1,3,0,0,8,0,5,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step28697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28698⟩, step28699⟩, True.intro⟩, step28700⟩, True.intro⟩, step28701⟩, True.intro⟩, step28702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7430 : Forces 14 118 9 [1,3,0,0,8,0,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step15330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15331⟩, step15332⟩, True.intro⟩, step15333⟩, True.intro⟩, step15334⟩, True.intro⟩, step15335⟩, True.intro⟩, step15336⟩, True.intro⟩
  decide +kernel

theorem step15337 : Forces 14 118 10 [1,3,0,0,0,8,5,0,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c4a0c44f34518828c2),(2,p 0x1b358b36529254941c420c3cd24418820c2),(2,p 0x366b16294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15338 : Forces 14 118 10 [1,3,9,0,0,8,5,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step15339 : Forces 14 118 10 [1,3,0,9,0,8,5,0,7,0,6,0,2] [] Required := by
  refine priced 10002 [(476,p 0xd9ac59b35492a520e25062239482c518828c2),(238,p 0xd9ac59b2d492a4a0e25061e394824418820c2),(238,p 0xd9ac5992d49264a0e25061e394824418820c2),(238,p 0xd9ac5992d49264a0e25061e314824418820c2),(239,p 0xd9ac5992d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step15340 : Forces 14 118 10 [1,3,0,0,9,8,5,0,7,0,6,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step15341 : Forces 14 118 10 [1,3,0,0,0,8,5,9,7,0,6,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step15342 : Forces 14 118 10 [1,3,0,0,0,8,5,0,7,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c4a0c44f34518828c2),(2,p 0x6cd62c6b1454941c420c3cd24418820c2),(2,p 0x1b358b26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28703 : Forces 14 118 11 [1,3,0,0,0,8,5,0,7,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step28704 : Forces 14 118 11 [1,3,10,0,0,8,5,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step28705 : Forces 14 118 11 [1,3,0,10,0,8,5,0,7,0,6,9,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step92233 : Forces 14 118 13 [1,3,0,0,10,8,5,0,7,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step92234 : Forces 14 118 13 [1,3,12,0,10,8,5,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step92235 : Forces 14 118 13 [1,3,0,12,10,8,5,0,7,0,6,9,2] [] Required := by
  refine priced 6 [(1,p 0x365a924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step92236 : Forces 14 118 13 [1,3,0,0,10,8,5,12,7,0,6,9,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92237 : Forces 14 118 13 [1,3,0,0,10,8,5,0,7,12,6,9,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step52886 : Forces 14 118 12 [1,3,0,0,10,8,5,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step92233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92234⟩, step92235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92236⟩, True.intro⟩, step92237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28706 : Forces 14 118 11 [1,3,0,0,10,8,5,0,7,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step52886
  decide +kernel

theorem step28707 : Forces 14 118 11 [1,3,0,0,0,8,5,10,7,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step28708 : Forces 14 118 11 [1,3,0,0,0,8,5,0,7,10,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step15343 : Forces 14 118 10 [1,3,0,0,0,8,5,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step28703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28704⟩, step28705⟩, step28706⟩, True.intro⟩, True.intro⟩, step28707⟩, True.intro⟩, step28708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7431 : Forces 14 118 9 [1,3,0,0,0,8,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step15337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15338⟩, step15339⟩, step15340⟩, True.intro⟩, True.intro⟩, step15341⟩, True.intro⟩, step15342⟩, True.intro⟩, step15343⟩, True.intro⟩
  decide +kernel

theorem step7432 : Forces 14 118 9 [1,3,0,0,0,0,5,8,7,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b366a922d4816a3934d12c518828c2),(1,p 0x6cd62cb94a4912cb24318818c2),(1,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step7433 : Forces 14 118 9 [1,3,0,0,0,0,5,0,7,8,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624b94839344f34518828c2),(2,p 0xd9ac58d628a9283913cd24418820c2),(2,p 0x6cd62c990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15344 : Forces 14 118 10 [1,3,0,0,0,0,5,0,7,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step15345 : Forces 14 118 10 [1,3,9,0,0,0,5,0,7,0,6,8,2] [] Required := by
  refine priced 10000 [(1143,p 0x365a924c941c89e58841842082102),(571,p 0x2e52924c941c79a58841842082102),(286,p 0x52944c841c7962108),(857,p 0x14a5084207962108),(286,p 0x14a5084206962108)] ?_
  decide +kernel

theorem step52887 : Forces 14 118 12 [1,3,0,9,0,0,5,0,7,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step52888 : Forces 14 118 12 [1,3,11,9,0,0,5,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step92238 : Forces 14 118 13 [1,3,0,9,11,0,5,0,7,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92239 : Forces 14 118 13 [1,3,12,9,11,0,5,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step135655 : Forces 14 118 14 [1,3,0,9,11,12,5,0,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135656 : Forces 14 118 14 [1,3,13,9,11,12,5,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step135657 : Forces 14 118 14 [1,3,0,9,11,12,5,13,7,0,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step135658 : Forces 14 118 14 [1,3,0,9,11,12,5,0,7,13,6,8,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step92240 : Forces 14 118 13 [1,3,0,9,11,12,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step135655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135657⟩, True.intro⟩, step135658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135659 : Forces 14 118 14 [1,3,0,9,11,0,5,12,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135660 : Forces 14 118 14 [1,3,13,9,11,0,5,12,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step135661 : Forces 14 118 14 [1,3,0,9,11,13,5,12,7,0,6,8,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step135662 : Forces 14 118 14 [1,3,0,9,11,0,5,12,7,13,6,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step92241 : Forces 14 118 13 [1,3,0,9,11,0,5,12,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step135659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135660⟩, True.intro⟩, True.intro⟩, step135661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92242 : Forces 14 118 13 [1,3,0,9,11,0,5,0,7,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52889 : Forces 14 118 12 [1,3,0,9,11,0,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step92238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92239⟩, True.intro⟩, True.intro⟩, step92240⟩, True.intro⟩, step92241⟩, True.intro⟩, step92242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52890 : Forces 14 118 12 [1,3,0,9,0,11,5,0,7,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step52891 : Forces 14 118 12 [1,3,0,9,0,0,5,11,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step52892 : Forces 14 118 12 [1,3,0,9,0,0,5,0,7,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28709 : Forces 14 118 11 [1,3,0,9,0,0,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step52887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52888⟩, True.intro⟩, step52889⟩, step52890⟩, True.intro⟩, step52891⟩, True.intro⟩, step52892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15346 : Forces 14 118 10 [1,3,0,9,0,0,5,0,7,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step28709
  decide +kernel

theorem step52893 : Forces 14 118 12 [1,3,0,0,9,0,5,0,7,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step52894 : Forces 14 118 12 [1,3,11,0,9,0,5,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step92243 : Forces 14 118 13 [1,3,0,11,9,0,5,0,7,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92244 : Forces 14 118 13 [1,3,12,11,9,0,5,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step135663 : Forces 14 118 14 [1,3,0,11,9,12,5,0,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135664 : Forces 14 118 14 [1,3,13,11,9,12,5,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step135665 : Forces 14 118 14 [1,3,0,11,9,12,5,13,7,0,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step135666 : Forces 14 118 14 [1,3,0,11,9,12,5,0,7,13,6,8,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step92245 : Forces 14 118 13 [1,3,0,11,9,12,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step135663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135665⟩, True.intro⟩, step135666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135667 : Forces 14 118 14 [1,3,0,11,9,0,5,12,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135668 : Forces 14 118 14 [1,3,13,11,9,0,5,12,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step174325 : Forces 14 118 16 [1,3,0,11,9,13,5,12,7,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174326 : Forces 14 118 16 [1,3,15,11,9,13,5,12,7,0,6,8,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step174327 : Forces 14 118 16 [1,3,0,11,9,13,5,12,7,15,6,8,2] [] Required := by
  refine collision 3 7 8 13 38 ?_
  decide +kernel

theorem step162226 : Forces 14 118 15 [1,3,0,11,9,13,5,12,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step174325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135669 : Forces 14 118 14 [1,3,0,11,9,13,5,12,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162226
  decide +kernel

theorem step135670 : Forces 14 118 14 [1,3,0,11,9,0,5,12,7,13,6,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step92246 : Forces 14 118 13 [1,3,0,11,9,0,5,12,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step135667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135668⟩, True.intro⟩, True.intro⟩, step135669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92247 : Forces 14 118 13 [1,3,0,11,9,0,5,0,7,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52895 : Forces 14 118 12 [1,3,0,11,9,0,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step92243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92244⟩, True.intro⟩, True.intro⟩, step92245⟩, True.intro⟩, step92246⟩, True.intro⟩, step92247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52896 : Forces 14 118 12 [1,3,0,0,9,11,5,0,7,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step52897 : Forces 14 118 12 [1,3,0,0,9,0,5,11,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step52898 : Forces 14 118 12 [1,3,0,0,9,0,5,0,7,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28710 : Forces 14 118 11 [1,3,0,0,9,0,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step52893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52894⟩, step52895⟩, True.intro⟩, step52896⟩, True.intro⟩, step52897⟩, True.intro⟩, step52898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15347 : Forces 14 118 10 [1,3,0,0,9,0,5,0,7,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step28710
  decide +kernel

theorem step15348 : Forces 14 118 10 [1,3,0,0,0,9,5,0,7,0,6,8,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step15349 : Forces 14 118 10 [1,3,0,0,0,0,5,9,7,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step15350 : Forces 14 118 10 [1,3,0,0,0,0,5,0,7,9,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step7434 : Forces 14 118 9 [1,3,0,0,0,0,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step15344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15345⟩, step15346⟩, step15347⟩, step15348⟩, True.intro⟩, step15349⟩, True.intro⟩, step15350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3207 : Forces 14 118 8 [1,3,0,0,0,0,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step7427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7428⟩, step7429⟩, step7430⟩, step7431⟩, True.intro⟩, step7432⟩, True.intro⟩, step7433⟩, True.intro⟩, step7434⟩, True.intro⟩
  decide +kernel

theorem step3208 : Forces 14 118 8 [1,3,0,0,0,0,5,0,0,7,6,0,2] [] Required := by
  refine priced 10002 [(216,p 0x366b16358a36b96839344f34518828c2),(16,p 0x366b16358a36b94839344f34518828c2),(216,p 0x366b16358a36b94839144f2c518828c2),(201,p 0x366b16358a32a92839144f2c418820c2),(155,p 0x366b16358a2ea9283913cd2c418820c2),(31,p 0x366b16358a2ea9283913cd24418820c2),(185,p 0x366b16358a2ea9283913cb24418820c2),(170,p 0x366b16358a2aa9283913cb24418820c2),(16,p 0x366b16358a2a89083913cb24418820c2),(262,p 0x366b16358a2a89083913cb1c318818c2),(16,p 0x366b16358a2a890838f3cb1c318818c2)] ?_
  decide +kernel

theorem step7435 : Forces 14 118 9 [1,3,0,0,0,0,5,0,0,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step7436 : Forces 14 118 9 [1,3,8,0,0,0,5,0,0,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x154c84206962108)] ?_
  decide +kernel

end Pure14L118
