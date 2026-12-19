import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8586 : Forces 13 101 7 [1,0,0,0,4,0,5,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839320c51e5962882),(1,p 0x19316a3299283911cc51a4922082),(1,p 0x19316a26990838f18c51638e1882)] ?_
  decide +kernel

theorem step41258 : Forces 13 101 9 [1,6,0,0,4,0,5,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85479 : Forces 13 101 10 [1,6,8,0,4,0,5,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step85480 : Forces 13 101 10 [1,6,8,9,4,0,5,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step85481 : Forces 13 101 10 [1,6,8,0,4,9,5,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step85482 : Forces 13 101 10 [1,6,8,0,4,0,5,9,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step85483 : Forces 13 101 10 [1,6,8,0,4,0,5,0,9,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d431692a520e44831468a41852082902),(417,p 0xc98b50c5a4a90838f1cc5162106),(417,p 0x19316a26420e3c73142908),(208,p 0x19316a22420e3c73142908)] ?_
  decide +kernel

theorem step85484 : Forces 13 101 10 [1,6,8,0,4,0,5,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step41259 : Forces 13 101 9 [1,6,8,0,4,0,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85480⟩, True.intro⟩, step85481⟩, True.intro⟩, step85482⟩, step85483⟩, True.intro⟩, step85484⟩, True.intro⟩
  decide +kernel

theorem step41260 : Forces 13 101 9 [1,6,0,8,4,0,5,0,0,3,0,2] [] Required := by
  refine priced 10003 [(263,p 0x64c5a8cb2520e44831439882c518828c2),(790,p 0x64c5a8caa520e44831439882c518828c2),(526,p 0x64c5a8aa2420e3c631418c6)] ?_
  decide +kernel

theorem step41261 : Forces 13 101 9 [1,6,0,0,4,8,5,0,0,3,0,2] [] Required := by
  refine priced 10005 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(625,p 0x19316a2a890838d1c318818c2),(833,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step85485 : Forces 13 101 10 [1,6,0,0,4,0,5,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step146778 : Forces 13 101 11 [1,6,9,0,4,0,5,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146779 : Forces 13 101 11 [1,6,9,10,4,0,5,8,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step146780 : Forces 13 101 11 [1,6,9,0,4,10,5,8,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step146781 : Forces 13 101 11 [1,6,9,0,4,0,5,8,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146782 : Forces 13 101 11 [1,6,9,0,4,0,5,8,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step85486 : Forces 13 101 10 [1,6,9,0,4,0,5,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146779⟩, True.intro⟩, step146780⟩, True.intro⟩, True.intro⟩, step146781⟩, True.intro⟩, step146782⟩, True.intro⟩
  decide +kernel

theorem step85487 : Forces 13 101 10 [1,6,0,9,4,0,5,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step85488 : Forces 13 101 10 [1,6,0,0,4,9,5,8,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step85489 : Forces 13 101 10 [1,6,0,0,4,0,5,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step146783 : Forces 13 101 11 [1,6,0,0,4,0,5,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step441247 : Forces 13 101 16 [1,6,10,0,4,0,5,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step441248 : Forces 13 101 16 [1,6,10,15,4,0,5,8,0,3,9,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step441249 : Forces 13 101 16 [1,6,10,0,4,15,5,8,0,3,9,2] [] Required := by
  refine priced 10000 [(3333,p 0xa4a42908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step441250 : Forces 13 101 16 [1,6,10,0,4,0,5,8,15,3,9,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(417,p 0x1120c5162906)] ?_
  decide +kernel

theorem step424148 : Forces 13 101 15 [1,6,10,0,4,0,5,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step441247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441248⟩, True.intro⟩, step441249⟩, True.intro⟩, True.intro⟩, step441250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387418 : Forces 13 101 14 [1,6,10,0,4,0,5,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424148
  decide +kernel

theorem step318388 : Forces 13 101 13 [1,6,10,0,4,0,5,8,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step387418
  decide +kernel

theorem step225130 : Forces 13 101 12 [1,6,10,0,4,0,5,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318388
  decide +kernel

theorem step146784 : Forces 13 101 11 [1,6,10,0,4,0,5,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225130
  decide +kernel

theorem step146785 : Forces 13 101 11 [1,6,0,10,4,0,5,8,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step146786 : Forces 13 101 11 [1,6,0,0,4,10,5,8,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step146787 : Forces 13 101 11 [1,6,0,0,4,0,5,8,10,3,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step85490 : Forces 13 101 10 [1,6,0,0,4,0,5,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step146783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146784⟩, step146785⟩, True.intro⟩, step146786⟩, True.intro⟩, True.intro⟩, step146787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41262 : Forces 13 101 9 [1,6,0,0,4,0,5,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85486⟩, step85487⟩, True.intro⟩, step85488⟩, True.intro⟩, True.intro⟩, step85489⟩, True.intro⟩, step85490⟩, True.intro⟩
  decide +kernel

theorem step85491 : Forces 13 101 10 [1,6,0,0,4,0,5,0,8,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85492 : Forces 13 101 10 [1,6,9,0,4,0,5,0,8,3,0,2] [] Required := by
  refine priced 10004 [(114,p 0x3262d4316932620e54a31478e41862083102),(568,p 0x3262d431692a520e44831478a41852082902),(454,p 0xc98b50c5a4a92838f1cc5162106),(455,p 0xc98b50c5a4990838f1cc5162106)] ?_
  decide +kernel

theorem step85493 : Forces 13 101 10 [1,6,0,9,4,0,5,0,8,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step85494 : Forces 13 101 10 [1,6,0,0,4,9,5,0,8,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0x3262d43169325a0e290614828f3c618830c2),(681,p 0xc98b50c5a4a90838d24318818c2),(455,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step85495 : Forces 13 101 10 [1,6,0,0,4,0,5,9,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step85496 : Forces 13 101 10 [1,6,0,0,4,0,5,0,8,3,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step41263 : Forces 13 101 9 [1,6,0,0,4,0,5,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step85491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85492⟩, step85493⟩, True.intro⟩, step85494⟩, True.intro⟩, step85495⟩, True.intro⟩, True.intro⟩, step85496⟩, True.intro⟩
  decide +kernel

theorem step85497 : Forces 13 101 10 [1,6,0,0,4,0,5,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85498 : Forces 13 101 10 [1,6,9,0,4,0,5,0,0,3,8,2] [] Required := by
  refine priced 10001 [(476,p 0x32990838f1cc5162106),(953,p 0x2a890838f1cc5162106),(476,p 0xaa2420e3c73142908),(2381,p 0x2a89083863182908)] ?_
  decide +kernel

theorem step85499 : Forces 13 101 10 [1,6,0,9,4,0,5,0,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step85500 : Forces 13 101 10 [1,6,0,0,4,9,5,0,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step318389 : Forces 13 101 13 [1,6,0,0,4,0,5,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step441251 : Forces 13 101 16 [1,6,12,0,4,0,5,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step441252 : Forces 13 101 16 [1,6,12,15,4,0,5,9,0,3,8,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step441253 : Forces 13 101 16 [1,6,12,0,4,15,5,9,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step441254 : Forces 13 101 16 [1,6,12,0,4,0,5,9,15,3,8,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step424149 : Forces 13 101 15 [1,6,12,0,4,0,5,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step441251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441252⟩, True.intro⟩, step441253⟩, True.intro⟩, True.intro⟩, step441254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387419 : Forces 13 101 14 [1,6,12,0,4,0,5,9,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step424149
  decide +kernel

theorem step318390 : Forces 13 101 13 [1,6,12,0,4,0,5,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387419
  decide +kernel

theorem step441255 : Forces 13 101 16 [1,6,0,12,4,0,5,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step450259 : Forces 13 101 18 [1,6,15,12,4,0,5,9,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step450260 : Forces 13 101 18 [1,6,15,12,4,17,5,9,0,3,8,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step450261 : Forces 13 101 18 [1,6,15,12,4,0,5,9,17,3,8,2] [] Required := by
  refine collision 1 5 7 11 37 ?_
  decide +kernel

theorem step448240 : Forces 13 101 17 [1,6,15,12,4,0,5,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step450259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450260⟩, True.intro⟩, True.intro⟩, step450261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441256 : Forces 13 101 16 [1,6,15,12,4,0,5,9,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step448240
  decide +kernel

theorem step450262 : Forces 13 101 18 [1,6,0,12,4,15,5,9,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450263 : Forces 13 101 18 [1,6,17,12,4,15,5,9,0,3,8,2] [] Required := by
  refine collision 2 4 5 8 29 ?_
  decide +kernel

theorem step450264 : Forces 13 101 18 [1,6,0,12,4,15,5,9,17,3,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step448241 : Forces 13 101 17 [1,6,0,12,4,15,5,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step450262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441257 : Forces 13 101 16 [1,6,0,12,4,15,5,9,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step448241
  decide +kernel

theorem step441258 : Forces 13 101 16 [1,6,0,12,4,0,5,9,15,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831431882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step424150 : Forces 13 101 15 [1,6,0,12,4,0,5,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step441255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441256⟩, True.intro⟩, True.intro⟩, step441257⟩, True.intro⟩, True.intro⟩, step441258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387420 : Forces 13 101 14 [1,6,0,12,4,0,5,9,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step424150
  decide +kernel

theorem step318391 : Forces 13 101 13 [1,6,0,12,4,0,5,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387420
  decide +kernel

theorem step318392 : Forces 13 101 13 [1,6,0,0,4,12,5,9,0,3,8,2] [] Required := by
  refine priced 8 [(1,p 0xa92940b1c318818c2),(1,p 0x14948b1c318818c2),(1,p 0x29291618c6),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step318393 : Forces 13 101 13 [1,6,0,0,4,0,5,9,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step225131 : Forces 13 101 12 [1,6,0,0,4,0,5,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318390⟩, step318391⟩, True.intro⟩, step318392⟩, True.intro⟩, True.intro⟩, step318393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146788 : Forces 13 101 11 [1,6,0,0,4,0,5,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225131
  decide +kernel

theorem step85501 : Forces 13 101 10 [1,6,0,0,4,0,5,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146788
  decide +kernel

theorem step85502 : Forces 13 101 10 [1,6,0,0,4,0,5,0,9,3,8,2] [] Required := by
  refine priced 10001 [(351,p 0x64a41c88e628f2c518828c2),(175,p 0x54941c78e628d2c418820c2),(351,p 0x54941c78e628d24318818c2),(702,p 0x4c941c78e628d24318818c2),(351,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step41264 : Forces 13 101 9 [1,6,0,0,4,0,5,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85498⟩, step85499⟩, True.intro⟩, step85500⟩, True.intro⟩, step85501⟩, step85502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18633 : Forces 13 101 8 [1,6,0,0,4,0,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41259⟩, step41260⟩, True.intro⟩, step41261⟩, True.intro⟩, step41262⟩, step41263⟩, True.intro⟩, step41264⟩, True.intro⟩
  decide +kernel

theorem step8587 : Forces 13 101 7 [1,6,0,0,4,0,5,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18633
  decide +kernel

theorem step18634 : Forces 13 101 8 [1,0,6,0,4,0,5,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step85503 : Forces 13 101 10 [1,7,6,0,4,0,5,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step85504 : Forces 13 101 10 [1,7,6,9,4,0,5,0,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step85505 : Forces 13 101 10 [1,7,6,0,4,9,5,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step85506 : Forces 13 101 10 [1,7,6,0,4,0,5,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step85507 : Forces 13 101 10 [1,7,6,0,4,0,5,0,9,3,0,2] [] Required := by
  refine priced 10004 [(114,p 0x3262d4316932620e54a31478e41862083102),(568,p 0x3262d431692a520e44831478a41852082902),(454,p 0xc98b50c5a4a92838f1cc5162106),(455,p 0xc98b50c5a4990838f1cc5162106)] ?_
  decide +kernel

theorem step85508 : Forces 13 101 10 [1,7,6,0,4,0,5,0,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41265 : Forces 13 101 9 [1,7,6,0,4,0,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85504⟩, True.intro⟩, step85505⟩, True.intro⟩, step85506⟩, step85507⟩, True.intro⟩, step85508⟩, True.intro⟩
  decide +kernel

theorem step18635 : Forces 13 101 8 [1,7,6,0,4,0,5,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41265
  decide +kernel

theorem step18636 : Forces 13 101 8 [1,0,6,7,4,0,5,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step18637 : Forces 13 101 8 [1,0,6,0,4,7,5,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step41266 : Forces 13 101 9 [1,0,6,0,4,0,5,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step146789 : Forces 13 101 11 [1,8,6,0,4,0,5,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146790 : Forces 13 101 11 [1,8,6,10,4,0,5,7,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step146791 : Forces 13 101 11 [1,8,6,0,4,10,5,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step146792 : Forces 13 101 11 [1,8,6,0,4,0,5,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146793 : Forces 13 101 11 [1,8,6,0,4,0,5,7,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step85509 : Forces 13 101 10 [1,8,6,0,4,0,5,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146790⟩, True.intro⟩, step146791⟩, True.intro⟩, True.intro⟩, step146792⟩, True.intro⟩, step146793⟩, True.intro⟩
  decide +kernel

theorem step41267 : Forces 13 101 9 [1,8,6,0,4,0,5,7,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85509
  decide +kernel

theorem step41268 : Forces 13 101 9 [1,0,6,8,4,0,5,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step41269 : Forces 13 101 9 [1,0,6,0,4,8,5,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step41270 : Forces 13 101 9 [1,0,6,0,4,0,5,7,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step85510 : Forces 13 101 10 [1,0,6,0,4,0,5,7,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step85511 : Forces 13 101 10 [1,9,6,0,4,0,5,7,0,3,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step85512 : Forces 13 101 10 [1,0,6,9,4,0,5,7,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step85513 : Forces 13 101 10 [1,0,6,0,4,9,5,7,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step85514 : Forces 13 101 10 [1,0,6,0,4,0,5,7,9,3,8,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step41271 : Forces 13 101 9 [1,0,6,0,4,0,5,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step85510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85511⟩, True.intro⟩, step85512⟩, True.intro⟩, step85513⟩, True.intro⟩, True.intro⟩, step85514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18638 : Forces 13 101 8 [1,0,6,0,4,0,5,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41267⟩, True.intro⟩, step41268⟩, True.intro⟩, step41269⟩, True.intro⟩, True.intro⟩, step41270⟩, True.intro⟩, step41271⟩, True.intro⟩
  decide +kernel

theorem step18639 : Forces 13 101 8 [1,0,6,0,4,0,5,0,7,3,0,2] [] Required := by
  refine priced 10002 [(231,p 0x64c5a862d264c41ca94628f1c831e3882),(840,p 0x64c5a862d254941c78e628b1483122082),(421,p 0x64c5a862d254941c78e628b10830e1882),(126,p 0x16b58f18c50e1882)] ?_
  decide +kernel

theorem step41272 : Forces 13 101 9 [1,0,6,0,4,0,5,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step41273 : Forces 13 101 9 [1,8,6,0,4,0,5,0,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41274 : Forces 13 101 9 [1,0,6,8,4,0,5,0,0,3,7,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step41275 : Forces 13 101 9 [1,0,6,0,4,8,5,0,0,3,7,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step225132 : Forces 13 101 12 [1,0,6,0,4,0,5,8,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step225133 : Forces 13 101 12 [1,11,6,0,4,0,5,8,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225134 : Forces 13 101 12 [1,0,6,11,4,0,5,8,0,3,7,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e448314418818c3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step225135 : Forces 13 101 12 [1,0,6,0,4,11,5,8,0,3,7,2] [] Required := by
  refine priced 10000 [(214,p 0x64c4a0624e29261292911c83162882),(143,p 0x1931281493911c83162882),(1786,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step225136 : Forces 13 101 12 [1,0,6,0,4,0,5,8,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step146794 : Forces 13 101 11 [1,0,6,0,4,0,5,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step225132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225133⟩, True.intro⟩, step225134⟩, True.intro⟩, step225135⟩, True.intro⟩, True.intro⟩, step225136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85515 : Forces 13 101 10 [1,0,6,0,4,0,5,8,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146794
  decide +kernel

theorem step41276 : Forces 13 101 9 [1,0,6,0,4,0,5,8,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85515
  decide +kernel

theorem step41277 : Forces 13 101 9 [1,0,6,0,4,0,5,0,8,3,7,2] [] Required := by
  refine priced 10002 [(179,p 0x64a41c78e628d1883162882),(357,p 0x54941c78e628d18830e1882),(893,p 0x54941c78e628b14830e1882),(357,p 0x4c841c78e628b14830e1882),(178,p 0x1321071e318a14840e1882),(357,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step18640 : Forces 13 101 8 [1,0,6,0,4,0,5,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step41272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41273⟩, True.intro⟩, step41274⟩, True.intro⟩, step41275⟩, True.intro⟩, step41276⟩, step41277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8588 : Forces 13 101 7 [1,0,6,0,4,0,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18635⟩, True.intro⟩, step18636⟩, True.intro⟩, step18637⟩, True.intro⟩, step18638⟩, step18639⟩, True.intro⟩, step18640⟩, True.intro⟩
  decide +kernel

theorem step8589 : Forces 13 101 7 [1,0,0,6,4,0,5,0,0,3,0,2] [] Required := by
  refine priced 10000 [(99,p 0xc98b51964c41c99062883105962882),(891,p 0xc98b51954a41c89062873105962882),(99,p 0xc98b51954a41c88e62873105922082),(396,p 0x64c5a8aa2420e3c631438a1082),(347,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step8590 : Forces 13 101 7 [1,0,0,0,4,6,5,0,0,3,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step18641 : Forces 13 101 8 [1,0,0,0,4,0,5,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step85516 : Forces 13 101 10 [1,7,0,0,4,0,5,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step146795 : Forces 13 101 11 [1,7,9,0,4,0,5,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146796 : Forces 13 101 11 [1,7,9,10,4,0,5,6,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step146797 : Forces 13 101 11 [1,7,9,0,4,10,5,6,0,3,0,2] [] Required := by
  refine priced 9998 [(263,p 0x19316a326250312718930c49498e41862083102),(1316,p 0xc98b51525281a2106),(263,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step146798 : Forces 13 101 11 [1,7,9,0,4,0,5,6,10,3,0,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step424151 : Forces 13 101 15 [1,7,9,0,4,0,5,6,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step424152 : Forces 13 101 15 [1,7,9,14,4,0,5,6,0,3,10,2] [] Required := by
  refine priced 8 [(1,p 0x64a4a0524e4483143988)] ?_
  decide +kernel

theorem step424153 : Forces 13 101 15 [1,7,9,0,4,14,5,6,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a02908),(2,p 0x2108)] ?_
  decide +kernel

theorem step424154 : Forces 13 101 15 [1,7,9,0,4,0,5,6,14,3,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step387421 : Forces 13 101 14 [1,7,9,0,4,0,5,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step424151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424152⟩, True.intro⟩, step424153⟩, True.intro⟩, True.intro⟩, step424154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318394 : Forces 13 101 13 [1,7,9,0,4,0,5,6,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387421
  decide +kernel

theorem step225137 : Forces 13 101 12 [1,7,9,0,4,0,5,6,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318394
  decide +kernel

theorem step146799 : Forces 13 101 11 [1,7,9,0,4,0,5,6,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step225137
  decide +kernel

theorem step85517 : Forces 13 101 10 [1,7,9,0,4,0,5,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146796⟩, True.intro⟩, step146797⟩, True.intro⟩, True.intro⟩, step146798⟩, True.intro⟩, step146799⟩, True.intro⟩
  decide +kernel

theorem step85518 : Forces 13 101 10 [1,7,0,9,4,0,5,6,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85519 : Forces 13 101 10 [1,7,0,0,4,9,5,6,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85520 : Forces 13 101 10 [1,7,0,0,4,0,5,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step85521 : Forces 13 101 10 [1,7,0,0,4,0,5,6,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41278 : Forces 13 101 9 [1,7,0,0,4,0,5,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85517⟩, step85518⟩, True.intro⟩, step85519⟩, True.intro⟩, True.intro⟩, step85520⟩, True.intro⟩, step85521⟩, True.intro⟩
  decide +kernel

theorem step18642 : Forces 13 101 8 [1,7,0,0,4,0,5,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41278
  decide +kernel

theorem step41279 : Forces 13 101 9 [1,0,7,0,4,0,5,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step146800 : Forces 13 101 11 [1,8,7,0,4,0,5,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146801 : Forces 13 101 11 [1,8,7,10,4,0,5,6,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step146802 : Forces 13 101 11 [1,8,7,0,4,10,5,6,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step146803 : Forces 13 101 11 [1,8,7,0,4,0,5,6,10,3,0,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step146804 : Forces 13 101 11 [1,8,7,0,4,0,5,6,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step85522 : Forces 13 101 10 [1,8,7,0,4,0,5,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146801⟩, True.intro⟩, step146802⟩, True.intro⟩, True.intro⟩, step146803⟩, True.intro⟩, step146804⟩, True.intro⟩
  decide +kernel

theorem step41280 : Forces 13 101 9 [1,8,7,0,4,0,5,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85522
  decide +kernel

theorem step41281 : Forces 13 101 9 [1,0,7,8,4,0,5,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41282 : Forces 13 101 9 [1,0,7,0,4,8,5,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41283 : Forces 13 101 9 [1,0,7,0,4,0,5,6,8,3,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step41284 : Forces 13 101 9 [1,0,7,0,4,0,5,6,0,3,8,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step18643 : Forces 13 101 8 [1,0,7,0,4,0,5,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step41279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41280⟩, True.intro⟩, step41281⟩, True.intro⟩, step41282⟩, True.intro⟩, True.intro⟩, step41283⟩, True.intro⟩, step41284⟩, True.intro⟩
  decide +kernel

theorem step18644 : Forces 13 101 8 [1,0,0,7,4,0,5,6,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step18645 : Forces 13 101 8 [1,0,0,0,4,7,5,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step18646 : Forces 13 101 8 [1,0,0,0,4,0,5,6,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step18647 : Forces 13 101 8 [1,0,0,0,4,0,5,6,0,3,7,2] [] Required := by
  refine priced 10002 [(575,p 0x19312818939320c5226962882),(201,p 0x19312818939120c51658e1882),(57,p 0x1494911cc51638e1882),(2184,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step8591 : Forces 13 101 7 [1,0,0,0,4,0,5,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18642⟩, step18643⟩, step18644⟩, True.intro⟩, step18645⟩, True.intro⟩, True.intro⟩, step18646⟩, True.intro⟩, step18647⟩, True.intro⟩
  decide +kernel

theorem step8592 : Forces 13 101 7 [1,0,0,0,4,0,5,0,6,3,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step18648 : Forces 13 101 8 [1,0,0,0,4,0,5,0,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step18649 : Forces 13 101 8 [1,7,0,0,4,0,5,0,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18650 : Forces 13 101 8 [1,0,7,0,4,0,5,0,0,3,6,2] [] Required := by
  refine priced 10004 [(556,p 0x1964c41c890628f1883162882),(151,p 0x1954841c88e628b14830e1882),(101,p 0x194c841c78e628b14830e1882),(960,p 0x1544841c78e628b10830e1882),(353,p 0x21080a1082)] ?_
  decide +kernel

theorem step18651 : Forces 13 101 8 [1,0,0,7,4,0,5,0,0,3,6,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step18652 : Forces 13 101 8 [1,0,0,0,4,7,5,0,0,3,6,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step18653 : Forces 13 101 8 [1,0,0,0,4,0,5,7,0,3,6,2] [] Required := by
  refine priced 10002 [(575,p 0x19312818939320c5226962882),(201,p 0x19312818939120c51658e1882),(57,p 0x1494911cc51638e1882),(2184,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step18654 : Forces 13 101 8 [1,0,0,0,4,0,5,0,7,3,6,2] [] Required := by
  refine priced 10002 [(455,p 0xa9283911cc51e5922082),(454,p 0xa9283911cc51a58e1882),(455,p 0x992838f18c51648e1882),(909,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step8593 : Forces 13 101 7 [1,0,0,0,4,0,5,0,0,3,6,2] [] Required := by
  refine splitGap ?_ step18648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18649⟩, step18650⟩, step18651⟩, True.intro⟩, step18652⟩, True.intro⟩, step18653⟩, step18654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3268 : Forces 13 101 6 [1,0,0,0,4,0,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8587⟩, step8588⟩, step8589⟩, True.intro⟩, step8590⟩, True.intro⟩, step8591⟩, step8592⟩, True.intro⟩, step8593⟩, True.intro⟩
  decide +kernel

theorem step8594 : Forces 13 101 7 [1,0,0,0,4,0,0,5,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
