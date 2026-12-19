import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32051 : Forces 13 101 9 [1,3,0,0,5,0,7,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step68165 : Forces 13 101 10 [1,3,8,0,5,0,7,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step68166 : Forces 13 101 10 [1,3,8,9,5,0,7,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step68167 : Forces 13 101 10 [1,3,8,0,5,9,7,6,0,0,0,2] [] Required := by
  refine priced 10007 [(385,p 0x32cb26250312714930a49489041882084102),(769,p 0x6554c94a02108),(1538,p 0x195494a42108),(770,p 0xcaa4a52)] ?_
  decide +kernel

theorem step68168 : Forces 13 101 10 [1,3,8,0,5,0,7,6,9,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step124478 : Forces 13 101 11 [1,3,8,0,5,0,7,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step124479 : Forces 13 101 11 [1,3,8,10,5,0,7,6,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step124480 : Forces 13 101 11 [1,3,8,0,5,10,7,6,0,9,0,2] [] Required := by
  refine priced 10006 [(455,p 0x19316a326250292714930949488e41862083102),(909,p 0x3262d45494a02908),(1363,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step124481 : Forces 13 101 11 [1,3,8,0,5,0,7,6,10,9,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124482 : Forces 13 101 11 [1,3,8,0,5,0,7,6,0,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68169 : Forces 13 101 10 [1,3,8,0,5,0,7,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step124478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124479⟩, True.intro⟩, step124480⟩, True.intro⟩, True.intro⟩, step124481⟩, True.intro⟩, step124482⟩, True.intro⟩
  decide +kernel

theorem step68170 : Forces 13 101 10 [1,3,8,0,5,0,7,6,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32052 : Forces 13 101 9 [1,3,8,0,5,0,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step68165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68166⟩, True.intro⟩, step68167⟩, True.intro⟩, True.intro⟩, step68168⟩, step68169⟩, step68170⟩, True.intro⟩
  decide +kernel

theorem step32053 : Forces 13 101 9 [1,3,0,8,5,0,7,6,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step32054 : Forces 13 101 9 [1,3,0,0,5,8,7,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step68171 : Forces 13 101 10 [1,3,0,0,5,0,7,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c520990628f2c518828c2),(1,p 0x1964c52488e628d24418820c2),(1,p 0x64c52878c628b1c318818c2)] ?_
  decide +kernel

theorem step68172 : Forces 13 101 10 [1,3,9,0,5,0,7,6,8,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step68173 : Forces 13 101 10 [1,3,0,9,5,0,7,6,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step68174 : Forces 13 101 10 [1,3,0,0,5,9,7,6,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step68175 : Forces 13 101 10 [1,3,0,0,5,0,7,6,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step124483 : Forces 13 101 11 [1,3,0,0,5,0,7,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step124484 : Forces 13 101 11 [1,3,10,0,5,0,7,6,8,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step124485 : Forces 13 101 11 [1,3,0,10,5,0,7,6,8,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step124486 : Forces 13 101 11 [1,3,0,0,5,10,7,6,8,0,9,2] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520628e294614a29134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step124487 : Forces 13 101 11 [1,3,0,0,5,0,7,6,8,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step68176 : Forces 13 101 10 [1,3,0,0,5,0,7,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step124483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124484⟩, step124485⟩, True.intro⟩, step124486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32055 : Forces 13 101 9 [1,3,0,0,5,0,7,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step68171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68172⟩, step68173⟩, True.intro⟩, step68174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68175⟩, step68176⟩, True.intro⟩
  decide +kernel

theorem step68177 : Forces 13 101 10 [1,3,0,0,5,0,7,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step68178 : Forces 13 101 10 [1,3,9,0,5,0,7,6,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step124488 : Forces 13 101 11 [1,3,0,9,5,0,7,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124489 : Forces 13 101 11 [1,3,10,9,5,0,7,6,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step124490 : Forces 13 101 11 [1,3,0,9,5,10,7,6,0,8,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step124491 : Forces 13 101 11 [1,3,0,9,5,0,7,6,10,8,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step198331 : Forces 13 101 12 [1,3,0,9,5,0,7,6,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198332 : Forces 13 101 12 [1,3,11,9,5,0,7,6,0,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step198333 : Forces 13 101 12 [1,3,0,9,5,11,7,6,0,8,10,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step198334 : Forces 13 101 12 [1,3,0,9,5,0,7,6,11,8,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(278,p 0x44731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step124492 : Forces 13 101 11 [1,3,0,9,5,0,7,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step198331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198332⟩, True.intro⟩, True.intro⟩, step198333⟩, True.intro⟩, True.intro⟩, step198334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68179 : Forces 13 101 10 [1,3,0,9,5,0,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step124488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124489⟩, True.intro⟩, True.intro⟩, step124490⟩, True.intro⟩, True.intro⟩, step124491⟩, True.intro⟩, step124492⟩, True.intro⟩
  decide +kernel

theorem step124493 : Forces 13 101 11 [1,3,0,0,5,9,7,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step124494 : Forces 13 101 11 [1,3,10,0,5,9,7,6,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step124495 : Forces 13 101 11 [1,3,0,10,5,9,7,6,0,8,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step124496 : Forces 13 101 11 [1,3,0,0,5,9,7,6,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step124497 : Forces 13 101 11 [1,3,0,0,5,9,7,6,0,8,10,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step68180 : Forces 13 101 10 [1,3,0,0,5,9,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step124493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124494⟩, step124495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124496⟩, True.intro⟩, step124497⟩, True.intro⟩
  decide +kernel

theorem step68181 : Forces 13 101 10 [1,3,0,0,5,0,7,6,9,8,0,2] [] Required := by
  refine priced 10000 [(833,p 0x19316a18b48c5a0990628f2c518828c2),(834,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step124498 : Forces 13 101 11 [1,3,0,0,5,0,7,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step124499 : Forces 13 101 11 [1,3,10,0,5,0,7,6,0,8,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step288143 : Forces 13 101 13 [1,3,0,10,5,0,7,6,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288144 : Forces 13 101 13 [1,3,12,10,5,0,7,6,0,8,9,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step288145 : Forces 13 101 13 [1,3,0,10,5,12,7,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step288146 : Forces 13 101 13 [1,3,0,10,5,0,7,6,12,8,9,2] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step198335 : Forces 13 101 12 [1,3,0,10,5,0,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step288143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288144⟩, True.intro⟩, True.intro⟩, step288145⟩, True.intro⟩, True.intro⟩, step288146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124500 : Forces 13 101 11 [1,3,0,10,5,0,7,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198335
  decide +kernel

theorem step124501 : Forces 13 101 11 [1,3,0,0,5,10,7,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step124502 : Forces 13 101 11 [1,3,0,0,5,0,7,6,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step68182 : Forces 13 101 10 [1,3,0,0,5,0,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step124498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124499⟩, step124500⟩, True.intro⟩, step124501⟩, True.intro⟩, True.intro⟩, step124502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32056 : Forces 13 101 9 [1,3,0,0,5,0,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step68177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68178⟩, step68179⟩, True.intro⟩, step68180⟩, True.intro⟩, True.intro⟩, step68181⟩, True.intro⟩, step68182⟩, True.intro⟩
  decide +kernel

theorem step68183 : Forces 13 101 10 [1,3,0,0,5,0,7,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step68184 : Forces 13 101 10 [1,3,9,0,5,0,7,6,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step198336 : Forces 13 101 12 [1,3,0,9,5,0,7,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198337 : Forces 13 101 12 [1,3,11,9,5,0,7,6,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step288147 : Forces 13 101 13 [1,3,0,9,5,11,7,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288148 : Forces 13 101 13 [1,3,12,9,5,11,7,6,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step288149 : Forces 13 101 13 [1,3,0,9,5,11,7,6,12,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step436242 : Forces 13 101 16 [1,3,0,9,5,11,7,6,0,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436243 : Forces 13 101 16 [1,3,15,9,5,11,7,6,0,12,8,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step436244 : Forces 13 101 16 [1,3,0,9,5,11,7,6,15,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x2c518828c2)] ?_
  decide +kernel

theorem step413686 : Forces 13 101 15 [1,3,0,9,5,11,7,6,0,12,8,2] [] Required := by
  refine splitGap ?_ step436242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368092 : Forces 13 101 14 [1,3,0,9,5,11,7,6,0,12,8,2] [] Required := by
  refine advance 3 5 ?_ step413686
  decide +kernel

theorem step288150 : Forces 13 101 13 [1,3,0,9,5,11,7,6,0,12,8,2] [] Required := by
  refine advance 6 8 ?_ step368092
  decide +kernel

theorem step198338 : Forces 13 101 12 [1,3,0,9,5,11,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step288147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288149⟩, step288150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288151 : Forces 13 101 13 [1,3,0,9,5,0,7,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288152 : Forces 13 101 13 [1,3,12,9,5,0,7,6,11,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step288153 : Forces 13 101 13 [1,3,0,9,5,12,7,6,11,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step288154 : Forces 13 101 13 [1,3,0,9,5,0,7,6,11,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step198339 : Forces 13 101 12 [1,3,0,9,5,0,7,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step288151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288152⟩, True.intro⟩, True.intro⟩, step288153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288155 : Forces 13 101 13 [1,3,0,9,5,0,7,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288156 : Forces 13 101 13 [1,3,12,9,5,0,7,6,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step288157 : Forces 13 101 13 [1,3,0,9,5,12,7,6,0,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step288158 : Forces 13 101 13 [1,3,0,9,5,0,7,6,12,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step198340 : Forces 13 101 12 [1,3,0,9,5,0,7,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step288155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288156⟩, True.intro⟩, True.intro⟩, step288157⟩, True.intro⟩, True.intro⟩, step288158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124503 : Forces 13 101 11 [1,3,0,9,5,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step198336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198337⟩, True.intro⟩, True.intro⟩, step198338⟩, True.intro⟩, True.intro⟩, step198339⟩, step198340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68185 : Forces 13 101 10 [1,3,0,9,5,0,7,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124503
  decide +kernel

theorem step198341 : Forces 13 101 12 [1,3,0,0,5,9,7,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step198342 : Forces 13 101 12 [1,3,11,0,5,9,7,6,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step198343 : Forces 13 101 12 [1,3,0,11,5,9,7,6,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step288159 : Forces 13 101 13 [1,3,0,0,5,9,7,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288160 : Forces 13 101 13 [1,3,12,0,5,9,7,6,11,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step288161 : Forces 13 101 13 [1,3,0,12,5,9,7,6,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step288162 : Forces 13 101 13 [1,3,0,0,5,9,7,6,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step198344 : Forces 13 101 12 [1,3,0,0,5,9,7,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step288159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288160⟩, step288161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198345 : Forces 13 101 12 [1,3,0,0,5,9,7,6,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step124504 : Forces 13 101 11 [1,3,0,0,5,9,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step198341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198342⟩, step198343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198344⟩, step198345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68186 : Forces 13 101 10 [1,3,0,0,5,9,7,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124504
  decide +kernel

theorem step198346 : Forces 13 101 12 [1,3,0,0,5,0,7,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step198347 : Forces 13 101 12 [1,3,11,0,5,0,7,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step288163 : Forces 13 101 13 [1,3,0,11,5,0,7,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288164 : Forces 13 101 13 [1,3,12,11,5,0,7,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step288165 : Forces 13 101 13 [1,3,0,11,5,12,7,6,9,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step288166 : Forces 13 101 13 [1,3,0,11,5,0,7,6,9,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step198348 : Forces 13 101 12 [1,3,0,11,5,0,7,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step288163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288164⟩, True.intro⟩, True.intro⟩, step288165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288167 : Forces 13 101 13 [1,3,0,0,5,11,7,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288168 : Forces 13 101 13 [1,3,12,0,5,11,7,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step288169 : Forces 13 101 13 [1,3,0,12,5,11,7,6,9,0,8,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c5205a8e34518828c2),(638,p 0x64c524629034518828c2),(213,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step288170 : Forces 13 101 13 [1,3,0,0,5,11,7,6,9,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step198349 : Forces 13 101 12 [1,3,0,0,5,11,7,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step288167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288168⟩, step288169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198350 : Forces 13 101 12 [1,3,0,0,5,0,7,6,9,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step124505 : Forces 13 101 11 [1,3,0,0,5,0,7,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step198346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198347⟩, step198348⟩, True.intro⟩, step198349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68187 : Forces 13 101 10 [1,3,0,0,5,0,7,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124505
  decide +kernel

theorem step198351 : Forces 13 101 12 [1,3,0,0,5,0,7,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step288171 : Forces 13 101 13 [1,3,11,0,5,0,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step288172 : Forces 13 101 13 [1,3,11,12,5,0,7,6,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step288173 : Forces 13 101 13 [1,3,11,0,5,12,7,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step445880 : Forces 13 101 17 [1,3,11,0,5,0,7,6,12,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step445881 : Forces 13 101 17 [1,3,11,16,5,0,7,6,12,9,8,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step445882 : Forces 13 101 17 [1,3,11,0,5,16,7,6,12,9,8,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step436245 : Forces 13 101 16 [1,3,11,0,5,0,7,6,12,9,8,2] [] Required := by
  refine splitGap ?_ step445880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445881⟩, True.intro⟩, step445882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413687 : Forces 13 101 15 [1,3,11,0,5,0,7,6,12,9,8,2] [] Required := by
  refine advance 0 3 ?_ step436245
  decide +kernel

theorem step368093 : Forces 13 101 14 [1,3,11,0,5,0,7,6,12,9,8,2] [] Required := by
  refine advance 1 3 ?_ step413687
  decide +kernel

theorem step288174 : Forces 13 101 13 [1,3,11,0,5,0,7,6,12,9,8,2] [] Required := by
  refine advance 6 8 ?_ step368093
  decide +kernel

theorem step198352 : Forces 13 101 12 [1,3,11,0,5,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step288171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288172⟩, True.intro⟩, step288173⟩, True.intro⟩, True.intro⟩, step288174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288175 : Forces 13 101 13 [1,3,0,11,5,0,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288176 : Forces 13 101 13 [1,3,12,11,5,0,7,6,0,9,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step288177 : Forces 13 101 13 [1,3,0,11,5,12,7,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step288178 : Forces 13 101 13 [1,3,0,11,5,0,7,6,12,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step198353 : Forces 13 101 12 [1,3,0,11,5,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step288175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288176⟩, True.intro⟩, True.intro⟩, step288177⟩, True.intro⟩, True.intro⟩, step288178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288179 : Forces 13 101 13 [1,3,0,0,5,11,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step288180 : Forces 13 101 13 [1,3,12,0,5,11,7,6,0,9,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step288181 : Forces 13 101 13 [1,3,0,12,5,11,7,6,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step288182 : Forces 13 101 13 [1,3,0,0,5,11,7,6,12,9,8,2] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step198354 : Forces 13 101 12 [1,3,0,0,5,11,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step288179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288180⟩, step288181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198355 : Forces 13 101 12 [1,3,0,0,5,0,7,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124506 : Forces 13 101 11 [1,3,0,0,5,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step198351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198352⟩, step198353⟩, True.intro⟩, step198354⟩, True.intro⟩, True.intro⟩, step198355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68188 : Forces 13 101 10 [1,3,0,0,5,0,7,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124506
  decide +kernel

theorem step32057 : Forces 13 101 9 [1,3,0,0,5,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step68183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68184⟩, step68185⟩, True.intro⟩, step68186⟩, True.intro⟩, True.intro⟩, step68187⟩, step68188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14415 : Forces 13 101 8 [1,3,0,0,5,0,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32052⟩, step32053⟩, True.intro⟩, step32054⟩, True.intro⟩, True.intro⟩, step32055⟩, step32056⟩, step32057⟩, True.intro⟩
  decide +kernel

theorem step32058 : Forces 13 101 9 [1,3,0,0,5,0,0,6,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb26292314826990628f2c518828c2),(1,p 0x65931492688e628d24418820c2),(1,p 0x19314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step32059 : Forces 13 101 9 [1,3,8,0,5,0,0,6,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a4154c831468c41852082902),(834,p 0xc94a5113463142108),(833,p 0x3252943c63182108)] ?_
  decide +kernel

theorem step32060 : Forces 13 101 9 [1,3,0,8,5,0,0,6,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step32061 : Forces 13 101 9 [1,3,0,0,5,8,0,6,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step32062 : Forces 13 101 9 [1,3,0,0,5,0,8,6,7,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x659314918a40a51c992628f2c518828c2),(333,p 0x659314918a40a51c992628d2c518828c2),(333,p 0x316b0c63091c318818c2)] ?_
  decide +kernel

theorem step32063 : Forces 13 101 9 [1,3,0,0,5,0,0,6,7,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step68189 : Forces 13 101 10 [1,3,0,0,5,0,0,6,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step68190 : Forces 13 101 10 [1,3,9,0,5,0,0,6,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step198356 : Forces 13 101 12 [1,3,0,9,5,0,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step198357 : Forces 13 101 12 [1,3,11,9,5,0,0,6,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step288183 : Forces 13 101 13 [1,3,0,9,5,11,0,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288184 : Forces 13 101 13 [1,3,12,9,5,11,0,6,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step288185 : Forces 13 101 13 [1,3,0,9,5,11,12,6,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step288186 : Forces 13 101 13 [1,3,0,9,5,11,0,6,7,12,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step198358 : Forces 13 101 12 [1,3,0,9,5,11,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step288183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288185⟩, True.intro⟩, True.intro⟩, step288186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288187 : Forces 13 101 13 [1,3,0,9,5,0,11,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288188 : Forces 13 101 13 [1,3,12,9,5,0,11,6,7,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step288189 : Forces 13 101 13 [1,3,0,9,5,12,11,6,7,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step288190 : Forces 13 101 13 [1,3,0,9,5,0,11,6,7,12,8,2] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step198359 : Forces 13 101 12 [1,3,0,9,5,0,11,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step288187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288188⟩, True.intro⟩, True.intro⟩, step288189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198360 : Forces 13 101 12 [1,3,0,9,5,0,0,6,7,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step124507 : Forces 13 101 11 [1,3,0,9,5,0,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step198356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198357⟩, True.intro⟩, True.intro⟩, step198358⟩, step198359⟩, True.intro⟩, True.intro⟩, step198360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68191 : Forces 13 101 10 [1,3,0,9,5,0,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124507
  decide +kernel

theorem step198361 : Forces 13 101 12 [1,3,0,0,5,9,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step198362 : Forces 13 101 12 [1,3,11,0,5,9,0,6,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step288191 : Forces 13 101 13 [1,3,0,11,5,9,0,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288192 : Forces 13 101 13 [1,3,12,11,5,9,0,6,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step288193 : Forces 13 101 13 [1,3,0,11,5,9,12,6,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step288194 : Forces 13 101 13 [1,3,0,11,5,9,0,6,7,12,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step198363 : Forces 13 101 12 [1,3,0,11,5,9,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step288191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288193⟩, True.intro⟩, True.intro⟩, step288194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288195 : Forces 13 101 13 [1,3,0,0,5,9,11,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288196 : Forces 13 101 13 [1,3,12,0,5,9,11,6,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step288197 : Forces 13 101 13 [1,3,0,12,5,9,11,6,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step288198 : Forces 13 101 13 [1,3,0,0,5,9,11,6,7,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step198364 : Forces 13 101 12 [1,3,0,0,5,9,11,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step288195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288196⟩, step288197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288199 : Forces 13 101 13 [1,3,0,0,5,9,0,6,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step288200 : Forces 13 101 13 [1,3,12,0,5,9,0,6,7,11,8,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step288201 : Forces 13 101 13 [1,3,0,12,5,9,0,6,7,11,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step288202 : Forces 13 101 13 [1,3,0,0,5,9,12,6,7,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step198365 : Forces 13 101 12 [1,3,0,0,5,9,0,6,7,11,8,2] [] Required := by
  refine splitGap ?_ step288199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288200⟩, step288201⟩, True.intro⟩, True.intro⟩, step288202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124508 : Forces 13 101 11 [1,3,0,0,5,9,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step198361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198362⟩, step198363⟩, True.intro⟩, True.intro⟩, step198364⟩, True.intro⟩, True.intro⟩, step198365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68192 : Forces 13 101 10 [1,3,0,0,5,9,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124508
  decide +kernel

theorem step198366 : Forces 13 101 12 [1,3,0,0,5,0,9,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step198367 : Forces 13 101 12 [1,3,11,0,5,0,9,6,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step288203 : Forces 13 101 13 [1,3,0,11,5,0,9,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288204 : Forces 13 101 13 [1,3,12,11,5,0,9,6,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step288205 : Forces 13 101 13 [1,3,0,11,5,12,9,6,7,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step288206 : Forces 13 101 13 [1,3,0,11,5,0,9,6,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step198368 : Forces 13 101 12 [1,3,0,11,5,0,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step288203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288204⟩, True.intro⟩, True.intro⟩, step288205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288207 : Forces 13 101 13 [1,3,0,0,5,11,9,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288208 : Forces 13 101 13 [1,3,12,0,5,11,9,6,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step288209 : Forces 13 101 13 [1,3,0,12,5,11,9,6,7,0,8,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c5205a8e34518828c2),(638,p 0x64c524629034518828c2),(213,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step288210 : Forces 13 101 13 [1,3,0,0,5,11,9,6,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step198369 : Forces 13 101 12 [1,3,0,0,5,11,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step288207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288208⟩, step288209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198370 : Forces 13 101 12 [1,3,0,0,5,0,9,6,7,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step124509 : Forces 13 101 11 [1,3,0,0,5,0,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step198366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198367⟩, step198368⟩, True.intro⟩, step198369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68193 : Forces 13 101 10 [1,3,0,0,5,0,9,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124509
  decide +kernel

theorem step68194 : Forces 13 101 10 [1,3,0,0,5,0,0,6,7,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x2a990628d2c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step32064 : Forces 13 101 9 [1,3,0,0,5,0,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step68189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68190⟩, step68191⟩, True.intro⟩, step68192⟩, step68193⟩, True.intro⟩, True.intro⟩, step68194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14416 : Forces 13 101 8 [1,3,0,0,5,0,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step32058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32059⟩, step32060⟩, True.intro⟩, step32061⟩, step32062⟩, True.intro⟩, True.intro⟩, step32063⟩, step32064⟩, True.intro⟩
  decide +kernel

end Pure13L101
