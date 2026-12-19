import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32016 : Forces 13 101 9 [1,3,0,0,5,0,6,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step68075 : Forces 13 101 10 [1,3,8,0,5,0,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step68076 : Forces 13 101 10 [1,3,8,9,5,0,6,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step68077 : Forces 13 101 10 [1,3,8,0,5,9,6,0,0,7,0,2] [] Required := by
  refine priced 9999 [(714,p 0x3262d4655290712830841478c41852082902),(357,p 0xc98b51544841c2908),(1429,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step124340 : Forces 13 101 11 [1,3,8,0,5,0,6,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step124341 : Forces 13 101 11 [1,3,8,10,5,0,6,9,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step124342 : Forces 13 101 11 [1,3,8,0,5,10,6,9,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step124343 : Forces 13 101 11 [1,3,8,0,5,0,6,9,10,7,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124344 : Forces 13 101 11 [1,3,8,0,5,0,6,9,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68078 : Forces 13 101 10 [1,3,8,0,5,0,6,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step124340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124341⟩, True.intro⟩, step124342⟩, True.intro⟩, True.intro⟩, step124343⟩, True.intro⟩, step124344⟩, True.intro⟩
  decide +kernel

theorem step124345 : Forces 13 101 11 [1,3,8,0,5,0,6,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step124346 : Forces 13 101 11 [1,3,8,10,5,0,6,0,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step124347 : Forces 13 101 11 [1,3,8,0,5,10,6,0,9,7,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124348 : Forces 13 101 11 [1,3,8,0,5,0,6,10,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step124349 : Forces 13 101 11 [1,3,8,0,5,0,6,0,9,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68079 : Forces 13 101 10 [1,3,8,0,5,0,6,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step124345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124346⟩, True.intro⟩, step124347⟩, True.intro⟩, step124348⟩, True.intro⟩, True.intro⟩, step124349⟩, True.intro⟩
  decide +kernel

theorem step68080 : Forces 13 101 10 [1,3,8,0,5,0,6,0,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32017 : Forces 13 101 9 [1,3,8,0,5,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step68075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68076⟩, True.intro⟩, step68077⟩, True.intro⟩, step68078⟩, step68079⟩, True.intro⟩, step68080⟩, True.intro⟩
  decide +kernel

theorem step68081 : Forces 13 101 10 [1,3,0,8,5,0,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68082 : Forces 13 101 10 [1,3,9,8,5,0,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step124350 : Forces 13 101 11 [1,3,0,8,5,9,6,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step124351 : Forces 13 101 11 [1,3,10,8,5,9,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step124352 : Forces 13 101 11 [1,3,0,8,5,9,6,10,0,7,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step198148 : Forces 13 101 12 [1,3,0,8,5,9,6,0,10,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198149 : Forces 13 101 12 [1,3,11,8,5,9,6,0,10,7,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step198150 : Forces 13 101 12 [1,3,0,8,5,9,6,11,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step198151 : Forces 13 101 12 [1,3,0,8,5,9,6,0,10,7,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step124353 : Forces 13 101 11 [1,3,0,8,5,9,6,0,10,7,0,2] [] Required := by
  refine splitGap ?_ step198148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198150⟩, True.intro⟩, True.intro⟩, step198151⟩, True.intro⟩
  decide +kernel

theorem step198152 : Forces 13 101 12 [1,3,0,8,5,9,6,0,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step198153 : Forces 13 101 12 [1,3,11,8,5,9,6,0,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step198154 : Forces 13 101 12 [1,3,0,8,5,9,6,11,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step198155 : Forces 13 101 12 [1,3,0,8,5,9,6,0,11,7,10,2] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step124354 : Forces 13 101 11 [1,3,0,8,5,9,6,0,0,7,10,2] [] Required := by
  refine splitGap ?_ step198152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198154⟩, step198155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68083 : Forces 13 101 10 [1,3,0,8,5,9,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step124350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124352⟩, step124353⟩, True.intro⟩, step124354⟩, True.intro⟩
  decide +kernel

theorem step124355 : Forces 13 101 11 [1,3,0,8,5,0,6,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124356 : Forces 13 101 11 [1,3,10,8,5,0,6,9,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124357 : Forces 13 101 11 [1,3,0,8,5,10,6,9,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step124358 : Forces 13 101 11 [1,3,0,8,5,0,6,9,10,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step198156 : Forces 13 101 12 [1,3,0,8,5,0,6,9,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198157 : Forces 13 101 12 [1,3,11,8,5,0,6,9,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step198158 : Forces 13 101 12 [1,3,0,8,5,11,6,9,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step198159 : Forces 13 101 12 [1,3,0,8,5,0,6,9,11,7,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(278,p 0x44731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step124359 : Forces 13 101 11 [1,3,0,8,5,0,6,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step198156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198157⟩, True.intro⟩, True.intro⟩, step198158⟩, True.intro⟩, True.intro⟩, step198159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68084 : Forces 13 101 10 [1,3,0,8,5,0,6,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step124355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124356⟩, True.intro⟩, True.intro⟩, step124357⟩, True.intro⟩, True.intro⟩, step124358⟩, True.intro⟩, step124359⟩, True.intro⟩
  decide +kernel

theorem step124360 : Forces 13 101 11 [1,3,0,8,5,0,6,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124361 : Forces 13 101 11 [1,3,10,8,5,0,6,0,9,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124362 : Forces 13 101 11 [1,3,0,8,5,10,6,0,9,7,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124363 : Forces 13 101 11 [1,3,0,8,5,0,6,10,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step198160 : Forces 13 101 12 [1,3,0,8,5,0,6,0,9,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198161 : Forces 13 101 12 [1,3,11,8,5,0,6,0,9,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step198162 : Forces 13 101 12 [1,3,0,8,5,11,6,0,9,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step198163 : Forces 13 101 12 [1,3,0,8,5,0,6,11,9,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step124364 : Forces 13 101 11 [1,3,0,8,5,0,6,0,9,7,10,2] [] Required := by
  refine splitGap ?_ step198160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198161⟩, True.intro⟩, True.intro⟩, step198162⟩, True.intro⟩, step198163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68085 : Forces 13 101 10 [1,3,0,8,5,0,6,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step124360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124361⟩, True.intro⟩, True.intro⟩, step124362⟩, True.intro⟩, step124363⟩, True.intro⟩, True.intro⟩, step124364⟩, True.intro⟩
  decide +kernel

theorem step124365 : Forces 13 101 11 [1,3,0,8,5,0,6,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124366 : Forces 13 101 11 [1,3,10,8,5,0,6,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step124367 : Forces 13 101 11 [1,3,0,8,5,10,6,0,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step124368 : Forces 13 101 11 [1,3,0,8,5,0,6,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step287942 : Forces 13 101 13 [1,3,0,8,5,0,6,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287943 : Forces 13 101 13 [1,3,12,8,5,0,6,0,10,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step287944 : Forces 13 101 13 [1,3,0,8,5,12,6,0,10,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step287945 : Forces 13 101 13 [1,3,0,8,5,0,6,12,10,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step198164 : Forces 13 101 12 [1,3,0,8,5,0,6,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step287942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287943⟩, True.intro⟩, True.intro⟩, step287944⟩, True.intro⟩, step287945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124369 : Forces 13 101 11 [1,3,0,8,5,0,6,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step198164
  decide +kernel

theorem step68086 : Forces 13 101 10 [1,3,0,8,5,0,6,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step124365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124366⟩, True.intro⟩, True.intro⟩, step124367⟩, True.intro⟩, step124368⟩, step124369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32018 : Forces 13 101 9 [1,3,0,8,5,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step68081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68082⟩, True.intro⟩, True.intro⟩, step68083⟩, True.intro⟩, step68084⟩, step68085⟩, True.intro⟩, step68086⟩, True.intro⟩
  decide +kernel

theorem step68087 : Forces 13 101 10 [1,3,0,0,5,8,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step68088 : Forces 13 101 10 [1,3,9,0,5,8,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step68089 : Forces 13 101 10 [1,3,0,9,5,8,6,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step68090 : Forces 13 101 10 [1,3,0,0,5,8,6,9,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step124370 : Forces 13 101 11 [1,3,0,0,5,8,6,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124371 : Forces 13 101 11 [1,3,10,0,5,8,6,0,9,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step198165 : Forces 13 101 12 [1,3,0,10,5,8,6,0,9,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198166 : Forces 13 101 12 [1,3,11,10,5,8,6,0,9,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step198167 : Forces 13 101 12 [1,3,0,10,5,8,6,11,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step198168 : Forces 13 101 12 [1,3,0,10,5,8,6,0,9,7,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step124372 : Forces 13 101 11 [1,3,0,10,5,8,6,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step198165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198167⟩, True.intro⟩, True.intro⟩, step198168⟩, True.intro⟩
  decide +kernel

theorem step124373 : Forces 13 101 11 [1,3,0,0,5,8,6,10,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step124374 : Forces 13 101 11 [1,3,0,0,5,8,6,0,9,7,10,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step68091 : Forces 13 101 10 [1,3,0,0,5,8,6,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step124370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124371⟩, step124372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124373⟩, True.intro⟩, True.intro⟩, step124374⟩, True.intro⟩
  decide +kernel

theorem step68092 : Forces 13 101 10 [1,3,0,0,5,8,6,0,0,7,9,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step32019 : Forces 13 101 9 [1,3,0,0,5,8,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step68087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68088⟩, step68089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68090⟩, step68091⟩, True.intro⟩, step68092⟩, True.intro⟩
  decide +kernel

theorem step68093 : Forces 13 101 10 [1,3,0,0,5,0,6,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step124375 : Forces 13 101 11 [1,3,9,0,5,0,6,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step124376 : Forces 13 101 11 [1,3,9,10,5,0,6,8,0,7,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step198169 : Forces 13 101 12 [1,3,9,0,5,10,6,8,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step198170 : Forces 13 101 12 [1,3,9,11,5,10,6,8,0,7,0,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step198171 : Forces 13 101 12 [1,3,9,0,5,10,6,8,11,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step198172 : Forces 13 101 12 [1,3,9,0,5,10,6,8,0,7,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step124377 : Forces 13 101 11 [1,3,9,0,5,10,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step198169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step198170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198171⟩, True.intro⟩, step198172⟩, True.intro⟩
  decide +kernel

theorem step124378 : Forces 13 101 11 [1,3,9,0,5,0,6,8,10,7,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124379 : Forces 13 101 11 [1,3,9,0,5,0,6,8,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68094 : Forces 13 101 10 [1,3,9,0,5,0,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step124375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124376⟩, True.intro⟩, step124377⟩, True.intro⟩, True.intro⟩, step124378⟩, True.intro⟩, step124379⟩, True.intro⟩
  decide +kernel

theorem step68095 : Forces 13 101 10 [1,3,0,9,5,0,6,8,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step68096 : Forces 13 101 10 [1,3,0,0,5,9,6,8,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step68097 : Forces 13 101 10 [1,3,0,0,5,0,6,8,9,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0x19316a18b48c5a0990628f2c518828c2),(834,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step124380 : Forces 13 101 11 [1,3,0,0,5,0,6,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step124381 : Forces 13 101 11 [1,3,10,0,5,0,6,8,0,7,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step287946 : Forces 13 101 13 [1,3,0,10,5,0,6,8,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287947 : Forces 13 101 13 [1,3,12,10,5,0,6,8,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step287948 : Forces 13 101 13 [1,3,0,10,5,12,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step287949 : Forces 13 101 13 [1,3,0,10,5,0,6,8,12,7,9,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step198173 : Forces 13 101 12 [1,3,0,10,5,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step287946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287947⟩, True.intro⟩, True.intro⟩, step287948⟩, True.intro⟩, True.intro⟩, step287949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124382 : Forces 13 101 11 [1,3,0,10,5,0,6,8,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step198173
  decide +kernel

theorem step124383 : Forces 13 101 11 [1,3,0,0,5,10,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step124384 : Forces 13 101 11 [1,3,0,0,5,0,6,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step68098 : Forces 13 101 10 [1,3,0,0,5,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step124380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124381⟩, step124382⟩, True.intro⟩, step124383⟩, True.intro⟩, True.intro⟩, step124384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32020 : Forces 13 101 9 [1,3,0,0,5,0,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step68093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68094⟩, step68095⟩, True.intro⟩, step68096⟩, True.intro⟩, True.intro⟩, step68097⟩, True.intro⟩, step68098⟩, True.intro⟩
  decide +kernel

theorem step68099 : Forces 13 101 10 [1,3,0,0,5,0,6,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step124385 : Forces 13 101 11 [1,3,9,0,5,0,6,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step124386 : Forces 13 101 11 [1,3,9,10,5,0,6,0,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step124387 : Forces 13 101 11 [1,3,9,0,5,10,6,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124388 : Forces 13 101 11 [1,3,9,0,5,0,6,10,8,7,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124389 : Forces 13 101 11 [1,3,9,0,5,0,6,0,8,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68100 : Forces 13 101 10 [1,3,9,0,5,0,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step124385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124386⟩, True.intro⟩, step124387⟩, True.intro⟩, step124388⟩, True.intro⟩, True.intro⟩, step124389⟩, True.intro⟩
  decide +kernel

theorem step124390 : Forces 13 101 11 [1,3,0,9,5,0,6,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124391 : Forces 13 101 11 [1,3,10,9,5,0,6,0,8,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step124392 : Forces 13 101 11 [1,3,0,9,5,10,6,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124393 : Forces 13 101 11 [1,3,0,9,5,0,6,10,8,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step198174 : Forces 13 101 12 [1,3,0,9,5,0,6,0,8,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198175 : Forces 13 101 12 [1,3,11,9,5,0,6,0,8,7,10,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step198176 : Forces 13 101 12 [1,3,0,9,5,11,6,0,8,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step198177 : Forces 13 101 12 [1,3,0,9,5,0,6,11,8,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step124394 : Forces 13 101 11 [1,3,0,9,5,0,6,0,8,7,10,2] [] Required := by
  refine splitGap ?_ step198174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198175⟩, True.intro⟩, True.intro⟩, step198176⟩, True.intro⟩, step198177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68101 : Forces 13 101 10 [1,3,0,9,5,0,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step124390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124391⟩, True.intro⟩, True.intro⟩, step124392⟩, True.intro⟩, step124393⟩, True.intro⟩, True.intro⟩, step124394⟩, True.intro⟩
  decide +kernel

theorem step68102 : Forces 13 101 10 [1,3,0,0,5,9,6,0,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step68103 : Forces 13 101 10 [1,3,0,0,5,0,6,9,8,7,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step124395 : Forces 13 101 11 [1,3,0,0,5,0,6,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step287950 : Forces 13 101 13 [1,3,10,0,5,0,6,0,8,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step287951 : Forces 13 101 13 [1,3,10,12,5,0,6,0,8,7,9,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step287952 : Forces 13 101 13 [1,3,10,0,5,12,6,0,8,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step287953 : Forces 13 101 13 [1,3,10,0,5,0,6,12,8,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step198178 : Forces 13 101 12 [1,3,10,0,5,0,6,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step287950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step287951⟩, True.intro⟩, step287952⟩, True.intro⟩, step287953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124396 : Forces 13 101 11 [1,3,10,0,5,0,6,0,8,7,9,2] [] Required := by
  refine advance 10 12 ?_ step198178
  decide +kernel

theorem step124397 : Forces 13 101 11 [1,3,0,10,5,0,6,0,8,7,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step124398 : Forces 13 101 11 [1,3,0,0,5,10,6,0,8,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step124399 : Forces 13 101 11 [1,3,0,0,5,0,6,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step68104 : Forces 13 101 10 [1,3,0,0,5,0,6,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step124395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124396⟩, step124397⟩, True.intro⟩, step124398⟩, True.intro⟩, step124399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32021 : Forces 13 101 9 [1,3,0,0,5,0,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step68099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68100⟩, step68101⟩, True.intro⟩, step68102⟩, True.intro⟩, step68103⟩, True.intro⟩, True.intro⟩, step68104⟩, True.intro⟩
  decide +kernel

theorem step68105 : Forces 13 101 10 [1,3,0,0,5,0,6,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198179 : Forces 13 101 12 [1,3,9,0,5,0,6,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step198180 : Forces 13 101 12 [1,3,9,11,5,0,6,0,0,7,8,2] [] Required := by
  refine priced 10 [(1,p 0x653250722398a),(1,p 0x553250722398a)] ?_
  decide +kernel

theorem step198181 : Forces 13 101 12 [1,3,9,0,5,11,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step198182 : Forces 13 101 12 [1,3,9,0,5,0,6,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step198183 : Forces 13 101 12 [1,3,9,0,5,0,6,0,11,7,8,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e3c731458a41852082902),(2106,p 0x22420e3c63142908),(1579,p 0x89083863182108)] ?_
  decide +kernel

theorem step124400 : Forces 13 101 11 [1,3,9,0,5,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step198179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step198180⟩, True.intro⟩, step198181⟩, True.intro⟩, step198182⟩, step198183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68106 : Forces 13 101 10 [1,3,9,0,5,0,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124400
  decide +kernel

theorem step198184 : Forces 13 101 12 [1,3,0,9,5,0,6,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198185 : Forces 13 101 12 [1,3,11,9,5,0,6,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step198186 : Forces 13 101 12 [1,3,0,9,5,11,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step198187 : Forces 13 101 12 [1,3,0,9,5,0,6,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step287954 : Forces 13 101 13 [1,3,0,9,5,0,6,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287955 : Forces 13 101 13 [1,3,12,9,5,0,6,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step287956 : Forces 13 101 13 [1,3,0,9,5,12,6,0,11,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step287957 : Forces 13 101 13 [1,3,0,9,5,0,6,12,11,7,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198188 : Forces 13 101 12 [1,3,0,9,5,0,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step287954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287955⟩, True.intro⟩, True.intro⟩, step287956⟩, True.intro⟩, step287957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124401 : Forces 13 101 11 [1,3,0,9,5,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step198184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198185⟩, True.intro⟩, True.intro⟩, step198186⟩, True.intro⟩, step198187⟩, step198188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68107 : Forces 13 101 10 [1,3,0,9,5,0,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124401
  decide +kernel

theorem step68108 : Forces 13 101 10 [1,3,0,0,5,9,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step68109 : Forces 13 101 10 [1,3,0,0,5,0,6,9,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step198189 : Forces 13 101 12 [1,3,0,0,5,0,6,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198190 : Forces 13 101 12 [1,3,11,0,5,0,6,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step198191 : Forces 13 101 12 [1,3,0,11,5,0,6,0,9,7,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step198192 : Forces 13 101 12 [1,3,0,0,5,11,6,0,9,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step198193 : Forces 13 101 12 [1,3,0,0,5,0,6,11,9,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step124402 : Forces 13 101 11 [1,3,0,0,5,0,6,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step198189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198190⟩, step198191⟩, True.intro⟩, step198192⟩, True.intro⟩, step198193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68110 : Forces 13 101 10 [1,3,0,0,5,0,6,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124402
  decide +kernel

theorem step32022 : Forces 13 101 9 [1,3,0,0,5,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step68105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68106⟩, step68107⟩, True.intro⟩, step68108⟩, True.intro⟩, step68109⟩, step68110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14409 : Forces 13 101 8 [1,3,0,0,5,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step32016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32017⟩, step32018⟩, True.intro⟩, step32019⟩, True.intro⟩, step32020⟩, step32021⟩, True.intro⟩, step32022⟩, True.intro⟩
  decide +kernel

theorem step32023 : Forces 13 101 9 [1,3,0,0,5,0,6,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step124403 : Forces 13 101 11 [1,3,8,0,5,0,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step124404 : Forces 13 101 11 [1,3,8,10,5,0,6,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step124405 : Forces 13 101 11 [1,3,8,0,5,10,6,0,0,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x19653250710830841478c41852082902),(5,p 0x174c84202108),(5,p 0x264210)] ?_
  decide +kernel

theorem step124406 : Forces 13 101 11 [1,3,8,0,5,0,6,10,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step367967 : Forces 13 101 14 [1,3,8,0,5,0,6,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step367968 : Forces 13 101 14 [1,3,8,13,5,0,6,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step413642 : Forces 13 101 15 [1,3,8,0,5,13,6,0,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step413643 : Forces 13 101 15 [1,3,8,14,5,13,6,0,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step413644 : Forces 13 101 15 [1,3,8,0,5,13,6,14,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step413645 : Forces 13 101 15 [1,3,8,0,5,13,6,0,10,14,7,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step367969 : Forces 13 101 14 [1,3,8,0,5,13,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step413642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413644⟩, True.intro⟩, step413645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413646 : Forces 13 101 15 [1,3,8,0,5,0,6,13,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step413647 : Forces 13 101 15 [1,3,8,14,5,0,6,13,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step413648 : Forces 13 101 15 [1,3,8,0,5,14,6,13,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step413649 : Forces 13 101 15 [1,3,8,0,5,0,6,13,10,14,7,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step367970 : Forces 13 101 14 [1,3,8,0,5,0,6,13,10,0,7,2] [] Required := by
  refine splitGap ?_ step413646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413647⟩, True.intro⟩, step413648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413650 : Forces 13 101 15 [1,3,8,0,5,0,6,0,10,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step413651 : Forces 13 101 15 [1,3,8,14,5,0,6,0,10,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step413652 : Forces 13 101 15 [1,3,8,0,5,14,6,0,10,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step413653 : Forces 13 101 15 [1,3,8,0,5,0,6,14,10,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step367971 : Forces 13 101 14 [1,3,8,0,5,0,6,0,10,13,7,2] [] Required := by
  refine splitGap ?_ step413650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413651⟩, True.intro⟩, step413652⟩, True.intro⟩, step413653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287958 : Forces 13 101 13 [1,3,8,0,5,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step367967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367968⟩, True.intro⟩, step367969⟩, True.intro⟩, step367970⟩, True.intro⟩, step367971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198194 : Forces 13 101 12 [1,3,8,0,5,0,6,0,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step287958
  decide +kernel

theorem step124407 : Forces 13 101 11 [1,3,8,0,5,0,6,0,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step198194
  decide +kernel

theorem step367972 : Forces 13 101 14 [1,3,8,0,5,0,6,0,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step367973 : Forces 13 101 14 [1,3,8,13,5,0,6,0,0,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x653250722398a),(1,p 0x553250722398a)] ?_
  decide +kernel

theorem step367974 : Forces 13 101 14 [1,3,8,0,5,13,6,0,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step367975 : Forces 13 101 14 [1,3,8,0,5,0,6,13,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step413654 : Forces 13 101 15 [1,3,8,0,5,0,6,0,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step413655 : Forces 13 101 15 [1,3,8,14,5,0,6,0,13,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step413656 : Forces 13 101 15 [1,3,8,0,5,14,6,0,13,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step436217 : Forces 13 101 16 [1,3,8,0,5,0,6,14,13,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436218 : Forces 13 101 16 [1,3,8,15,5,0,6,14,13,10,7,2] [] Required := by
  refine collision 0 5 8 12 32 ?_
  decide +kernel

theorem step436219 : Forces 13 101 16 [1,3,8,0,5,15,6,14,13,10,7,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step413657 : Forces 13 101 15 [1,3,8,0,5,0,6,14,13,10,7,2] [] Required := by
  refine splitGap ?_ step436217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436218⟩, True.intro⟩, step436219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367976 : Forces 13 101 14 [1,3,8,0,5,0,6,0,13,10,7,2] [] Required := by
  refine splitGap ?_ step413654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413655⟩, True.intro⟩, step413656⟩, True.intro⟩, step413657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287959 : Forces 13 101 13 [1,3,8,0,5,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step367972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367973⟩, True.intro⟩, step367974⟩, True.intro⟩, step367975⟩, step367976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198195 : Forces 13 101 12 [1,3,8,0,5,0,6,0,0,10,7,2] [] Required := by
  refine advance 0 3 ?_ step287959
  decide +kernel

theorem step124408 : Forces 13 101 11 [1,3,8,0,5,0,6,0,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step198195
  decide +kernel

theorem step68111 : Forces 13 101 10 [1,3,8,0,5,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step124403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124404⟩, True.intro⟩, step124405⟩, True.intro⟩, step124406⟩, step124407⟩, step124408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32024 : Forces 13 101 9 [1,3,8,0,5,0,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68111
  decide +kernel

theorem step124409 : Forces 13 101 11 [1,3,0,8,5,0,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124410 : Forces 13 101 11 [1,3,10,8,5,0,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step198196 : Forces 13 101 12 [1,3,0,8,5,10,6,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step198197 : Forces 13 101 12 [1,3,11,8,5,10,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step287960 : Forces 13 101 13 [1,3,0,8,5,10,6,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287961 : Forces 13 101 13 [1,3,12,8,5,10,6,11,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step287962 : Forces 13 101 13 [1,3,0,8,5,10,6,11,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step287963 : Forces 13 101 13 [1,3,0,8,5,10,6,11,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step198198 : Forces 13 101 12 [1,3,0,8,5,10,6,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step287960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287962⟩, step287963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287964 : Forces 13 101 13 [1,3,0,8,5,10,6,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287965 : Forces 13 101 13 [1,3,12,8,5,10,6,0,11,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step287966 : Forces 13 101 13 [1,3,0,8,5,10,6,12,11,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step287967 : Forces 13 101 13 [1,3,0,8,5,10,6,0,11,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step198199 : Forces 13 101 12 [1,3,0,8,5,10,6,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step287964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287966⟩, True.intro⟩, step287967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287968 : Forces 13 101 13 [1,3,0,8,5,10,6,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step287969 : Forces 13 101 13 [1,3,12,8,5,10,6,0,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step287970 : Forces 13 101 13 [1,3,0,8,5,10,6,12,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step287971 : Forces 13 101 13 [1,3,0,8,5,10,6,0,12,11,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step198200 : Forces 13 101 12 [1,3,0,8,5,10,6,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step287968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287970⟩, step287971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124411 : Forces 13 101 11 [1,3,0,8,5,10,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step198196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198198⟩, step198199⟩, step198200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198201 : Forces 13 101 12 [1,3,0,8,5,0,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198202 : Forces 13 101 12 [1,3,11,8,5,0,6,10,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step198203 : Forces 13 101 12 [1,3,0,8,5,11,6,10,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step287972 : Forces 13 101 13 [1,3,0,8,5,0,6,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287973 : Forces 13 101 13 [1,3,12,8,5,0,6,10,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step413658 : Forces 13 101 15 [1,3,0,8,5,12,6,10,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413659 : Forces 13 101 15 [1,3,14,8,5,12,6,10,11,0,7,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step413660 : Forces 13 101 15 [1,3,0,8,5,12,6,10,11,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step367977 : Forces 13 101 14 [1,3,0,8,5,12,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step413658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287974 : Forces 13 101 13 [1,3,0,8,5,12,6,10,11,0,7,2] [] Required := by
  refine advance 3 5 ?_ step367977
  decide +kernel

theorem step287975 : Forces 13 101 13 [1,3,0,8,5,0,6,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step198204 : Forces 13 101 12 [1,3,0,8,5,0,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step287972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287973⟩, True.intro⟩, True.intro⟩, step287974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287976 : Forces 13 101 13 [1,3,0,8,5,0,6,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287977 : Forces 13 101 13 [1,3,12,8,5,0,6,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step287978 : Forces 13 101 13 [1,3,0,8,5,12,6,10,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step413661 : Forces 13 101 15 [1,3,0,8,5,0,6,10,12,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413662 : Forces 13 101 15 [1,3,14,8,5,0,6,10,12,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step413663 : Forces 13 101 15 [1,3,0,8,5,14,6,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step367978 : Forces 13 101 14 [1,3,0,8,5,0,6,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step413661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413662⟩, True.intro⟩, True.intro⟩, step413663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287979 : Forces 13 101 13 [1,3,0,8,5,0,6,10,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step367978
  decide +kernel

theorem step198205 : Forces 13 101 12 [1,3,0,8,5,0,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step287976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287977⟩, True.intro⟩, True.intro⟩, step287978⟩, True.intro⟩, True.intro⟩, step287979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124412 : Forces 13 101 11 [1,3,0,8,5,0,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step198201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198202⟩, True.intro⟩, True.intro⟩, step198203⟩, True.intro⟩, True.intro⟩, step198204⟩, step198205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198206 : Forces 13 101 12 [1,3,0,8,5,0,6,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198207 : Forces 13 101 12 [1,3,11,8,5,0,6,0,10,0,7,2] [] Required := by
  refine priced 5 [(1,p 0xc94a49325071e398a),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step287980 : Forces 13 101 13 [1,3,0,8,5,11,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287981 : Forces 13 101 13 [1,3,12,8,5,11,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step287982 : Forces 13 101 13 [1,3,0,8,5,11,6,12,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step287983 : Forces 13 101 13 [1,3,0,8,5,11,6,0,10,12,7,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step198208 : Forces 13 101 12 [1,3,0,8,5,11,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step287980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287982⟩, True.intro⟩, step287983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287984 : Forces 13 101 13 [1,3,0,8,5,0,6,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287985 : Forces 13 101 13 [1,3,12,8,5,0,6,11,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step287986 : Forces 13 101 13 [1,3,0,8,5,12,6,11,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step287987 : Forces 13 101 13 [1,3,0,8,5,0,6,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step198209 : Forces 13 101 12 [1,3,0,8,5,0,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step287984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287985⟩, True.intro⟩, True.intro⟩, step287986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287988 : Forces 13 101 13 [1,3,0,8,5,0,6,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287989 : Forces 13 101 13 [1,3,12,8,5,0,6,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step287990 : Forces 13 101 13 [1,3,0,8,5,12,6,0,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step287991 : Forces 13 101 13 [1,3,0,8,5,0,6,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step198210 : Forces 13 101 12 [1,3,0,8,5,0,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step287988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287989⟩, True.intro⟩, True.intro⟩, step287990⟩, True.intro⟩, step287991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124413 : Forces 13 101 11 [1,3,0,8,5,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step198206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198207⟩, True.intro⟩, True.intro⟩, step198208⟩, True.intro⟩, step198209⟩, True.intro⟩, step198210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198211 : Forces 13 101 12 [1,3,0,8,5,0,6,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198212 : Forces 13 101 12 [1,3,11,8,5,0,6,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step198213 : Forces 13 101 12 [1,3,0,8,5,11,6,0,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step198214 : Forces 13 101 12 [1,3,0,8,5,0,6,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step287992 : Forces 13 101 13 [1,3,0,8,5,0,6,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287993 : Forces 13 101 13 [1,3,12,8,5,0,6,0,11,10,7,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step287994 : Forces 13 101 13 [1,3,0,8,5,12,6,0,11,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step413664 : Forces 13 101 15 [1,3,0,8,5,0,6,12,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413665 : Forces 13 101 15 [1,3,14,8,5,0,6,12,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413666 : Forces 13 101 15 [1,3,0,8,5,14,6,12,11,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step367979 : Forces 13 101 14 [1,3,0,8,5,0,6,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step413664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413665⟩, True.intro⟩, True.intro⟩, step413666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287995 : Forces 13 101 13 [1,3,0,8,5,0,6,12,11,10,7,2] [] Required := by
  refine advance 3 5 ?_ step367979
  decide +kernel

theorem step198215 : Forces 13 101 12 [1,3,0,8,5,0,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step287992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287993⟩, True.intro⟩, True.intro⟩, step287994⟩, True.intro⟩, step287995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124414 : Forces 13 101 11 [1,3,0,8,5,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step198211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198212⟩, True.intro⟩, True.intro⟩, step198213⟩, True.intro⟩, step198214⟩, step198215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68112 : Forces 13 101 10 [1,3,0,8,5,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step124409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124410⟩, True.intro⟩, True.intro⟩, step124411⟩, True.intro⟩, step124412⟩, step124413⟩, step124414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32025 : Forces 13 101 9 [1,3,0,8,5,0,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68112
  decide +kernel

end Pure13L101
