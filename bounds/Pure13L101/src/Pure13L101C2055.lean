import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97479 : Forces 13 101 10 [4,1,0,0,7,0,3,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step250216 : Forces 13 101 12 [4,1,9,0,7,0,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step250217 : Forces 13 101 12 [4,1,9,11,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step250218 : Forces 13 101 12 [4,1,9,0,7,11,3,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step250219 : Forces 13 101 12 [4,1,9,0,7,0,3,11,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step347168 : Forces 13 101 13 [4,1,9,0,7,0,3,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347169 : Forces 13 101 13 [4,1,9,12,7,0,3,0,11,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step347170 : Forces 13 101 13 [4,1,9,0,7,12,3,0,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step347171 : Forces 13 101 13 [4,1,9,0,7,0,3,12,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step347172 : Forces 13 101 13 [4,1,9,0,7,0,3,0,11,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x264a0e44731458a41852082102),(2,p 0x89083873182108)] ?_
  decide +kernel

theorem step250220 : Forces 13 101 12 [4,1,9,0,7,0,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step347168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347169⟩, True.intro⟩, step347170⟩, True.intro⟩, step347171⟩, True.intro⟩, step347172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250221 : Forces 13 101 12 [4,1,9,0,7,0,3,0,0,11,6,2] [] Required := by
  refine priced 9 [(1,p 0xca64a0e44731458a41852082102),(2,p 0x2689083873182108)] ?_
  decide +kernel

theorem step163376 : Forces 13 101 11 [4,1,9,0,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step250216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step250217⟩, True.intro⟩, step250218⟩, True.intro⟩, step250219⟩, step250220⟩, step250221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97480 : Forces 13 101 10 [4,1,9,0,7,0,3,0,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step163376
  decide +kernel

theorem step163377 : Forces 13 101 11 [4,1,0,9,7,0,3,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step163378 : Forces 13 101 11 [4,1,10,9,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step250222 : Forces 13 101 12 [4,1,0,9,7,10,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step250223 : Forces 13 101 12 [4,1,11,9,7,10,3,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step250224 : Forces 13 101 12 [4,1,0,9,7,10,3,11,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step347173 : Forces 13 101 13 [4,1,0,9,7,10,3,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347174 : Forces 13 101 13 [4,1,12,9,7,10,3,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step347175 : Forces 13 101 13 [4,1,0,9,7,10,3,12,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step347176 : Forces 13 101 13 [4,1,0,9,7,10,3,0,11,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step250225 : Forces 13 101 12 [4,1,0,9,7,10,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step347173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347175⟩, True.intro⟩, step347176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250226 : Forces 13 101 12 [4,1,0,9,7,10,3,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step163379 : Forces 13 101 11 [4,1,0,9,7,10,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step250222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250224⟩, step250225⟩, step250226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250227 : Forces 13 101 12 [4,1,0,9,7,0,3,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step250228 : Forces 13 101 12 [4,1,11,9,7,0,3,10,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step250229 : Forces 13 101 12 [4,1,0,9,7,11,3,10,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250230 : Forces 13 101 12 [4,1,0,9,7,0,3,10,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step347177 : Forces 13 101 13 [4,1,0,9,7,0,3,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347178 : Forces 13 101 13 [4,1,12,9,7,0,3,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step347179 : Forces 13 101 13 [4,1,0,9,7,12,3,10,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step347180 : Forces 13 101 13 [4,1,0,9,7,0,3,10,12,11,6,2] [] Required := by
  refine priced 20 [(1,p 0x4c8314418834618828c2),(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step250231 : Forces 13 101 12 [4,1,0,9,7,0,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step347177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347178⟩, True.intro⟩, True.intro⟩, step347179⟩, True.intro⟩, True.intro⟩, step347180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163380 : Forces 13 101 11 [4,1,0,9,7,0,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step250227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250228⟩, True.intro⟩, True.intro⟩, step250229⟩, True.intro⟩, True.intro⟩, step250230⟩, step250231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250232 : Forces 13 101 12 [4,1,0,9,7,0,3,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250233 : Forces 13 101 12 [4,1,11,9,7,0,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step347181 : Forces 13 101 13 [4,1,0,9,7,11,3,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347182 : Forces 13 101 13 [4,1,12,9,7,11,3,0,10,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step347183 : Forces 13 101 13 [4,1,0,9,7,11,3,12,10,0,6,2] [] Required := by
  refine priced 28 [(2,p 0xc98a48c520528e2c518828c2),(1,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step347184 : Forces 13 101 13 [4,1,0,9,7,11,3,0,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step250234 : Forces 13 101 12 [4,1,0,9,7,11,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step347181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347183⟩, True.intro⟩, step347184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250235 : Forces 13 101 12 [4,1,0,9,7,0,3,11,10,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step347185 : Forces 13 101 13 [4,1,0,9,7,0,3,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step347186 : Forces 13 101 13 [4,1,12,9,7,0,3,0,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step347187 : Forces 13 101 13 [4,1,0,9,7,12,3,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step347188 : Forces 13 101 13 [4,1,0,9,7,0,3,12,10,11,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step250236 : Forces 13 101 12 [4,1,0,9,7,0,3,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step347185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347186⟩, True.intro⟩, True.intro⟩, step347187⟩, True.intro⟩, step347188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163381 : Forces 13 101 11 [4,1,0,9,7,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step250232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250233⟩, True.intro⟩, True.intro⟩, step250234⟩, True.intro⟩, step250235⟩, True.intro⟩, step250236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163382 : Forces 13 101 11 [4,1,0,9,7,0,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step97481 : Forces 13 101 10 [4,1,0,9,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step163377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163378⟩, True.intro⟩, True.intro⟩, step163379⟩, True.intro⟩, step163380⟩, step163381⟩, step163382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163383 : Forces 13 101 11 [4,1,0,0,7,9,3,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step163384 : Forces 13 101 11 [4,1,10,0,7,9,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x329a6420e2c420c2104),(1,p 0x6534c841c2908),(1,p 0x65344841c2908),(1,p 0x55344841c2908),(4,p 0x4a52)] ?_
  decide +kernel

theorem step163385 : Forces 13 101 11 [4,1,0,10,7,9,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xcb29928388418420a24418820c2)] ?_
  decide +kernel

theorem step163386 : Forces 13 101 11 [4,1,0,0,7,9,3,10,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250237 : Forces 13 101 12 [4,1,0,0,7,9,3,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250238 : Forces 13 101 12 [4,1,11,0,7,9,3,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step402934 : Forces 13 101 14 [4,1,0,11,7,9,3,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step402935 : Forces 13 101 14 [4,1,13,11,7,9,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step402936 : Forces 13 101 14 [4,1,0,11,7,9,3,13,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step402937 : Forces 13 101 14 [4,1,0,11,7,9,3,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step347189 : Forces 13 101 13 [4,1,0,11,7,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step402934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402936⟩, True.intro⟩, step402937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250239 : Forces 13 101 12 [4,1,0,11,7,9,3,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step347189
  decide +kernel

theorem step250240 : Forces 13 101 12 [4,1,0,0,7,9,3,11,10,0,6,2] [] Required := by
  refine priced 9999 [(588,p 0x326292314814a39134618828c2),(588,p 0xc94a48b1c318818c2),(589,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step250241 : Forces 13 101 12 [4,1,0,0,7,9,3,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step163387 : Forces 13 101 11 [4,1,0,0,7,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step250237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250238⟩, step250239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250240⟩, True.intro⟩, step250241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163388 : Forces 13 101 11 [4,1,0,0,7,9,3,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step97482 : Forces 13 101 10 [4,1,0,0,7,9,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step163383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163384⟩, step163385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163386⟩, step163387⟩, step163388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163389 : Forces 13 101 11 [4,1,0,0,7,0,3,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step163390 : Forces 13 101 11 [4,1,10,0,7,0,3,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step250242 : Forces 13 101 12 [4,1,0,10,7,0,3,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step250243 : Forces 13 101 12 [4,1,11,10,7,0,3,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250244 : Forces 13 101 12 [4,1,0,10,7,11,3,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250245 : Forces 13 101 12 [4,1,0,10,7,0,3,9,11,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step250246 : Forces 13 101 12 [4,1,0,10,7,0,3,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step163391 : Forces 13 101 11 [4,1,0,10,7,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step250242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250243⟩, True.intro⟩, True.intro⟩, step250244⟩, True.intro⟩, True.intro⟩, step250245⟩, step250246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163392 : Forces 13 101 11 [4,1,0,0,7,10,3,9,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250247 : Forces 13 101 12 [4,1,0,0,7,0,3,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step250248 : Forces 13 101 12 [4,1,11,0,7,0,3,9,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250249 : Forces 13 101 12 [4,1,0,11,7,0,3,9,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step250250 : Forces 13 101 12 [4,1,0,0,7,11,3,9,10,0,6,2] [] Required := by
  refine priced 9999 [(588,p 0x326292314814a39134618828c2),(588,p 0xc94a48b1c318818c2),(589,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step250251 : Forces 13 101 12 [4,1,0,0,7,0,3,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step163393 : Forces 13 101 11 [4,1,0,0,7,0,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step250247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250248⟩, step250249⟩, True.intro⟩, step250250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250252 : Forces 13 101 12 [4,1,0,0,7,0,3,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250253 : Forces 13 101 12 [4,1,11,0,7,0,3,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step250254 : Forces 13 101 12 [4,1,0,11,7,0,3,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step250255 : Forces 13 101 12 [4,1,0,0,7,11,3,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step250256 : Forces 13 101 12 [4,1,0,0,7,0,3,9,11,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163394 : Forces 13 101 11 [4,1,0,0,7,0,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step250252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250253⟩, step250254⟩, True.intro⟩, step250255⟩, True.intro⟩, True.intro⟩, step250256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97483 : Forces 13 101 10 [4,1,0,0,7,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step163389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163390⟩, step163391⟩, True.intro⟩, step163392⟩, True.intro⟩, True.intro⟩, step163393⟩, step163394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163395 : Forces 13 101 11 [4,1,0,0,7,0,3,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347190 : Forces 13 101 13 [4,1,10,0,7,0,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347191 : Forces 13 101 13 [4,1,10,12,7,0,3,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step347192 : Forces 13 101 13 [4,1,10,0,7,12,3,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step347193 : Forces 13 101 13 [4,1,10,0,7,0,3,12,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step347194 : Forces 13 101 13 [4,1,10,0,7,0,3,0,9,12,6,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step250257 : Forces 13 101 12 [4,1,10,0,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step347190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347191⟩, True.intro⟩, step347192⟩, True.intro⟩, step347193⟩, True.intro⟩, step347194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163396 : Forces 13 101 11 [4,1,10,0,7,0,3,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step250257
  decide +kernel

theorem step250258 : Forces 13 101 12 [4,1,0,10,7,0,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250259 : Forces 13 101 12 [4,1,11,10,7,0,3,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step347195 : Forces 13 101 13 [4,1,0,10,7,11,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347196 : Forces 13 101 13 [4,1,12,10,7,11,3,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step347197 : Forces 13 101 13 [4,1,0,10,7,11,3,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step347198 : Forces 13 101 13 [4,1,0,10,7,11,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step250260 : Forces 13 101 12 [4,1,0,10,7,11,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step347195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347197⟩, True.intro⟩, step347198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250261 : Forces 13 101 12 [4,1,0,10,7,0,3,11,9,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step250262 : Forces 13 101 12 [4,1,0,10,7,0,3,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step163397 : Forces 13 101 11 [4,1,0,10,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step250258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250259⟩, True.intro⟩, True.intro⟩, step250260⟩, True.intro⟩, step250261⟩, True.intro⟩, step250262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250263 : Forces 13 101 12 [4,1,0,0,7,10,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431618 : Forces 13 101 15 [4,1,11,0,7,10,3,0,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431619 : Forces 13 101 15 [4,1,11,14,7,10,3,0,9,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step431620 : Forces 13 101 15 [4,1,11,0,7,10,3,14,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step431621 : Forces 13 101 15 [4,1,11,0,7,10,3,0,9,14,6,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step402938 : Forces 13 101 14 [4,1,11,0,7,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step431618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431620⟩, True.intro⟩, step431621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347199 : Forces 13 101 13 [4,1,11,0,7,10,3,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step402938
  decide +kernel

theorem step250264 : Forces 13 101 12 [4,1,11,0,7,10,3,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step347199
  decide +kernel

theorem step347200 : Forces 13 101 13 [4,1,0,11,7,10,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347201 : Forces 13 101 13 [4,1,12,11,7,10,3,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step347202 : Forces 13 101 13 [4,1,0,11,7,10,3,12,9,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347203 : Forces 13 101 13 [4,1,0,11,7,10,3,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step250265 : Forces 13 101 12 [4,1,0,11,7,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step347200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347202⟩, True.intro⟩, step347203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250266 : Forces 13 101 12 [4,1,0,0,7,10,3,11,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step250267 : Forces 13 101 12 [4,1,0,0,7,10,3,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step163398 : Forces 13 101 11 [4,1,0,0,7,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step250263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250264⟩, step250265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250266⟩, True.intro⟩, step250267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250268 : Forces 13 101 12 [4,1,0,0,7,0,3,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step431622 : Forces 13 101 15 [4,1,11,0,7,0,3,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step444289 : Forces 13 101 16 [4,1,11,14,7,0,3,10,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step444290 : Forces 13 101 16 [4,1,11,14,7,15,3,10,9,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step444291 : Forces 13 101 16 [4,1,11,14,7,0,3,10,9,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step431623 : Forces 13 101 15 [4,1,11,14,7,0,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step444289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444292 : Forces 13 101 16 [4,1,11,0,7,14,3,10,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444293 : Forces 13 101 16 [4,1,11,15,7,14,3,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step444294 : Forces 13 101 16 [4,1,11,0,7,14,3,10,9,15,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step431624 : Forces 13 101 15 [4,1,11,0,7,14,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step444292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431625 : Forces 13 101 15 [4,1,11,0,7,0,3,10,9,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step402939 : Forces 13 101 14 [4,1,11,0,7,0,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step431622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431623⟩, True.intro⟩, step431624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347204 : Forces 13 101 13 [4,1,11,0,7,0,3,10,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step402939
  decide +kernel

theorem step250269 : Forces 13 101 12 [4,1,11,0,7,0,3,10,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step347204
  decide +kernel

theorem step250270 : Forces 13 101 12 [4,1,0,11,7,0,3,10,9,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step250271 : Forces 13 101 12 [4,1,0,0,7,11,3,10,9,0,6,2] [] Required := by
  refine priced 9997 [(263,p 0x64c5246290314714a3133c718830c2),(263,p 0x326292314814a3912c518828c2),(1316,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step250272 : Forces 13 101 12 [4,1,0,0,7,0,3,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step163399 : Forces 13 101 11 [4,1,0,0,7,0,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step250268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250269⟩, step250270⟩, True.intro⟩, step250271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250273 : Forces 13 101 12 [4,1,0,0,7,0,3,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step250274 : Forces 13 101 12 [4,1,11,0,7,0,3,0,9,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step250275 : Forces 13 101 12 [4,1,0,11,7,0,3,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step250276 : Forces 13 101 12 [4,1,0,0,7,11,3,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step250277 : Forces 13 101 12 [4,1,0,0,7,0,3,11,9,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163400 : Forces 13 101 11 [4,1,0,0,7,0,3,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step250273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250274⟩, step250275⟩, True.intro⟩, step250276⟩, True.intro⟩, step250277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97484 : Forces 13 101 10 [4,1,0,0,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step163395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163396⟩, step163397⟩, True.intro⟩, step163398⟩, True.intro⟩, step163399⟩, True.intro⟩, step163400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163401 : Forces 13 101 11 [4,1,0,0,7,0,3,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step163402 : Forces 13 101 11 [4,1,10,0,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step163403 : Forces 13 101 11 [4,1,0,10,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step163404 : Forces 13 101 11 [4,1,0,0,7,10,3,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step250278 : Forces 13 101 12 [4,1,0,0,7,0,3,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250279 : Forces 13 101 12 [4,1,11,0,7,0,3,10,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x6494a04a4e44731458a41852082102),(2,p 0x1294873182108)] ?_
  decide +kernel

theorem step347205 : Forces 13 101 13 [4,1,0,11,7,0,3,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347206 : Forces 13 101 13 [4,1,12,11,7,0,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347207 : Forces 13 101 13 [4,1,0,11,7,12,3,10,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step347208 : Forces 13 101 13 [4,1,0,11,7,0,3,10,12,9,6,2] [] Required := by
  refine priced 20 [(1,p 0x4c8314418834618828c2),(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step250280 : Forces 13 101 12 [4,1,0,11,7,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step347205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347206⟩, True.intro⟩, True.intro⟩, step347207⟩, True.intro⟩, True.intro⟩, step347208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250281 : Forces 13 101 12 [4,1,0,0,7,11,3,10,0,9,6,2] [] Required := by
  refine priced 8 [(2,p 0xa92940b1c318818c2),(1,p 0x94a458e18c4),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step250282 : Forces 13 101 12 [4,1,0,0,7,0,3,10,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163405 : Forces 13 101 11 [4,1,0,0,7,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step250278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250279⟩, step250280⟩, True.intro⟩, step250281⟩, True.intro⟩, True.intro⟩, step250282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250283 : Forces 13 101 12 [4,1,0,0,7,0,3,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step250284 : Forces 13 101 12 [4,1,11,0,7,0,3,0,10,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x264a0e44731458a41852082102),(2,p 0x89083873182108)] ?_
  decide +kernel

theorem step347209 : Forces 13 101 13 [4,1,0,11,7,0,3,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step347210 : Forces 13 101 13 [4,1,12,11,7,0,3,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347211 : Forces 13 101 13 [4,1,0,11,7,12,3,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step347212 : Forces 13 101 13 [4,1,0,11,7,0,3,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step250285 : Forces 13 101 12 [4,1,0,11,7,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step347209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347210⟩, True.intro⟩, True.intro⟩, step347211⟩, True.intro⟩, step347212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250286 : Forces 13 101 12 [4,1,0,0,7,11,3,0,10,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step250287 : Forces 13 101 12 [4,1,0,0,7,0,3,11,10,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163406 : Forces 13 101 11 [4,1,0,0,7,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step250283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250284⟩, step250285⟩, True.intro⟩, step250286⟩, True.intro⟩, step250287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97485 : Forces 13 101 10 [4,1,0,0,7,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step163401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163402⟩, step163403⟩, True.intro⟩, step163404⟩, True.intro⟩, step163405⟩, step163406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47563 : Forces 13 101 9 [4,1,0,0,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step97479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97480⟩, step97481⟩, True.intro⟩, step97482⟩, True.intro⟩, step97483⟩, step97484⟩, step97485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20756 : Forces 13 101 8 [4,1,0,0,7,0,3,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47563
  decide +kernel

end Pure13L101
