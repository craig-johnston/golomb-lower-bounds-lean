import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46493 : Forces 13 101 9 [3,1,0,0,6,0,5,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step46494 : Forces 13 101 9 [3,1,8,0,6,0,5,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step95376 : Forces 13 101 10 [3,1,0,8,6,0,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95377 : Forces 13 101 10 [3,1,9,8,6,0,5,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step95378 : Forces 13 101 10 [3,1,0,8,6,9,5,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step95379 : Forces 13 101 10 [3,1,0,8,6,0,5,9,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step95380 : Forces 13 101 10 [3,1,0,8,6,0,5,0,9,7,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d431692e520e4c831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step159891 : Forces 13 101 11 [3,1,0,8,6,0,5,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step159892 : Forces 13 101 11 [3,1,10,8,6,0,5,0,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159893 : Forces 13 101 11 [3,1,0,8,6,10,5,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step159894 : Forces 13 101 11 [3,1,0,8,6,0,5,10,0,7,9,2] [] Required := by
  refine priced 9999 [(222,p 0x64c4a0524e4c831441882c518828c2),(222,p 0x64c4a0524e44831441882c518828c2),(445,p 0x64a4a0524e44831441882c518828c2),(222,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step340104 : Forces 13 101 13 [3,1,0,8,6,0,5,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340105 : Forces 13 101 13 [3,1,12,8,6,0,5,0,10,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step340106 : Forces 13 101 13 [3,1,0,8,6,12,5,0,10,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step340107 : Forces 13 101 13 [3,1,0,8,6,0,5,12,10,7,9,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244225 : Forces 13 101 12 [3,1,0,8,6,0,5,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step340104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340105⟩, True.intro⟩, True.intro⟩, step340106⟩, True.intro⟩, step340107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159895 : Forces 13 101 11 [3,1,0,8,6,0,5,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step244225
  decide +kernel

theorem step95381 : Forces 13 101 10 [3,1,0,8,6,0,5,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step159891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159892⟩, True.intro⟩, True.intro⟩, step159893⟩, True.intro⟩, step159894⟩, step159895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46495 : Forces 13 101 9 [3,1,0,8,6,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step95376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95377⟩, True.intro⟩, True.intro⟩, step95378⟩, True.intro⟩, step95379⟩, step95380⟩, True.intro⟩, step95381⟩, True.intro⟩
  decide +kernel

theorem step46496 : Forces 13 101 9 [3,1,0,0,6,8,5,0,0,7,0,2] [] Required := by
  refine priced 10000 [(351,p 0x64c5a8cb2620e2d061482913c718838c2),(175,p 0x3262d4655250710830f24418820c2),(176,p 0x19316a2e990838d1c318818c2),(175,p 0x19316a2a890838d1c318818c2),(877,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step95382 : Forces 13 101 10 [3,1,0,0,6,0,5,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95383 : Forces 13 101 10 [3,1,9,0,6,0,5,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step95384 : Forces 13 101 10 [3,1,0,9,6,0,5,8,0,7,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step95385 : Forces 13 101 10 [3,1,0,0,6,9,5,8,0,7,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95386 : Forces 13 101 10 [3,1,0,0,6,0,5,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step159896 : Forces 13 101 11 [3,1,0,0,6,0,5,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step159897 : Forces 13 101 11 [3,1,10,0,6,0,5,8,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159898 : Forces 13 101 11 [3,1,0,10,6,0,5,8,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step159899 : Forces 13 101 11 [3,1,0,0,6,10,5,8,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step159900 : Forces 13 101 11 [3,1,0,0,6,0,5,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step95387 : Forces 13 101 10 [3,1,0,0,6,0,5,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step159896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159897⟩, step159898⟩, True.intro⟩, step159899⟩, True.intro⟩, True.intro⟩, step159900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46497 : Forces 13 101 9 [3,1,0,0,6,0,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step95382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95383⟩, step95384⟩, True.intro⟩, step95385⟩, True.intro⟩, True.intro⟩, step95386⟩, True.intro⟩, step95387⟩, True.intro⟩
  decide +kernel

theorem step95388 : Forces 13 101 10 [3,1,0,0,6,0,5,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95389 : Forces 13 101 10 [3,1,9,0,6,0,5,0,8,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d431692a520e44831468a41852082902),(238,p 0x3262d431692a520e44731468a41852082902),(119,p 0x3262d431692a520e44731458a41852082102),(238,p 0x3262d431692a4a0e44731458a41852082102),(1072,p 0x19316a26420e3c73142908)] ?_
  decide +kernel

theorem step95390 : Forces 13 101 10 [3,1,0,9,6,0,5,0,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step95391 : Forces 13 101 10 [3,1,0,0,6,9,5,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step95392 : Forces 13 101 10 [3,1,0,0,6,0,5,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step159901 : Forces 13 101 11 [3,1,0,0,6,0,5,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step159902 : Forces 13 101 11 [3,1,10,0,6,0,5,0,8,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159903 : Forces 13 101 11 [3,1,0,10,6,0,5,0,8,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step159904 : Forces 13 101 11 [3,1,0,0,6,10,5,0,8,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step159905 : Forces 13 101 11 [3,1,0,0,6,0,5,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step95393 : Forces 13 101 10 [3,1,0,0,6,0,5,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step159901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159902⟩, step159903⟩, True.intro⟩, step159904⟩, True.intro⟩, step159905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46498 : Forces 13 101 9 [3,1,0,0,6,0,5,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step95388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95389⟩, step95390⟩, True.intro⟩, step95391⟩, True.intro⟩, step95392⟩, True.intro⟩, True.intro⟩, step95393⟩, True.intro⟩
  decide +kernel

theorem step95394 : Forces 13 101 10 [3,1,0,0,6,0,5,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95395 : Forces 13 101 10 [3,1,9,0,6,0,5,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95396 : Forces 13 101 10 [3,1,0,9,6,0,5,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step95397 : Forces 13 101 10 [3,1,0,0,6,9,5,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step244226 : Forces 13 101 12 [3,1,0,0,6,0,5,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step244227 : Forces 13 101 12 [3,1,11,0,6,0,5,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step244228 : Forces 13 101 12 [3,1,0,11,6,0,5,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step244229 : Forces 13 101 12 [3,1,0,0,6,11,5,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step244230 : Forces 13 101 12 [3,1,0,0,6,0,5,9,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step159906 : Forces 13 101 11 [3,1,0,0,6,0,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step244226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244227⟩, step244228⟩, True.intro⟩, step244229⟩, True.intro⟩, True.intro⟩, step244230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95398 : Forces 13 101 10 [3,1,0,0,6,0,5,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159906
  decide +kernel

theorem step244231 : Forces 13 101 12 [3,1,0,0,6,0,5,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244232 : Forces 13 101 12 [3,1,11,0,6,0,5,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step244233 : Forces 13 101 12 [3,1,0,11,6,0,5,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step244234 : Forces 13 101 12 [3,1,0,0,6,11,5,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step244235 : Forces 13 101 12 [3,1,0,0,6,0,5,11,9,7,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step159907 : Forces 13 101 11 [3,1,0,0,6,0,5,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step244231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244232⟩, step244233⟩, True.intro⟩, step244234⟩, True.intro⟩, step244235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95399 : Forces 13 101 10 [3,1,0,0,6,0,5,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159907
  decide +kernel

theorem step46499 : Forces 13 101 9 [3,1,0,0,6,0,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step95394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95395⟩, step95396⟩, True.intro⟩, step95397⟩, True.intro⟩, step95398⟩, step95399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20361 : Forces 13 101 8 [3,1,0,0,6,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step46493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46494⟩, step46495⟩, True.intro⟩, step46496⟩, True.intro⟩, step46497⟩, step46498⟩, True.intro⟩, step46499⟩, True.intro⟩
  decide +kernel

end Pure13L101
