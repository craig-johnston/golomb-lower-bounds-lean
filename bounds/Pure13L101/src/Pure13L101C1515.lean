import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8676 : Forces 13 101 7 [1,0,0,0,5,0,4,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839320c51e5962882),(1,p 0x19316a3299283911cc51a4922082),(1,p 0x19316a26990838f18c51638e1882)] ?_
  decide +kernel

theorem step41548 : Forces 13 101 9 [1,6,0,0,5,0,4,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85930 : Forces 13 101 10 [1,6,8,0,5,0,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step85931 : Forces 13 101 10 [1,6,8,9,5,0,4,0,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step85932 : Forces 13 101 10 [1,6,8,0,5,9,4,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step147178 : Forces 13 101 11 [1,6,8,0,5,0,4,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147179 : Forces 13 101 11 [1,6,8,10,5,0,4,9,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step147180 : Forces 13 101 11 [1,6,8,0,5,10,4,9,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step147181 : Forces 13 101 11 [1,6,8,0,5,0,4,9,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147182 : Forces 13 101 11 [1,6,8,0,5,0,4,9,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step85933 : Forces 13 101 10 [1,6,8,0,5,0,4,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step147178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147179⟩, True.intro⟩, step147180⟩, True.intro⟩, True.intro⟩, step147181⟩, True.intro⟩, step147182⟩, True.intro⟩
  decide +kernel

theorem step85934 : Forces 13 101 10 [1,6,8,0,5,0,4,0,9,3,0,2] [] Required := by
  refine priced 16 [(2,p 0x3262d431692a520e44731468a41842082102),(1,p 0x19316a22420e3c73142908)] ?_
  decide +kernel

theorem step85935 : Forces 13 101 10 [1,6,8,0,5,0,4,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step41549 : Forces 13 101 9 [1,6,8,0,5,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85931⟩, True.intro⟩, step85932⟩, True.intro⟩, step85933⟩, step85934⟩, True.intro⟩, step85935⟩, True.intro⟩
  decide +kernel

theorem step41550 : Forces 13 101 9 [1,6,0,8,5,0,4,0,0,3,0,2] [] Required := by
  refine priced 10003 [(263,p 0x64c5a8cb2520e44831439882c518828c2),(790,p 0x64c5a8caa520e44831439882c518828c2),(526,p 0x64c5a8aa2420e3c631418c6)] ?_
  decide +kernel

theorem step41551 : Forces 13 101 9 [1,6,0,0,5,8,4,0,0,3,0,2] [] Required := by
  refine priced 10005 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(625,p 0x19316a2a890838d1c318818c2),(833,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step85936 : Forces 13 101 10 [1,6,0,0,5,0,4,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step147183 : Forces 13 101 11 [1,6,9,0,5,0,4,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147184 : Forces 13 101 11 [1,6,9,10,5,0,4,8,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step147185 : Forces 13 101 11 [1,6,9,0,5,10,4,8,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step147186 : Forces 13 101 11 [1,6,9,0,5,0,4,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step147187 : Forces 13 101 11 [1,6,9,0,5,0,4,8,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step85937 : Forces 13 101 10 [1,6,9,0,5,0,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step147183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147184⟩, True.intro⟩, step147185⟩, True.intro⟩, True.intro⟩, step147186⟩, True.intro⟩, step147187⟩, True.intro⟩
  decide +kernel

theorem step85938 : Forces 13 101 10 [1,6,0,9,5,0,4,8,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85939 : Forces 13 101 10 [1,6,0,0,5,9,4,8,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85940 : Forces 13 101 10 [1,6,0,0,5,0,4,8,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step85941 : Forces 13 101 10 [1,6,0,0,5,0,4,8,0,3,9,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step41552 : Forces 13 101 9 [1,6,0,0,5,0,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85937⟩, step85938⟩, True.intro⟩, step85939⟩, True.intro⟩, True.intro⟩, step85940⟩, True.intro⟩, step85941⟩, True.intro⟩
  decide +kernel

theorem step41553 : Forces 13 101 9 [1,6,0,0,5,0,4,0,8,3,0,2] [] Required := by
  refine priced 10005 [(68,p 0x64c5a862d264c41ca94628f3c618830c2),(202,p 0x64c5a862d254a41c890628f2c518828c2),(271,p 0x64c5a862d254a41c88e628f2c418820c2),(540,p 0x64c5a862d254a41c88e628d2c418820c2),(541,p 0x64c5a862d24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step85942 : Forces 13 101 10 [1,6,0,0,5,0,4,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85943 : Forces 13 101 10 [1,6,9,0,5,0,4,0,0,3,8,2] [] Required := by
  refine priced 10001 [(476,p 0x32990838f1cc5162106),(953,p 0x2a890838f1cc5162106),(476,p 0xaa2420e3c73142908),(2381,p 0x2a89083863182908)] ?_
  decide +kernel

theorem step318501 : Forces 13 101 13 [1,6,0,9,5,0,4,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step318502 : Forces 13 101 13 [1,6,12,9,5,0,4,0,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xca64a0e4473143188),(1,p 0x1544841c398c),(1,p 0x1344841c318c)] ?_
  decide +kernel

theorem step318503 : Forces 13 101 13 [1,6,0,9,5,12,4,0,0,3,8,2] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(1667,p 0xaa2420e)] ?_
  decide +kernel

theorem step441341 : Forces 13 101 16 [1,6,0,9,5,0,4,12,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step450281 : Forces 13 101 18 [1,6,15,9,5,0,4,12,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step450282 : Forces 13 101 18 [1,6,15,9,5,17,4,12,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step450283 : Forces 13 101 18 [1,6,15,9,5,0,4,12,17,3,8,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step448271 : Forces 13 101 17 [1,6,15,9,5,0,4,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step450281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450282⟩, True.intro⟩, True.intro⟩, step450283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441342 : Forces 13 101 16 [1,6,15,9,5,0,4,12,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step448271
  decide +kernel

theorem step450284 : Forces 13 101 18 [1,6,0,9,5,15,4,12,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450285 : Forces 13 101 18 [1,6,17,9,5,15,4,12,0,3,8,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step450286 : Forces 13 101 18 [1,6,0,9,5,15,4,12,17,3,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step448272 : Forces 13 101 17 [1,6,0,9,5,15,4,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step450284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441343 : Forces 13 101 16 [1,6,0,9,5,15,4,12,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step448272
  decide +kernel

theorem step441344 : Forces 13 101 16 [1,6,0,9,5,0,4,12,15,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step424285 : Forces 13 101 15 [1,6,0,9,5,0,4,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step441341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441342⟩, True.intro⟩, True.intro⟩, step441343⟩, True.intro⟩, True.intro⟩, step441344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387498 : Forces 13 101 14 [1,6,0,9,5,0,4,12,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step424285
  decide +kernel

theorem step318504 : Forces 13 101 13 [1,6,0,9,5,0,4,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387498
  decide +kernel

theorem step318505 : Forces 13 101 13 [1,6,0,9,5,0,4,0,12,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step225273 : Forces 13 101 12 [1,6,0,9,5,0,4,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318502⟩, True.intro⟩, True.intro⟩, step318503⟩, True.intro⟩, step318504⟩, step318505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147188 : Forces 13 101 11 [1,6,0,9,5,0,4,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225273
  decide +kernel

theorem step85944 : Forces 13 101 10 [1,6,0,9,5,0,4,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147188
  decide +kernel

theorem step85945 : Forces 13 101 10 [1,6,0,0,5,9,4,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step85946 : Forces 13 101 10 [1,6,0,0,5,0,4,9,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step85947 : Forces 13 101 10 [1,6,0,0,5,0,4,0,9,3,8,2] [] Required := by
  refine priced 10001 [(351,p 0x64a41c88e628f2c518828c2),(175,p 0x54941c78e628d2c418820c2),(351,p 0x54941c78e628d24318818c2),(702,p 0x4c941c78e628d24318818c2),(351,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step41554 : Forces 13 101 9 [1,6,0,0,5,0,4,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85943⟩, step85944⟩, True.intro⟩, step85945⟩, True.intro⟩, step85946⟩, step85947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18823 : Forces 13 101 8 [1,6,0,0,5,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41549⟩, step41550⟩, True.intro⟩, step41551⟩, True.intro⟩, step41552⟩, step41553⟩, True.intro⟩, step41554⟩, True.intro⟩
  decide +kernel

theorem step8677 : Forces 13 101 7 [1,6,0,0,5,0,4,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18823
  decide +kernel

theorem step18824 : Forces 13 101 8 [1,0,6,0,5,0,4,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step85948 : Forces 13 101 10 [1,7,6,0,5,0,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step85949 : Forces 13 101 10 [1,7,6,9,5,0,4,0,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step85950 : Forces 13 101 10 [1,7,6,0,5,9,4,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step85951 : Forces 13 101 10 [1,7,6,0,5,0,4,9,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step85952 : Forces 13 101 10 [1,7,6,0,5,0,4,0,9,3,0,2] [] Required := by
  refine priced 16 [(2,p 0x3262d431692a520e44731468a41842082102),(1,p 0x19316a22420e3c73142908)] ?_
  decide +kernel

theorem step85953 : Forces 13 101 10 [1,7,6,0,5,0,4,0,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41555 : Forces 13 101 9 [1,7,6,0,5,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85949⟩, True.intro⟩, step85950⟩, True.intro⟩, step85951⟩, step85952⟩, True.intro⟩, step85953⟩, True.intro⟩
  decide +kernel

theorem step18825 : Forces 13 101 8 [1,7,6,0,5,0,4,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41555
  decide +kernel

theorem step18826 : Forces 13 101 8 [1,0,6,7,5,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step18827 : Forces 13 101 8 [1,0,6,0,5,7,4,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step41556 : Forces 13 101 9 [1,0,6,0,5,0,4,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step147189 : Forces 13 101 11 [1,8,6,0,5,0,4,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147190 : Forces 13 101 11 [1,8,6,10,5,0,4,7,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step147191 : Forces 13 101 11 [1,8,6,0,5,10,4,7,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step147192 : Forces 13 101 11 [1,8,6,0,5,0,4,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step147193 : Forces 13 101 11 [1,8,6,0,5,0,4,7,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step85954 : Forces 13 101 10 [1,8,6,0,5,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step147189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147190⟩, True.intro⟩, step147191⟩, True.intro⟩, True.intro⟩, step147192⟩, True.intro⟩, step147193⟩, True.intro⟩
  decide +kernel

theorem step41557 : Forces 13 101 9 [1,8,6,0,5,0,4,7,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85954
  decide +kernel

theorem step41558 : Forces 13 101 9 [1,0,6,8,5,0,4,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41559 : Forces 13 101 9 [1,0,6,0,5,8,4,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41560 : Forces 13 101 9 [1,0,6,0,5,0,4,7,8,3,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step41561 : Forces 13 101 9 [1,0,6,0,5,0,4,7,0,3,8,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step18828 : Forces 13 101 8 [1,0,6,0,5,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41557⟩, True.intro⟩, step41558⟩, True.intro⟩, step41559⟩, True.intro⟩, True.intro⟩, step41560⟩, True.intro⟩, step41561⟩, True.intro⟩
  decide +kernel

theorem step18829 : Forces 13 101 8 [1,0,6,0,5,0,4,0,7,3,0,2] [] Required := by
  refine priced 10002 [(231,p 0x64c5a862d264c41ca94628f1c831e3882),(840,p 0x64c5a862d254941c78e628b1483122082),(421,p 0x64c5a862d254941c78e628b10830e1882),(126,p 0x16b58f18c50e1882)] ?_
  decide +kernel

theorem step41562 : Forces 13 101 9 [1,0,6,0,5,0,4,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step41563 : Forces 13 101 9 [1,8,6,0,5,0,4,0,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41564 : Forces 13 101 9 [1,0,6,8,5,0,4,0,0,3,7,2] [] Required := by
  refine priced 10000 [(48,p 0xcb25a0e549314418820c31a3082),(104,p 0xcb25a0e54931439881cc31a3082),(48,p 0xcb25a0e54831439881cc31a3082),(19,p 0xcb25a0e44831439881cc3162882),(200,p 0xcb25a0e448314318818c3162882),(200,p 0xcb2520e448314318818c3162882),(19,p 0xcae520e448314318818c3162882),(19,p 0x657210722398a18c4162882),(57,p 0x32b9083911cc5122082),(38,p 0x32a9083911cc5122082),(19,p 0x2aa90839118c5122082),(915,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step41565 : Forces 13 101 9 [1,0,6,0,5,8,4,0,0,3,7,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step41566 : Forces 13 101 9 [1,0,6,0,5,0,4,8,0,3,7,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step41567 : Forces 13 101 9 [1,0,6,0,5,0,4,0,8,3,7,2] [] Required := by
  refine priced 10002 [(179,p 0x64a41c78e628d1883162882),(357,p 0x54941c78e628d18830e1882),(893,p 0x54941c78e628b14830e1882),(357,p 0x4c841c78e628b14830e1882),(178,p 0x1321071e318a14840e1882),(357,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step18830 : Forces 13 101 8 [1,0,6,0,5,0,4,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step41562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41563⟩, True.intro⟩, step41564⟩, True.intro⟩, step41565⟩, True.intro⟩, step41566⟩, step41567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8678 : Forces 13 101 7 [1,0,6,0,5,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18825⟩, True.intro⟩, step18826⟩, True.intro⟩, step18827⟩, True.intro⟩, step18828⟩, step18829⟩, True.intro⟩, step18830⟩, True.intro⟩
  decide +kernel

theorem step8679 : Forces 13 101 7 [1,0,0,6,5,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(99,p 0xc98b51964c41c99062883105962882),(891,p 0xc98b51954a41c89062873105962882),(99,p 0xc98b51954a41c88e62873105922082),(396,p 0x64c5a8aa2420e3c631438a1082),(347,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step8680 : Forces 13 101 7 [1,0,0,0,5,6,4,0,0,3,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step18831 : Forces 13 101 8 [1,0,0,0,5,0,4,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step85955 : Forces 13 101 10 [1,7,0,0,5,0,4,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step225274 : Forces 13 101 12 [1,7,9,0,5,0,4,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step225275 : Forces 13 101 12 [1,7,9,11,5,0,4,6,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step225276 : Forces 13 101 12 [1,7,9,0,5,11,4,6,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step225277 : Forces 13 101 12 [1,7,9,0,5,0,4,6,11,3,0,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step225278 : Forces 13 101 12 [1,7,9,0,5,0,4,6,0,3,11,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step147194 : Forces 13 101 11 [1,7,9,0,5,0,4,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step225274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225275⟩, True.intro⟩, step225276⟩, True.intro⟩, True.intro⟩, step225277⟩, True.intro⟩, step225278⟩, True.intro⟩
  decide +kernel

theorem step85956 : Forces 13 101 10 [1,7,9,0,5,0,4,6,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step147194
  decide +kernel

theorem step85957 : Forces 13 101 10 [1,7,0,9,5,0,4,6,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85958 : Forces 13 101 10 [1,7,0,0,5,9,4,6,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85959 : Forces 13 101 10 [1,7,0,0,5,0,4,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step85960 : Forces 13 101 10 [1,7,0,0,5,0,4,6,0,3,9,2] [] Required := by
  refine priced 9998 [(769,p 0xc98940c49c990628f2c518828c2),(2308,p 0x18c61218c6),(769,p 0x631818c6)] ?_
  decide +kernel

theorem step41568 : Forces 13 101 9 [1,7,0,0,5,0,4,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85956⟩, step85957⟩, True.intro⟩, step85958⟩, True.intro⟩, True.intro⟩, step85959⟩, True.intro⟩, step85960⟩, True.intro⟩
  decide +kernel

theorem step18832 : Forces 13 101 8 [1,7,0,0,5,0,4,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41568
  decide +kernel

theorem step41569 : Forces 13 101 9 [1,0,7,0,5,0,4,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step225279 : Forces 13 101 12 [1,8,7,0,5,0,4,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step225280 : Forces 13 101 12 [1,8,7,11,5,0,4,6,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step225281 : Forces 13 101 12 [1,8,7,0,5,11,4,6,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step225282 : Forces 13 101 12 [1,8,7,0,5,0,4,6,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step225283 : Forces 13 101 12 [1,8,7,0,5,0,4,6,0,3,11,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step147195 : Forces 13 101 11 [1,8,7,0,5,0,4,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step225279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225280⟩, True.intro⟩, step225281⟩, True.intro⟩, True.intro⟩, step225282⟩, True.intro⟩, step225283⟩, True.intro⟩
  decide +kernel

theorem step85961 : Forces 13 101 10 [1,8,7,0,5,0,4,6,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step147195
  decide +kernel

theorem step41570 : Forces 13 101 9 [1,8,7,0,5,0,4,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85961
  decide +kernel

theorem step41571 : Forces 13 101 9 [1,0,7,8,5,0,4,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41572 : Forces 13 101 9 [1,0,7,0,5,8,4,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41573 : Forces 13 101 9 [1,0,7,0,5,0,4,6,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step41574 : Forces 13 101 9 [1,0,7,0,5,0,4,6,0,3,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step18833 : Forces 13 101 8 [1,0,7,0,5,0,4,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step41569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41570⟩, True.intro⟩, step41571⟩, True.intro⟩, step41572⟩, True.intro⟩, True.intro⟩, step41573⟩, True.intro⟩, step41574⟩, True.intro⟩
  decide +kernel

theorem step18834 : Forces 13 101 8 [1,0,0,7,5,0,4,6,0,3,0,2] [] Required := by
  refine priced 10004 [(264,p 0x64c5a8c98940c49ca9062883107962882),(88,p 0x64c5a8c96940a49c89062883107962882),(264,p 0x64c5a8c96940a49c89062883106962882),(35,p 0x64c5a8c96940a49c88e62863105962882),(353,p 0x64c5a8c94940a49c88e62863105962882),(633,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step18835 : Forces 13 101 8 [1,0,0,0,5,7,4,6,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x64c5a8c98940c49c624c31252a89e3882),(1334,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step18836 : Forces 13 101 8 [1,0,0,0,5,0,4,6,7,3,0,2] [] Required := by
  refine collision 6 8 8 10 10 ?_
  decide +kernel

theorem step18837 : Forces 13 101 8 [1,0,0,0,5,0,4,6,0,3,7,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step8681 : Forces 13 101 7 [1,0,0,0,5,0,4,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18832⟩, step18833⟩, step18834⟩, True.intro⟩, step18835⟩, True.intro⟩, True.intro⟩, step18836⟩, True.intro⟩, step18837⟩, True.intro⟩
  decide +kernel

theorem step8682 : Forces 13 101 7 [1,0,0,0,5,0,4,0,6,3,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step18838 : Forces 13 101 8 [1,0,0,0,5,0,4,0,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step18839 : Forces 13 101 8 [1,7,0,0,5,0,4,0,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18840 : Forces 13 101 8 [1,0,7,0,5,0,4,0,0,3,6,2] [] Required := by
  refine priced 10004 [(556,p 0x1964c41c890628f1883162882),(151,p 0x1954841c88e628b14830e1882),(101,p 0x194c841c78e628b14830e1882),(960,p 0x1544841c78e628b10830e1882),(353,p 0x21080a1082)] ?_
  decide +kernel

theorem step18841 : Forces 13 101 8 [1,0,0,7,5,0,4,0,0,3,6,2] [] Required := by
  refine priced 10003 [(385,p 0x1964a41c89062873105962882),(577,p 0x1954a41c89062873105962882),(192,p 0x1944841c78e628731058e1882),(384,p 0xaa2420e3c631438a1082),(385,p 0x21080a1082)] ?_
  decide +kernel

theorem step18842 : Forces 13 101 8 [1,0,0,0,5,7,4,0,0,3,6,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step18843 : Forces 13 101 8 [1,0,0,0,5,0,4,7,0,3,6,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step18844 : Forces 13 101 8 [1,0,0,0,5,0,4,0,7,3,6,2] [] Required := by
  refine priced 10002 [(455,p 0xa9283911cc51e5922082),(454,p 0xa9283911cc51a58e1882),(455,p 0x992838f18c51648e1882),(909,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step8683 : Forces 13 101 7 [1,0,0,0,5,0,4,0,0,3,6,2] [] Required := by
  refine splitGap ?_ step18838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18839⟩, step18840⟩, step18841⟩, True.intro⟩, step18842⟩, True.intro⟩, step18843⟩, step18844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3285 : Forces 13 101 6 [1,0,0,0,5,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8677⟩, step8678⟩, step8679⟩, True.intro⟩, step8680⟩, True.intro⟩, step8681⟩, step8682⟩, True.intro⟩, step8683⟩, True.intro⟩
  decide +kernel

theorem step8684 : Forces 13 101 7 [1,0,0,0,0,5,4,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92838941889e5962882),(1,p 0x19316a32992838841879a4922082),(1,p 0xc98b5134c841c69638e1882)] ?_
  decide +kernel

theorem step41575 : Forces 13 101 9 [1,6,0,0,0,5,4,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step41576 : Forces 13 101 9 [1,6,8,0,0,5,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(417,p 0x64c5a8caa520e29062278c41842082102),(416,p 0x64c5a8caa4a0e21061e68841842082102),(417,p 0x64c5a8aa6420e21061e58841842082102),(833,p 0xc98b51544841c7922106)] ?_
  decide +kernel

theorem step147196 : Forces 13 101 11 [1,6,0,8,0,5,4,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step147197 : Forces 13 101 11 [1,6,10,8,0,5,4,0,0,3,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8baa420e21061e3148)] ?_
  decide +kernel

theorem step147198 : Forces 13 101 11 [1,6,0,8,10,5,4,0,0,3,0,2] [] Required := by
  refine priced 7 [(1,p 0x19316a32a928388418420a2c418820c2)] ?_
  decide +kernel

theorem step225284 : Forces 13 101 12 [1,6,0,8,0,5,4,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step225285 : Forces 13 101 12 [1,6,11,8,0,5,4,10,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step225286 : Forces 13 101 12 [1,6,0,8,11,5,4,10,0,3,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step225287 : Forces 13 101 12 [1,6,0,8,0,5,4,10,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step225288 : Forces 13 101 12 [1,6,0,8,0,5,4,10,0,3,11,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step147199 : Forces 13 101 11 [1,6,0,8,0,5,4,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step225284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225285⟩, True.intro⟩, step225286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225287⟩, True.intro⟩, step225288⟩, True.intro⟩
  decide +kernel

theorem step147200 : Forces 13 101 11 [1,6,0,8,0,5,4,0,10,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step225289 : Forces 13 101 12 [1,6,0,8,0,5,4,0,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step225290 : Forces 13 101 12 [1,6,11,8,0,5,4,0,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0x5512107162948),(1,p 0x1544841c294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step225291 : Forces 13 101 12 [1,6,0,8,11,5,4,0,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1c318818c2),(1,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step225292 : Forces 13 101 12 [1,6,0,8,0,5,4,11,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step225293 : Forces 13 101 12 [1,6,0,8,0,5,4,0,11,3,10,2] [] Required := by
  refine priced 10003 [(1429,p 0x2a4a0e25061e394824418820c2),(1428,p 0x529418c6)] ?_
  decide +kernel

theorem step147201 : Forces 13 101 11 [1,6,0,8,0,5,4,0,0,3,10,2] [] Required := by
  refine splitGap ?_ step225289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225290⟩, True.intro⟩, step225291⟩, True.intro⟩, True.intro⟩, step225292⟩, step225293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85962 : Forces 13 101 10 [1,6,0,8,0,5,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step147196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147197⟩, True.intro⟩, step147198⟩, True.intro⟩, True.intro⟩, step147199⟩, step147200⟩, True.intro⟩, step147201⟩, True.intro⟩
  decide +kernel

theorem step41577 : Forces 13 101 9 [1,6,0,8,0,5,4,0,0,3,0,2] [] Required := by
  refine advance 5 7 ?_ step85962
  decide +kernel

theorem step41578 : Forces 13 101 9 [1,6,0,0,8,5,4,0,0,3,0,2] [] Required := by
  refine priced 10005 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(625,p 0x19316a2a890838d1c318818c2),(833,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step41579 : Forces 13 101 9 [1,6,0,0,0,5,4,8,0,3,0,2] [] Required := by
  refine priced 10006 [(259,p 0x64c5a8c98940c49c624c55144718838c2),(431,p 0x64c5a8c94940a49c4a4c44f24418820c2),(732,p 0x64c5a8525234924318818c2),(345,p 0x64c5a859218c6)] ?_
  decide +kernel

theorem step41580 : Forces 13 101 9 [1,6,0,0,0,5,4,0,8,3,0,2] [] Required := by
  refine priced 10007 [(74,p 0x64c5a862d264c41c620c5513c718838c2),(588,p 0x64c5a862d254a41c520c3cf2c418820c2),(588,p 0x64c5a862d24c941c420c3cd24418820c2),(368,p 0x64c5a842103c91c318818c2),(147,p 0x64c5a879218c6)] ?_
  decide +kernel

theorem step41581 : Forces 13 101 9 [1,6,0,0,0,5,4,0,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0xaa2420e34b1c318818c2),(1,p 0x2a42102c91c318818c2),(3,p 0x54842059218c6),(1,p 0x842059218c6),(2,p 0x2108162108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step18845 : Forces 13 101 8 [1,6,0,0,0,5,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41576⟩, step41577⟩, step41578⟩, True.intro⟩, True.intro⟩, step41579⟩, step41580⟩, True.intro⟩, step41581⟩, True.intro⟩
  decide +kernel

theorem step8685 : Forces 13 101 7 [1,6,0,0,0,5,4,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18845
  decide +kernel

theorem step8686 : Forces 13 101 7 [1,0,6,0,0,5,4,0,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step18846 : Forces 13 101 8 [1,0,0,6,0,5,4,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step147202 : Forces 13 101 11 [1,7,0,6,0,5,4,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step147203 : Forces 13 101 11 [1,7,10,6,0,5,4,0,0,3,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8baa420e21061e3148)] ?_
  decide +kernel

theorem step147204 : Forces 13 101 11 [1,7,0,6,10,5,4,0,0,3,0,2] [] Required := by
  refine priced 7 [(1,p 0x19316a32a928388418420a2c418820c2)] ?_
  decide +kernel

theorem step225294 : Forces 13 101 12 [1,7,0,6,0,5,4,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step225295 : Forces 13 101 12 [1,7,11,6,0,5,4,10,0,3,0,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step225296 : Forces 13 101 12 [1,7,0,6,11,5,4,10,0,3,0,2] [] Required := by
  refine priced 9998 [(45,p 0xc98b519312816938b4984a4a3c618830c2),(128,p 0x64c5a8c98940b49c5a4c34618830c2),(45,p 0x64c5a8c98940a49c524c34618830c2),(21,p 0x19316a32625034418820c2),(157,p 0x19316a32625024418820c2),(160,p 0x19316a32525024418820c2),(602,p 0x19316a2e525024418820c2),(21,p 0x19316a2e525024318818c2),(157,p 0x19316a2e52501c318818c2),(20,p 0x19316a2e4a501c318818c2),(140,p 0x64c5a85a521c318818c2),(206,p 0x64c5a84a521c318818c2)] ?_
  decide +kernel

theorem step225297 : Forces 13 101 12 [1,7,0,6,0,5,4,10,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step225298 : Forces 13 101 12 [1,7,0,6,0,5,4,10,0,3,11,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step147205 : Forces 13 101 11 [1,7,0,6,0,5,4,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step225294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225295⟩, True.intro⟩, step225296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225297⟩, True.intro⟩, step225298⟩, True.intro⟩
  decide +kernel

theorem step147206 : Forces 13 101 11 [1,7,0,6,0,5,4,0,10,3,0,2] [] Required := by
  refine priced 10006 [(100,p 0x3262d4316932620e31062a49483c718838c2),(74,p 0x3262d4316932620e31062a414834418820c2),(523,p 0x3262d431692a4a0e21061e394824418820c2),(273,p 0x3262d43169264a0e21061e314824418820c2),(523,p 0x3262d4316926420e21061e314824418820c2)] ?_
  decide +kernel

theorem step225299 : Forces 13 101 12 [1,7,0,6,0,5,4,0,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step225300 : Forces 13 101 12 [1,7,11,6,0,5,4,0,0,3,10,2] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e3148),(714,p 0xaa2420e21061e2948),(714,p 0x4210)] ?_
  decide +kernel

theorem step225301 : Forces 13 101 12 [1,7,0,6,11,5,4,0,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1c318818c2),(1,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step225302 : Forces 13 101 12 [1,7,0,6,0,5,4,11,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step225303 : Forces 13 101 12 [1,7,0,6,0,5,4,0,11,3,10,2] [] Required := by
  refine priced 10003 [(1429,p 0x2a4a0e25061e394824418820c2),(1428,p 0x529418c6)] ?_
  decide +kernel

theorem step147207 : Forces 13 101 11 [1,7,0,6,0,5,4,0,0,3,10,2] [] Required := by
  refine splitGap ?_ step225299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225300⟩, True.intro⟩, step225301⟩, True.intro⟩, True.intro⟩, step225302⟩, step225303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85963 : Forces 13 101 10 [1,7,0,6,0,5,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step147202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147203⟩, True.intro⟩, step147204⟩, True.intro⟩, True.intro⟩, step147205⟩, step147206⟩, True.intro⟩, step147207⟩, True.intro⟩
  decide +kernel

theorem step41582 : Forces 13 101 9 [1,7,0,6,0,5,4,0,0,3,0,2] [] Required := by
  refine advance 5 7 ?_ step85963
  decide +kernel

theorem step18847 : Forces 13 101 8 [1,7,0,6,0,5,4,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41582
  decide +kernel

theorem step18848 : Forces 13 101 8 [1,0,7,6,0,5,4,0,0,3,0,2] [] Required := by
  refine priced 10002 [(469,p 0x64c5a8cb2520e29062239481ca3162882),(104,p 0x64c5a8caa4a0e21061e394818a3122082),(417,p 0x3262d4653250710830f18a4122082),(104,p 0x3262d4653210710830f18a4122082),(312,p 0x3262d4551210710830d14a4122082),(313,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step18849 : Forces 13 101 8 [1,0,0,6,7,5,4,0,0,3,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb25a0e2d0612828841079a3082),(128,p 0x64c5a8cb25a0e2d0610828841069a3082),(45,p 0x3262d4659290714830841469a3082),(21,p 0x3262d465921071083084146922082),(12,p 0x3262d465921071083084144922082),(145,p 0x19316a32c9083884184922082),(160,p 0x19316a32a9083884184922082),(602,p 0x19316a2ea9083884184922082),(21,p 0x19316a2ea90838841848e1882),(157,p 0x19316a2ea90838841838e1882),(20,p 0x19316a2e990838841838e1882),(140,p 0x19316a2e890838841838e1882),(66,p 0x19316a26890838841838e1882),(140,p 0x3262d44c842038e1882)] ?_
  decide +kernel

theorem step18850 : Forces 13 101 8 [1,0,0,6,0,5,4,7,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18851 : Forces 13 101 8 [1,0,0,6,0,5,4,0,7,3,0,2] [] Required := by
  refine priced 9999 [(244,p 0x64c5a862d264a41c520c4472905922082),(976,p 0x64c5a862d254941c420c3c72905922082),(243,p 0x64c5a862d24c941c420c3c62904922082)] ?_
  decide +kernel

theorem step18852 : Forces 13 101 8 [1,0,0,6,0,5,4,0,0,3,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step8687 : Forces 13 101 7 [1,0,0,6,0,5,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18847⟩, step18848⟩, True.intro⟩, step18849⟩, True.intro⟩, True.intro⟩, step18850⟩, step18851⟩, True.intro⟩, step18852⟩, True.intro⟩
  decide +kernel

theorem step8688 : Forces 13 101 7 [1,0,0,0,6,5,4,0,0,3,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step8689 : Forces 13 101 7 [1,0,0,0,0,5,4,6,0,3,0,2] [] Required := by
  refine priced 10003 [(380,p 0xc98b519312818938c498aa289e3882),(316,p 0xc98b519292814938a49889a4922082),(380,p 0x64c5a859248e1882),(127,p 0x64c5a859238a1082),(379,p 0x19316a1238a1082)] ?_
  decide +kernel

theorem step8690 : Forces 13 101 7 [1,0,0,0,0,5,4,0,6,3,0,2] [] Required := by
  refine collision 5 7 8 10 9 ?_
  decide +kernel

theorem step8691 : Forces 13 101 7 [1,0,0,0,0,5,4,0,0,3,6,2] [] Required := by
  refine collision 5 7 9 11 9 ?_
  decide +kernel

theorem step3286 : Forces 13 101 6 [1,0,0,0,0,5,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8685⟩, step8686⟩, step8687⟩, step8688⟩, True.intro⟩, True.intro⟩, step8689⟩, step8690⟩, True.intro⟩, step8691⟩, True.intro⟩
  decide +kernel

end Pure13L101
