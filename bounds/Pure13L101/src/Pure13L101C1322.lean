import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38429 : Forces 13 101 9 [1,5,0,0,7,0,3,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80570 : Forces 13 101 10 [1,5,8,0,7,0,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80571 : Forces 13 101 10 [1,5,8,9,7,0,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d072a498a20c41061863083182),(104,p 0x3262d46592d072a498a1cc40e61863083182),(48,p 0x3262d46592d072a418a1cc40e61863083182),(19,p 0xc98b51964b41c89062873103986),(200,p 0xc98b51964b41c89062863103186),(200,p 0xc98b51964a41c89062863103186),(19,p 0xc98b5195ca41c89062863103186),(19,p 0x64c5a8cae420e4473143188),(57,p 0x3262d4657210722398a),(38,p 0x3262d4655210722398a),(19,p 0x3262d4555210722318a),(915,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step80572 : Forces 13 101 10 [1,5,8,0,7,9,3,0,0,4,0,2] [] Required := by
  refine priced 10002 [(123,p 0x3262d4655290712830841478e41872083902),(494,p 0x3262d4655290712830841478a41852082902),(124,p 0x3262d4653250710830841478a41852082902),(1852,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step141222 : Forces 13 101 11 [1,5,8,0,7,0,3,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step141223 : Forces 13 101 11 [1,5,8,10,7,0,3,9,0,4,0,2] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e4c83143988),(833,p 0x19316a2a4a50252722318a),(833,p 0x3262d44c94a0398c)] ?_
  decide +kernel

theorem step141224 : Forces 13 101 11 [1,5,8,0,7,10,3,9,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step141225 : Forces 13 101 11 [1,5,8,0,7,0,3,9,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step141226 : Forces 13 101 11 [1,5,8,0,7,0,3,9,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step80573 : Forces 13 101 10 [1,5,8,0,7,0,3,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step141222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141223⟩, True.intro⟩, step141224⟩, True.intro⟩, True.intro⟩, step141225⟩, True.intro⟩, step141226⟩, True.intro⟩
  decide +kernel

theorem step80574 : Forces 13 101 10 [1,5,8,0,7,0,3,0,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step80575 : Forces 13 101 10 [1,5,8,0,7,0,3,0,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step38430 : Forces 13 101 9 [1,5,8,0,7,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80571⟩, True.intro⟩, step80572⟩, True.intro⟩, step80573⟩, step80574⟩, True.intro⟩, step80575⟩, True.intro⟩
  decide +kernel

theorem step80576 : Forces 13 101 10 [1,5,0,8,7,0,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step80577 : Forces 13 101 10 [1,5,9,8,7,0,3,0,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step80578 : Forces 13 101 10 [1,5,0,8,7,9,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(1250,p 0x19316a32a928388418420a2c418820c2),(208,p 0x64c5a8aa2420e24318818c2),(417,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step141227 : Forces 13 101 11 [1,5,0,8,7,0,3,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141228 : Forces 13 101 11 [1,5,10,8,7,0,3,9,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step141229 : Forces 13 101 11 [1,5,0,8,7,10,3,9,0,4,0,2] [] Required := by
  refine priced 119 [(1,p 0xc98b519312818938a4984a4a44718838c2),(4,p 0x64c5a8c98940b49c4a4c34518828c2),(7,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141230 : Forces 13 101 11 [1,5,0,8,7,0,3,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141231 : Forces 13 101 11 [1,5,0,8,7,0,3,9,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step80579 : Forces 13 101 10 [1,5,0,8,7,0,3,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step141227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141228⟩, True.intro⟩, True.intro⟩, step141229⟩, True.intro⟩, True.intro⟩, step141230⟩, True.intro⟩, step141231⟩, True.intro⟩
  decide +kernel

theorem step80580 : Forces 13 101 10 [1,5,0,8,7,0,3,0,9,4,0,2] [] Required := by
  refine priced 10003 [(476,p 0x3262d431692a520e44731439882c518828c2),(953,p 0x3262d431692a520e447314398824418820c2)] ?_
  decide +kernel

theorem step80581 : Forces 13 101 10 [1,5,0,8,7,0,3,0,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step38431 : Forces 13 101 9 [1,5,0,8,7,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80577⟩, True.intro⟩, True.intro⟩, step80578⟩, True.intro⟩, step80579⟩, step80580⟩, True.intro⟩, step80581⟩, True.intro⟩
  decide +kernel

theorem step38432 : Forces 13 101 9 [1,5,0,0,7,8,3,0,0,4,0,2] [] Required := by
  refine priced 10003 [(217,p 0x64c5a8cb2620e31061482913c718838c2),(218,p 0x64c5a8cb2620e29061282913c718838c2),(1087,p 0x19316a2a890838b1c318818c2),(217,p 0xc98b51521081618c6)] ?_
  decide +kernel

theorem step80582 : Forces 13 101 10 [1,5,0,0,7,0,3,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step141232 : Forces 13 101 11 [1,5,9,0,7,0,3,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step141233 : Forces 13 101 11 [1,5,9,10,7,0,3,8,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step141234 : Forces 13 101 11 [1,5,9,0,7,10,3,8,0,4,0,2] [] Required := by
  refine priced 10003 [(413,p 0x19316a3262502d2714930a49488e41872083902),(166,p 0x64c5a8c94940949c78c41852082102),(1322,p 0xc98b50a4a42108)] ?_
  decide +kernel

theorem step141235 : Forces 13 101 11 [1,5,9,0,7,0,3,8,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step141236 : Forces 13 101 11 [1,5,9,0,7,0,3,8,0,4,10,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step80583 : Forces 13 101 10 [1,5,9,0,7,0,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step141232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141233⟩, True.intro⟩, step141234⟩, True.intro⟩, True.intro⟩, step141235⟩, True.intro⟩, step141236⟩, True.intro⟩
  decide +kernel

theorem step141237 : Forces 13 101 11 [1,5,0,9,7,0,3,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141238 : Forces 13 101 11 [1,5,10,9,7,0,3,8,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step141239 : Forces 13 101 11 [1,5,0,9,7,10,3,8,0,4,0,2] [] Required := by
  refine priced 119 [(1,p 0xc98b519312818938a4984a4a44718838c2),(4,p 0x64c5a8c98940b49c4a4c34518828c2),(7,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141240 : Forces 13 101 11 [1,5,0,9,7,0,3,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141241 : Forces 13 101 11 [1,5,0,9,7,0,3,8,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step80584 : Forces 13 101 10 [1,5,0,9,7,0,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step141237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141238⟩, True.intro⟩, True.intro⟩, step141239⟩, True.intro⟩, True.intro⟩, step141240⟩, True.intro⟩, step141241⟩, True.intro⟩
  decide +kernel

theorem step80585 : Forces 13 101 10 [1,5,0,0,7,9,3,8,0,4,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step80586 : Forces 13 101 10 [1,5,0,0,7,0,3,8,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step80587 : Forces 13 101 10 [1,5,0,0,7,0,3,8,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38433 : Forces 13 101 9 [1,5,0,0,7,0,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step80582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80583⟩, step80584⟩, True.intro⟩, step80585⟩, True.intro⟩, True.intro⟩, step80586⟩, True.intro⟩, step80587⟩, True.intro⟩
  decide +kernel

theorem step80588 : Forces 13 101 10 [1,5,0,0,7,0,3,0,8,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step141242 : Forces 13 101 11 [1,5,9,0,7,0,3,0,8,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step141243 : Forces 13 101 11 [1,5,9,10,7,0,3,0,8,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b493250722398a),(1,p 0xc98b513250722398a)] ?_
  decide +kernel

theorem step141244 : Forces 13 101 11 [1,5,9,0,7,10,3,0,8,4,0,2] [] Required := by
  refine priced 9998 [(833,p 0x19316a18b495290712830841478a41852082902),(209,p 0xc98b5112107162106),(1041,p 0x3262d444841c2108)] ?_
  decide +kernel

theorem step141245 : Forces 13 101 11 [1,5,9,0,7,0,3,10,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step141246 : Forces 13 101 11 [1,5,9,0,7,0,3,0,8,4,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step80589 : Forces 13 101 10 [1,5,9,0,7,0,3,0,8,4,0,2] [] Required := by
  refine splitGap ?_ step141242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141243⟩, True.intro⟩, step141244⟩, True.intro⟩, step141245⟩, True.intro⟩, True.intro⟩, step141246⟩, True.intro⟩
  decide +kernel

theorem step80590 : Forces 13 101 10 [1,5,0,9,7,0,3,0,8,4,0,2] [] Required := by
  refine priced 10003 [(476,p 0x3262d431692a520e44731439882c518828c2),(953,p 0x3262d431692a520e447314398824418820c2)] ?_
  decide +kernel

theorem step80591 : Forces 13 101 10 [1,5,0,0,7,9,3,0,8,4,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step80592 : Forces 13 101 10 [1,5,0,0,7,0,3,9,8,4,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step80593 : Forces 13 101 10 [1,5,0,0,7,0,3,0,8,4,9,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step38434 : Forces 13 101 9 [1,5,0,0,7,0,3,0,8,4,0,2] [] Required := by
  refine splitGap ?_ step80588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80589⟩, step80590⟩, True.intro⟩, step80591⟩, True.intro⟩, step80592⟩, True.intro⟩, True.intro⟩, step80593⟩, True.intro⟩
  decide +kernel

theorem step80594 : Forces 13 101 10 [1,5,0,0,7,0,3,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80595 : Forces 13 101 10 [1,5,9,0,7,0,3,0,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step218895 : Forces 13 101 12 [1,5,0,9,7,0,3,0,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218896 : Forces 13 101 12 [1,5,11,9,7,0,3,0,0,4,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step218897 : Forces 13 101 12 [1,5,0,9,7,11,3,0,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step218898 : Forces 13 101 12 [1,5,0,9,7,0,3,11,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step383061 : Forces 13 101 14 [1,5,0,9,7,0,3,0,11,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step383062 : Forces 13 101 14 [1,5,13,9,7,0,3,0,11,4,8,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a)] ?_
  decide +kernel

theorem step383063 : Forces 13 101 14 [1,5,0,9,7,13,3,0,11,4,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step383064 : Forces 13 101 14 [1,5,0,9,7,0,3,13,11,4,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step311995 : Forces 13 101 13 [1,5,0,9,7,0,3,0,11,4,8,2] [] Required := by
  refine splitGap ?_ step383061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383062⟩, True.intro⟩, True.intro⟩, step383063⟩, True.intro⟩, step383064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218899 : Forces 13 101 12 [1,5,0,9,7,0,3,0,11,4,8,2] [] Required := by
  refine advance 9 11 ?_ step311995
  decide +kernel

theorem step141247 : Forces 13 101 11 [1,5,0,9,7,0,3,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step218895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218896⟩, True.intro⟩, True.intro⟩, step218897⟩, True.intro⟩, step218898⟩, step218899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80596 : Forces 13 101 10 [1,5,0,9,7,0,3,0,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step141247
  decide +kernel

theorem step80597 : Forces 13 101 10 [1,5,0,0,7,9,3,0,0,4,8,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step80598 : Forces 13 101 10 [1,5,0,0,7,0,3,9,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step80599 : Forces 13 101 10 [1,5,0,0,7,0,3,0,9,4,8,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step38435 : Forces 13 101 9 [1,5,0,0,7,0,3,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step80594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80595⟩, step80596⟩, True.intro⟩, step80597⟩, True.intro⟩, step80598⟩, step80599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17264 : Forces 13 101 8 [1,5,0,0,7,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step38429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38430⟩, step38431⟩, True.intro⟩, step38432⟩, True.intro⟩, step38433⟩, step38434⟩, True.intro⟩, step38435⟩, True.intro⟩
  decide +kernel

theorem step38436 : Forces 13 101 9 [1,5,0,0,0,7,3,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step80600 : Forces 13 101 10 [1,5,8,0,0,7,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step80601 : Forces 13 101 10 [1,5,8,9,0,7,3,0,0,4,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8aa6420e21061e2948)] ?_
  decide +kernel

theorem step80602 : Forces 13 101 10 [1,5,8,0,9,7,3,0,0,4,0,2] [] Required := by
  refine priced 10002 [(123,p 0x3262d4655290712830841478e41872083902),(494,p 0x3262d4655290712830841478a41852082902),(124,p 0x3262d4653250710830841478a41852082902),(1852,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step80603 : Forces 13 101 10 [1,5,8,0,0,7,3,9,0,4,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d464c4a0624e31262689041872083902),(812,p 0x19316a2a4a5025271e48841842082102),(250,p 0x64c5a8a92940949c7922106),(188,p 0xc98b5094a46922106),(249,p 0x325ad425291a2108)] ?_
  decide +kernel

theorem step80604 : Forces 13 101 10 [1,5,8,0,0,7,3,0,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step80605 : Forces 13 101 10 [1,5,8,0,0,7,3,0,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step38437 : Forces 13 101 9 [1,5,8,0,0,7,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80601⟩, step80602⟩, True.intro⟩, True.intro⟩, step80603⟩, step80604⟩, True.intro⟩, step80605⟩, True.intro⟩
  decide +kernel

theorem step80606 : Forces 13 101 10 [1,5,0,8,0,7,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step80607 : Forces 13 101 10 [1,5,9,8,0,7,3,0,0,4,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8aa6420e21061e2948)] ?_
  decide +kernel

theorem step80608 : Forces 13 101 10 [1,5,0,8,9,7,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(1250,p 0x19316a32a928388418420a2c418820c2),(208,p 0x64c5a8aa2420e24318818c2),(417,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step218900 : Forces 13 101 12 [1,5,0,8,0,7,3,9,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step218901 : Forces 13 101 12 [1,5,11,8,0,7,3,9,0,4,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step218902 : Forces 13 101 12 [1,5,0,8,11,7,3,9,0,4,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step218903 : Forces 13 101 12 [1,5,0,8,0,7,3,9,11,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step421539 : Forces 13 101 15 [1,5,0,8,0,7,3,9,0,4,11,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step421540 : Forces 13 101 15 [1,5,14,8,0,7,3,9,0,4,11,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step447475 : Forces 13 101 17 [1,5,0,8,14,7,3,9,0,4,11,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447476 : Forces 13 101 17 [1,5,16,8,14,7,3,9,0,4,11,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step447477 : Forces 13 101 17 [1,5,0,8,14,7,3,9,16,4,11,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step439943 : Forces 13 101 16 [1,5,0,8,14,7,3,9,0,4,11,2] [] Required := by
  refine splitGap ?_ step447475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421541 : Forces 13 101 15 [1,5,0,8,14,7,3,9,0,4,11,2] [] Required := by
  refine advance 9 11 ?_ step439943
  decide +kernel

theorem step421542 : Forces 13 101 15 [1,5,0,8,0,7,3,9,14,4,11,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step383065 : Forces 13 101 14 [1,5,0,8,0,7,3,9,0,4,11,2] [] Required := by
  refine splitGap ?_ step421539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421540⟩, True.intro⟩, step421541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311996 : Forces 13 101 13 [1,5,0,8,0,7,3,9,0,4,11,2] [] Required := by
  refine advance 10 12 ?_ step383065
  decide +kernel

theorem step218904 : Forces 13 101 12 [1,5,0,8,0,7,3,9,0,4,11,2] [] Required := by
  refine advance 6 8 ?_ step311996
  decide +kernel

theorem step141248 : Forces 13 101 11 [1,5,0,8,0,7,3,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step218900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218901⟩, True.intro⟩, step218902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218903⟩, True.intro⟩, step218904⟩, True.intro⟩
  decide +kernel

theorem step80609 : Forces 13 101 10 [1,5,0,8,0,7,3,9,0,4,0,2] [] Required := by
  refine advance 5 7 ?_ step141248
  decide +kernel

theorem step80610 : Forces 13 101 10 [1,5,0,8,0,7,3,0,9,4,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step311997 : Forces 13 101 13 [1,5,0,8,0,7,3,0,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step311998 : Forces 13 101 13 [1,5,12,8,0,7,3,0,0,4,9,2] [] Required := by
  refine priced 10001 [(1429,p 0xca6420e21061e3148),(1428,p 0x2a8908388418314a)] ?_
  decide +kernel

theorem step421543 : Forces 13 101 15 [1,5,0,8,12,7,3,0,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step421544 : Forces 13 101 15 [1,5,14,8,12,7,3,0,0,4,9,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step447478 : Forces 13 101 17 [1,5,0,8,12,7,3,14,0,4,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447479 : Forces 13 101 17 [1,5,16,8,12,7,3,14,0,4,9,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step447480 : Forces 13 101 17 [1,5,0,8,12,7,3,14,16,4,9,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step439944 : Forces 13 101 16 [1,5,0,8,12,7,3,14,0,4,9,2] [] Required := by
  refine splitGap ?_ step447478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421545 : Forces 13 101 15 [1,5,0,8,12,7,3,14,0,4,9,2] [] Required := by
  refine advance 9 12 ?_ step439944
  decide +kernel

theorem step421546 : Forces 13 101 15 [1,5,0,8,12,7,3,0,14,4,9,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step383066 : Forces 13 101 14 [1,5,0,8,12,7,3,0,0,4,9,2] [] Required := by
  refine splitGap ?_ step421543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421545⟩, step421546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311999 : Forces 13 101 13 [1,5,0,8,12,7,3,0,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step383066
  decide +kernel

theorem step312000 : Forces 13 101 13 [1,5,0,8,0,7,3,12,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step312001 : Forces 13 101 13 [1,5,0,8,0,7,3,0,12,4,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] ?_
  decide +kernel

theorem step218905 : Forces 13 101 12 [1,5,0,8,0,7,3,0,0,4,9,2] [] Required := by
  refine splitGap ?_ step311997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311998⟩, True.intro⟩, step311999⟩, True.intro⟩, True.intro⟩, step312000⟩, step312001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141249 : Forces 13 101 11 [1,5,0,8,0,7,3,0,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step218905
  decide +kernel

theorem step80611 : Forces 13 101 10 [1,5,0,8,0,7,3,0,0,4,9,2] [] Required := by
  refine advance 5 7 ?_ step141249
  decide +kernel

theorem step38438 : Forces 13 101 9 [1,5,0,8,0,7,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80607⟩, True.intro⟩, step80608⟩, True.intro⟩, True.intro⟩, step80609⟩, step80610⟩, True.intro⟩, step80611⟩, True.intro⟩
  decide +kernel

theorem step38439 : Forces 13 101 9 [1,5,0,0,8,7,3,0,0,4,0,2] [] Required := by
  refine priced 10003 [(217,p 0x64c5a8cb2620e31061482913c718838c2),(218,p 0x64c5a8cb2620e29061282913c718838c2),(1087,p 0x19316a2a890838b1c318818c2),(217,p 0xc98b51521081618c6)] ?_
  decide +kernel

theorem step80612 : Forces 13 101 10 [1,5,0,0,0,7,3,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step80613 : Forces 13 101 10 [1,5,9,0,0,7,3,8,0,4,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d464c4a0624e31262689041872083902),(812,p 0x19316a2a4a5025271e48841842082102),(250,p 0x64c5a8a92940949c7922106),(188,p 0xc98b5094a46922106),(249,p 0x325ad425291a2108)] ?_
  decide +kernel

theorem step312002 : Forces 13 101 13 [1,5,0,9,0,7,3,8,0,4,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step312003 : Forces 13 101 13 [1,5,12,9,0,7,3,8,0,4,0,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step312004 : Forces 13 101 13 [1,5,0,9,12,7,3,8,0,4,0,2] [] Required := by
  refine priced 42 [(2,p 0x19316a326250312718930a4944a4844818840c2),(1,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step312005 : Forces 13 101 13 [1,5,0,9,0,7,3,8,12,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step312006 : Forces 13 101 13 [1,5,0,9,0,7,3,8,0,4,12,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step218906 : Forces 13 101 12 [1,5,0,9,0,7,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step312002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312003⟩, True.intro⟩, step312004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312005⟩, True.intro⟩, step312006⟩, True.intro⟩
  decide +kernel

theorem step141250 : Forces 13 101 11 [1,5,0,9,0,7,3,8,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step218906
  decide +kernel

theorem step80614 : Forces 13 101 10 [1,5,0,9,0,7,3,8,0,4,0,2] [] Required := by
  refine advance 5 7 ?_ step141250
  decide +kernel

theorem step80615 : Forces 13 101 10 [1,5,0,0,9,7,3,8,0,4,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step80616 : Forces 13 101 10 [1,5,0,0,0,7,3,8,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step80617 : Forces 13 101 10 [1,5,0,0,0,7,3,8,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38440 : Forces 13 101 9 [1,5,0,0,0,7,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step80612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80613⟩, step80614⟩, step80615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80616⟩, True.intro⟩, step80617⟩, True.intro⟩
  decide +kernel

theorem step38441 : Forces 13 101 9 [1,5,0,0,0,7,3,0,8,4,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(1,p 0x64c5a862d254a41c420c3cf24418820c2),(1,p 0x64c5a842103c91c318818c2)] ?_
  decide +kernel

theorem step38442 : Forces 13 101 9 [1,5,0,0,0,7,3,0,0,4,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step17265 : Forces 13 101 8 [1,5,0,0,0,7,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step38436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38437⟩, step38438⟩, step38439⟩, True.intro⟩, True.intro⟩, step38440⟩, step38441⟩, True.intro⟩, step38442⟩, True.intro⟩
  decide +kernel

end Pure13L101
