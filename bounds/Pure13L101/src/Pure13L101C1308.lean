import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7932 : Forces 13 101 7 [1,0,0,0,4,0,3,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839320c51e5962882),(1,p 0x19316a3299283911cc51a4922082),(1,p 0x19316a26990838f18c51638e1882)] ?_
  decide +kernel

theorem step38239 : Forces 13 101 9 [1,6,0,0,4,0,3,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80177 : Forces 13 101 10 [1,6,8,0,4,0,3,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80178 : Forces 13 101 10 [1,6,8,9,4,0,3,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step80179 : Forces 13 101 10 [1,6,8,0,4,9,3,0,0,5,0,2] [] Required := by
  refine priced 10002 [(123,p 0x3262d4655290712830841478e41872083902),(494,p 0x3262d4655290712830841478a41852082902),(124,p 0x3262d4653250710830841478a41852082902),(1852,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step140803 : Forces 13 101 11 [1,6,8,0,4,0,3,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step140804 : Forces 13 101 11 [1,6,8,10,4,0,3,9,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step140805 : Forces 13 101 11 [1,6,8,0,4,10,3,9,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step140806 : Forces 13 101 11 [1,6,8,0,4,0,3,9,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step140807 : Forces 13 101 11 [1,6,8,0,4,0,3,9,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step80180 : Forces 13 101 10 [1,6,8,0,4,0,3,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step140803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140804⟩, True.intro⟩, step140805⟩, True.intro⟩, True.intro⟩, step140806⟩, True.intro⟩, step140807⟩, True.intro⟩
  decide +kernel

theorem step80181 : Forces 13 101 10 [1,6,8,0,4,0,3,0,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step80182 : Forces 13 101 10 [1,6,8,0,4,0,3,0,0,5,9,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step38240 : Forces 13 101 9 [1,6,8,0,4,0,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step80177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80178⟩, True.intro⟩, step80179⟩, True.intro⟩, step80180⟩, step80181⟩, True.intro⟩, step80182⟩, True.intro⟩
  decide +kernel

theorem step38241 : Forces 13 101 9 [1,6,0,8,4,0,3,0,0,5,0,2] [] Required := by
  refine priced 10004 [(127,p 0x64c5a8cb2620e549314418834518828c2),(949,p 0x64c5a8caa520e44831439882c518828c2),(190,p 0x64c5a8aa2420e3c731418c6),(126,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step38242 : Forces 13 101 9 [1,6,0,0,4,8,3,0,0,5,0,2] [] Required := by
  refine priced 9999 [(476,p 0x64c5a8cb2620e29061482913c718838c2),(953,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step80183 : Forces 13 101 10 [1,6,0,0,4,0,3,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step140808 : Forces 13 101 11 [1,6,9,0,4,0,3,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step140809 : Forces 13 101 11 [1,6,9,10,4,0,3,8,0,5,0,2] [] Required := by
  refine priced 119 [(1,p 0x19316a32625031272a498a20c41061873083982),(4,p 0x64c5a8c98940b49c99062883103186),(7,p 0x3262d464a4a0524e4483143988)] ?_
  decide +kernel

theorem step140810 : Forces 13 101 11 [1,6,9,0,4,10,3,8,0,5,0,2] [] Required := by
  refine priced 9996 [(172,p 0x19316a326250312718930a49499041882084102),(345,p 0xc98b515292814938949868841842082102),(345,p 0x64c5a8a94940949c58841842082102),(2586,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step140811 : Forces 13 101 11 [1,6,9,0,4,0,3,8,10,5,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step140812 : Forces 13 101 11 [1,6,9,0,4,0,3,8,0,5,10,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step80184 : Forces 13 101 10 [1,6,9,0,4,0,3,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step140808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140809⟩, True.intro⟩, step140810⟩, True.intro⟩, True.intro⟩, step140811⟩, True.intro⟩, step140812⟩, True.intro⟩
  decide +kernel

theorem step80185 : Forces 13 101 10 [1,6,0,9,4,0,3,8,0,5,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step80186 : Forces 13 101 10 [1,6,0,0,4,9,3,8,0,5,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step80187 : Forces 13 101 10 [1,6,0,0,4,0,3,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step80188 : Forces 13 101 10 [1,6,0,0,4,0,3,8,0,5,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38243 : Forces 13 101 9 [1,6,0,0,4,0,3,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step80183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80184⟩, step80185⟩, True.intro⟩, step80186⟩, True.intro⟩, True.intro⟩, step80187⟩, True.intro⟩, step80188⟩, True.intro⟩
  decide +kernel

theorem step80189 : Forces 13 101 10 [1,6,0,0,4,0,3,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140813 : Forces 13 101 11 [1,6,9,0,4,0,3,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140814 : Forces 13 101 11 [1,6,9,10,4,0,3,0,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step140815 : Forces 13 101 11 [1,6,9,0,4,10,3,0,8,5,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step140816 : Forces 13 101 11 [1,6,9,0,4,0,3,10,8,5,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step140817 : Forces 13 101 11 [1,6,9,0,4,0,3,0,8,5,10,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step80190 : Forces 13 101 10 [1,6,9,0,4,0,3,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step140813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140814⟩, True.intro⟩, step140815⟩, True.intro⟩, step140816⟩, True.intro⟩, True.intro⟩, step140817⟩, True.intro⟩
  decide +kernel

theorem step80191 : Forces 13 101 10 [1,6,0,9,4,0,3,0,8,5,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step80192 : Forces 13 101 10 [1,6,0,0,4,9,3,0,8,5,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step80193 : Forces 13 101 10 [1,6,0,0,4,0,3,9,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step140818 : Forces 13 101 11 [1,6,0,0,4,0,3,0,8,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140819 : Forces 13 101 11 [1,6,10,0,4,0,3,0,8,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step140820 : Forces 13 101 11 [1,6,0,10,4,0,3,0,8,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step140821 : Forces 13 101 11 [1,6,0,0,4,10,3,0,8,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step140822 : Forces 13 101 11 [1,6,0,0,4,0,3,10,8,5,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step80194 : Forces 13 101 10 [1,6,0,0,4,0,3,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step140818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140819⟩, step140820⟩, True.intro⟩, step140821⟩, True.intro⟩, step140822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38244 : Forces 13 101 9 [1,6,0,0,4,0,3,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step80189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80190⟩, step80191⟩, True.intro⟩, step80192⟩, True.intro⟩, step80193⟩, True.intro⟩, True.intro⟩, step80194⟩, True.intro⟩
  decide +kernel

theorem step80195 : Forces 13 101 10 [1,6,0,0,4,0,3,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80196 : Forces 13 101 10 [1,6,9,0,4,0,3,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step80197 : Forces 13 101 10 [1,6,0,9,4,0,3,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step80198 : Forces 13 101 10 [1,6,0,0,4,9,3,0,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step218470 : Forces 13 101 12 [1,6,0,0,4,0,3,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step421460 : Forces 13 101 15 [1,6,11,0,4,0,3,9,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421461 : Forces 13 101 15 [1,6,11,14,4,0,3,9,0,5,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step421462 : Forces 13 101 15 [1,6,11,0,4,14,3,9,0,5,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step421463 : Forces 13 101 15 [1,6,11,0,4,0,3,9,14,5,8,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(417,p 0x1120c5162906)] ?_
  decide +kernel

theorem step382825 : Forces 13 101 14 [1,6,11,0,4,0,3,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step421460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421461⟩, True.intro⟩, step421462⟩, True.intro⟩, True.intro⟩, step421463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311586 : Forces 13 101 13 [1,6,11,0,4,0,3,9,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step382825
  decide +kernel

theorem step218471 : Forces 13 101 12 [1,6,11,0,4,0,3,9,0,5,8,2] [] Required := by
  refine advance 6 8 ?_ step311586
  decide +kernel

theorem step218472 : Forces 13 101 12 [1,6,0,11,4,0,3,9,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step218473 : Forces 13 101 12 [1,6,0,0,4,11,3,9,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step218474 : Forces 13 101 12 [1,6,0,0,4,0,3,9,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140823 : Forces 13 101 11 [1,6,0,0,4,0,3,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step218470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218471⟩, step218472⟩, True.intro⟩, step218473⟩, True.intro⟩, True.intro⟩, step218474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80199 : Forces 13 101 10 [1,6,0,0,4,0,3,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step140823
  decide +kernel

theorem step80200 : Forces 13 101 10 [1,6,0,0,4,0,3,0,9,5,8,2] [] Required := by
  refine priced 20 [(1,p 0x64b41c890628f2c518828c2),(2,p 0x4c841c78e628b24318818c2),(1,p 0x4c841c78e628b1c318818c2),(2,p 0x2108)] ?_
  decide +kernel

theorem step38245 : Forces 13 101 9 [1,6,0,0,4,0,3,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step80195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80196⟩, step80197⟩, True.intro⟩, step80198⟩, True.intro⟩, step80199⟩, step80200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17166 : Forces 13 101 8 [1,6,0,0,4,0,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step38239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38240⟩, step38241⟩, True.intro⟩, step38242⟩, True.intro⟩, step38243⟩, step38244⟩, True.intro⟩, step38245⟩, True.intro⟩
  decide +kernel

theorem step7933 : Forces 13 101 7 [1,6,0,0,4,0,3,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step17166
  decide +kernel

theorem step17167 : Forces 13 101 8 [1,0,6,0,4,0,3,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step80201 : Forces 13 101 10 [1,7,6,0,4,0,3,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80202 : Forces 13 101 10 [1,7,6,9,4,0,3,0,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step80203 : Forces 13 101 10 [1,7,6,0,4,9,3,0,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step140824 : Forces 13 101 11 [1,7,6,0,4,0,3,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step140825 : Forces 13 101 11 [1,7,6,10,4,0,3,9,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step140826 : Forces 13 101 11 [1,7,6,0,4,10,3,9,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140827 : Forces 13 101 11 [1,7,6,0,4,0,3,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step140828 : Forces 13 101 11 [1,7,6,0,4,0,3,9,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step80204 : Forces 13 101 10 [1,7,6,0,4,0,3,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step140824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140825⟩, True.intro⟩, step140826⟩, True.intro⟩, True.intro⟩, step140827⟩, True.intro⟩, step140828⟩, True.intro⟩
  decide +kernel

theorem step80205 : Forces 13 101 10 [1,7,6,0,4,0,3,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step80206 : Forces 13 101 10 [1,7,6,0,4,0,3,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step38246 : Forces 13 101 9 [1,7,6,0,4,0,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step80201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80202⟩, True.intro⟩, step80203⟩, True.intro⟩, step80204⟩, step80205⟩, True.intro⟩, step80206⟩, True.intro⟩
  decide +kernel

theorem step17168 : Forces 13 101 8 [1,7,6,0,4,0,3,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step38246
  decide +kernel

theorem step17169 : Forces 13 101 8 [1,0,6,7,4,0,3,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step17170 : Forces 13 101 8 [1,0,6,0,4,7,3,0,0,5,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step38247 : Forces 13 101 9 [1,0,6,0,4,0,3,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step218475 : Forces 13 101 12 [1,8,6,0,4,0,3,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step218476 : Forces 13 101 12 [1,8,6,11,4,0,3,7,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step218477 : Forces 13 101 12 [1,8,6,0,4,11,3,7,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218478 : Forces 13 101 12 [1,8,6,0,4,0,3,7,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step311587 : Forces 13 101 13 [1,8,6,0,4,0,3,7,0,5,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step311588 : Forces 13 101 13 [1,8,6,12,4,0,3,7,0,5,11,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step311589 : Forces 13 101 13 [1,8,6,0,4,12,3,7,0,5,11,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step311590 : Forces 13 101 13 [1,8,6,0,4,0,3,7,12,5,11,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step218479 : Forces 13 101 12 [1,8,6,0,4,0,3,7,0,5,11,2] [] Required := by
  refine splitGap ?_ step311587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311588⟩, True.intro⟩, step311589⟩, True.intro⟩, True.intro⟩, step311590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140829 : Forces 13 101 11 [1,8,6,0,4,0,3,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step218475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218476⟩, True.intro⟩, step218477⟩, True.intro⟩, True.intro⟩, step218478⟩, True.intro⟩, step218479⟩, True.intro⟩
  decide +kernel

theorem step80207 : Forces 13 101 10 [1,8,6,0,4,0,3,7,0,5,0,2] [] Required := by
  refine advance 6 8 ?_ step140829
  decide +kernel

theorem step38248 : Forces 13 101 9 [1,8,6,0,4,0,3,7,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step80207
  decide +kernel

theorem step38249 : Forces 13 101 9 [1,0,6,8,4,0,3,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38250 : Forces 13 101 9 [1,0,6,0,4,8,3,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38251 : Forces 13 101 9 [1,0,6,0,4,0,3,7,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step38252 : Forces 13 101 9 [1,0,6,0,4,0,3,7,0,5,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17171 : Forces 13 101 8 [1,0,6,0,4,0,3,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step38247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38248⟩, True.intro⟩, step38249⟩, True.intro⟩, step38250⟩, True.intro⟩, True.intro⟩, step38251⟩, True.intro⟩, step38252⟩, True.intro⟩
  decide +kernel

theorem step17172 : Forces 13 101 8 [1,0,6,0,4,0,3,0,7,5,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step38253 : Forces 13 101 9 [1,0,6,0,4,0,3,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step38254 : Forces 13 101 9 [1,8,6,0,4,0,3,0,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step38255 : Forces 13 101 9 [1,0,6,8,4,0,3,0,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step38256 : Forces 13 101 9 [1,0,6,0,4,8,3,0,0,5,7,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step140830 : Forces 13 101 11 [1,0,6,0,4,0,3,8,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140831 : Forces 13 101 11 [1,10,6,0,4,0,3,8,0,5,7,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step140832 : Forces 13 101 11 [1,0,6,10,4,0,3,8,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step140833 : Forces 13 101 11 [1,0,6,0,4,10,3,8,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step140834 : Forces 13 101 11 [1,0,6,0,4,0,3,8,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step80208 : Forces 13 101 10 [1,0,6,0,4,0,3,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step140830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140831⟩, True.intro⟩, step140832⟩, True.intro⟩, step140833⟩, True.intro⟩, True.intro⟩, step140834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38257 : Forces 13 101 9 [1,0,6,0,4,0,3,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step80208
  decide +kernel

theorem step38258 : Forces 13 101 9 [1,0,6,0,4,0,3,0,8,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step17173 : Forces 13 101 8 [1,0,6,0,4,0,3,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step38253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38254⟩, True.intro⟩, step38255⟩, True.intro⟩, step38256⟩, True.intro⟩, step38257⟩, step38258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7934 : Forces 13 101 7 [1,0,6,0,4,0,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step17167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17168⟩, True.intro⟩, step17169⟩, True.intro⟩, step17170⟩, True.intro⟩, step17171⟩, step17172⟩, True.intro⟩, step17173⟩, True.intro⟩
  decide +kernel

theorem step7935 : Forces 13 101 7 [1,0,0,6,4,0,3,0,0,5,0,2] [] Required := by
  refine priced 10002 [(134,p 0xc98b51964b41c89062883106962882),(150,p 0xc98b51964b41c89062883105962882),(134,p 0xc98b51954a41c89062873105962882),(492,p 0xc98b51954a41c88e62873105962882),(135,p 0xc98b51954941c88e62873105962882),(462,p 0x64c5a8aa2420e3c731438a1082),(344,p 0x325ad421080a1082)] ?_
  decide +kernel

theorem step7936 : Forces 13 101 7 [1,0,0,0,4,6,3,0,0,5,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step17174 : Forces 13 101 8 [1,0,0,0,4,0,3,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step140835 : Forces 13 101 11 [1,7,0,0,4,0,3,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step218480 : Forces 13 101 12 [1,7,10,0,4,0,3,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step218481 : Forces 13 101 12 [1,7,10,11,4,0,3,6,0,5,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step218482 : Forces 13 101 12 [1,7,10,0,4,11,3,6,0,5,0,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step218483 : Forces 13 101 12 [1,7,10,0,4,0,3,6,11,5,0,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step218484 : Forces 13 101 12 [1,7,10,0,4,0,3,6,0,5,11,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step140836 : Forces 13 101 11 [1,7,10,0,4,0,3,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step218480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218481⟩, True.intro⟩, step218482⟩, True.intro⟩, True.intro⟩, step218483⟩, True.intro⟩, step218484⟩, True.intro⟩
  decide +kernel

theorem step140837 : Forces 13 101 11 [1,7,0,10,4,0,3,6,0,5,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step140838 : Forces 13 101 11 [1,7,0,0,4,10,3,6,0,5,0,2] [] Required := by
  refine priced 9994 [(120,p 0x3262d464c4a0624e312618929544818840c2),(121,p 0x3262d464c4a0624e312618929544718838c2),(120,p 0x3262d464c4a0624e292614929344718838c2),(1326,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step140839 : Forces 13 101 11 [1,7,0,0,4,0,3,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step218485 : Forces 13 101 12 [1,7,0,0,4,0,3,6,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step382826 : Forces 13 101 14 [1,7,11,0,4,0,3,6,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382827 : Forces 13 101 14 [1,7,11,13,4,0,3,6,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step382828 : Forces 13 101 14 [1,7,11,0,4,13,3,6,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step382829 : Forces 13 101 14 [1,7,11,0,4,0,3,6,13,5,10,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step311591 : Forces 13 101 13 [1,7,11,0,4,0,3,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step382826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382827⟩, True.intro⟩, step382828⟩, True.intro⟩, True.intro⟩, step382829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218486 : Forces 13 101 12 [1,7,11,0,4,0,3,6,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step311591
  decide +kernel

theorem step218487 : Forces 13 101 12 [1,7,0,11,4,0,3,6,0,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step218488 : Forces 13 101 12 [1,7,0,0,4,11,3,6,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step218489 : Forces 13 101 12 [1,7,0,0,4,0,3,6,11,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step140840 : Forces 13 101 11 [1,7,0,0,4,0,3,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step218485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218486⟩, step218487⟩, True.intro⟩, step218488⟩, True.intro⟩, True.intro⟩, step218489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80209 : Forces 13 101 10 [1,7,0,0,4,0,3,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step140835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140836⟩, step140837⟩, True.intro⟩, step140838⟩, True.intro⟩, True.intro⟩, step140839⟩, True.intro⟩, step140840⟩, True.intro⟩
  decide +kernel

theorem step38259 : Forces 13 101 9 [1,7,0,0,4,0,3,6,0,5,0,2] [] Required := by
  refine advance 6 8 ?_ step80209
  decide +kernel

theorem step17175 : Forces 13 101 8 [1,7,0,0,4,0,3,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step38259
  decide +kernel

theorem step38260 : Forces 13 101 9 [1,0,7,0,4,0,3,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step38261 : Forces 13 101 9 [1,8,7,0,4,0,3,6,0,5,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step38262 : Forces 13 101 9 [1,0,7,8,4,0,3,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38263 : Forces 13 101 9 [1,0,7,0,4,8,3,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38264 : Forces 13 101 9 [1,0,7,0,4,0,3,6,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step38265 : Forces 13 101 9 [1,0,7,0,4,0,3,6,0,5,8,2] [] Required := by
  refine priced 9998 [(588,p 0xc98940c49c99062911c83162882),(588,p 0xa92940949c88e628b14830e1882),(1471,p 0xa1082)] ?_
  decide +kernel

theorem step17176 : Forces 13 101 8 [1,0,7,0,4,0,3,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step38260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38261⟩, True.intro⟩, step38262⟩, True.intro⟩, step38263⟩, True.intro⟩, True.intro⟩, step38264⟩, True.intro⟩, step38265⟩, True.intro⟩
  decide +kernel

theorem step17177 : Forces 13 101 8 [1,0,0,7,4,0,3,6,0,5,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17178 : Forces 13 101 8 [1,0,0,0,4,7,3,6,0,5,0,2] [] Required := by
  refine priced 9999 [(86,p 0x64c5a8c98940c49c624c3125268a24082),(29,p 0x64c5a8c98940c49c624c2525268a24082),(86,p 0x64c5a8c98940c49c624c25251e79e3882),(891,p 0x19316a324a5025271a4922082),(431,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step17179 : Forces 13 101 8 [1,0,0,0,4,0,3,6,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step17180 : Forces 13 101 8 [1,0,0,0,4,0,3,6,0,5,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7937 : Forces 13 101 7 [1,0,0,0,4,0,3,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17175⟩, step17176⟩, step17177⟩, True.intro⟩, step17178⟩, True.intro⟩, True.intro⟩, step17179⟩, True.intro⟩, step17180⟩, True.intro⟩
  decide +kernel

theorem step7938 : Forces 13 101 7 [1,0,0,0,4,0,3,0,6,5,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step17181 : Forces 13 101 8 [1,0,0,0,4,0,3,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step17182 : Forces 13 101 8 [1,7,0,0,4,0,3,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step80210 : Forces 13 101 10 [1,0,7,0,4,0,3,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step311592 : Forces 13 101 13 [1,9,7,0,4,0,3,0,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step311593 : Forces 13 101 13 [1,9,7,12,4,0,3,0,0,5,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step311594 : Forces 13 101 13 [1,9,7,0,4,12,3,0,0,5,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step421464 : Forces 13 101 15 [1,9,7,0,4,0,3,12,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421465 : Forces 13 101 15 [1,9,7,14,4,0,3,12,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x29291a318a)] ?_
  decide +kernel

theorem step421466 : Forces 13 101 15 [1,9,7,0,4,14,3,12,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step421467 : Forces 13 101 15 [1,9,7,0,4,0,3,12,14,5,6,2] [] Required := by
  refine priced 10002 [(667,p 0x44831468a41852082902),(1333,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step382830 : Forces 13 101 14 [1,9,7,0,4,0,3,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step421464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421465⟩, True.intro⟩, step421466⟩, True.intro⟩, True.intro⟩, step421467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311595 : Forces 13 101 13 [1,9,7,0,4,0,3,12,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step382830
  decide +kernel

theorem step311596 : Forces 13 101 13 [1,9,7,0,4,0,3,0,12,5,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step218490 : Forces 13 101 12 [1,9,7,0,4,0,3,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step311592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311593⟩, True.intro⟩, step311594⟩, True.intro⟩, step311595⟩, step311596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140841 : Forces 13 101 11 [1,9,7,0,4,0,3,0,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step218490
  decide +kernel

theorem step80211 : Forces 13 101 10 [1,9,7,0,4,0,3,0,0,5,6,2] [] Required := by
  refine advance 0 2 ?_ step140841
  decide +kernel

theorem step80212 : Forces 13 101 10 [1,0,7,9,4,0,3,0,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step80213 : Forces 13 101 10 [1,0,7,0,4,9,3,0,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step140842 : Forces 13 101 11 [1,0,7,0,4,0,3,9,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140843 : Forces 13 101 11 [1,10,7,0,4,0,3,9,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step140844 : Forces 13 101 11 [1,0,7,10,4,0,3,9,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e44831439881cc3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step140845 : Forces 13 101 11 [1,0,7,0,4,10,3,9,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step140846 : Forces 13 101 11 [1,0,7,0,4,0,3,9,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step80214 : Forces 13 101 10 [1,0,7,0,4,0,3,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step140842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140843⟩, True.intro⟩, step140844⟩, True.intro⟩, step140845⟩, True.intro⟩, True.intro⟩, step140846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80215 : Forces 13 101 10 [1,0,7,0,4,0,3,0,9,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38266 : Forces 13 101 9 [1,0,7,0,4,0,3,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step80210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80211⟩, True.intro⟩, step80212⟩, True.intro⟩, step80213⟩, True.intro⟩, step80214⟩, step80215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17183 : Forces 13 101 8 [1,0,7,0,4,0,3,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step38266
  decide +kernel

theorem step17184 : Forces 13 101 8 [1,0,0,7,4,0,3,0,0,5,6,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step17185 : Forces 13 101 8 [1,0,0,0,4,7,3,0,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step17186 : Forces 13 101 8 [1,0,0,0,4,0,3,7,0,5,6,2] [] Required := by
  refine priced 10003 [(702,p 0x19312818939324c5227962882),(87,p 0x12948f1cc51638e1882),(88,p 0x12948f18c51638a1082),(263,p 0x18c61638a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step17187 : Forces 13 101 8 [1,0,0,0,4,0,3,0,7,5,6,2] [] Required := by
  refine priced 10003 [(380,p 0xc98839324c51e7962882),(126,p 0xa92838f1cc51e5962882),(633,p 0x992838f1cc51a58e1882),(507,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step7939 : Forces 13 101 7 [1,0,0,0,4,0,3,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step17181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17182⟩, step17183⟩, step17184⟩, True.intro⟩, step17185⟩, True.intro⟩, step17186⟩, step17187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3078 : Forces 13 101 6 [1,0,0,0,4,0,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7933⟩, step7934⟩, step7935⟩, True.intro⟩, step7936⟩, True.intro⟩, step7937⟩, step7938⟩, True.intro⟩, step7939⟩, True.intro⟩
  decide +kernel

theorem step7940 : Forces 13 101 7 [1,0,0,0,4,0,3,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step7941 : Forces 13 101 7 [1,6,0,0,4,0,3,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

end Pure13L101
