import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8668 : Forces 13 101 7 [1,0,0,5,0,0,4,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step41539 : Forces 13 101 9 [1,6,0,5,0,0,4,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step41540 : Forces 13 101 9 [1,6,8,5,0,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(405,p 0x64c5a8caa520e4cf1ca40c51852882942),(121,p 0x64c5a8caa520e44f18a40a51852882942),(304,p 0xc98b51954941c89e3148),(40,p 0xc98b51954941c89a2948),(81,p 0xc98b5194c941c89a2948),(223,p 0xc98b5154c841c89a2948),(122,p 0xc98b5154c841c79a2948),(607,p 0xc98b5134c841c79a2948),(121,p 0xc98b5134c841c7962948)] ?_
  decide +kernel

theorem step85894 : Forces 13 101 10 [1,6,0,5,8,0,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step85895 : Forces 13 101 10 [1,6,9,5,8,0,4,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step85896 : Forces 13 101 10 [1,6,0,5,8,9,4,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step85897 : Forces 13 101 10 [1,6,0,5,8,0,4,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step85898 : Forces 13 101 10 [1,6,0,5,8,0,4,0,9,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step147160 : Forces 13 101 11 [1,6,0,5,8,0,4,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step147161 : Forces 13 101 11 [1,6,10,5,8,0,4,0,0,3,9,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step147162 : Forces 13 101 11 [1,6,0,5,8,10,4,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step147163 : Forces 13 101 11 [1,6,0,5,8,0,4,10,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147164 : Forces 13 101 11 [1,6,0,5,8,0,4,0,10,3,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step85899 : Forces 13 101 10 [1,6,0,5,8,0,4,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step147160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147161⟩, True.intro⟩, True.intro⟩, step147162⟩, True.intro⟩, step147163⟩, step147164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41541 : Forces 13 101 9 [1,6,0,5,8,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85895⟩, True.intro⟩, True.intro⟩, step85896⟩, True.intro⟩, step85897⟩, step85898⟩, True.intro⟩, step85899⟩, True.intro⟩
  decide +kernel

theorem step85900 : Forces 13 101 10 [1,6,0,5,0,8,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85901 : Forces 13 101 10 [1,6,9,5,0,8,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(192,p 0x3262d465529071483111ca40c51852882942),(962,p 0x64c5a8ca64a0e21061e3148),(769,p 0x64c5a8aa6420e21061e2948)] ?_
  decide +kernel

theorem step85902 : Forces 13 101 10 [1,6,0,5,9,8,4,0,0,3,0,2] [] Required := by
  refine priced 10001 [(1000,p 0x19316a32a948388418420a2c418820c2),(667,p 0x64c5a8aa2420e24318818c2),(333,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step147165 : Forces 13 101 11 [1,6,0,5,0,8,4,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147166 : Forces 13 101 11 [1,6,10,5,0,8,4,9,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step147167 : Forces 13 101 11 [1,6,0,5,10,8,4,9,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147168 : Forces 13 101 11 [1,6,0,5,0,8,4,9,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147169 : Forces 13 101 11 [1,6,0,5,0,8,4,9,0,3,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step85903 : Forces 13 101 10 [1,6,0,5,0,8,4,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step147165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147166⟩, True.intro⟩, step147167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147168⟩, True.intro⟩, step147169⟩, True.intro⟩
  decide +kernel

theorem step85904 : Forces 13 101 10 [1,6,0,5,0,8,4,0,9,3,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step85905 : Forces 13 101 10 [1,6,0,5,0,8,4,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step41542 : Forces 13 101 9 [1,6,0,5,0,8,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85901⟩, True.intro⟩, step85902⟩, True.intro⟩, True.intro⟩, step85903⟩, step85904⟩, True.intro⟩, step85905⟩, True.intro⟩
  decide +kernel

theorem step85906 : Forces 13 101 10 [1,6,0,5,0,0,4,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85907 : Forces 13 101 10 [1,6,9,5,0,0,4,8,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step85908 : Forces 13 101 10 [1,6,0,5,9,0,4,8,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step147170 : Forces 13 101 11 [1,6,0,5,0,9,4,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147171 : Forces 13 101 11 [1,6,10,5,0,9,4,8,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step147172 : Forces 13 101 11 [1,6,0,5,10,9,4,8,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147173 : Forces 13 101 11 [1,6,0,5,0,9,4,8,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step147174 : Forces 13 101 11 [1,6,0,5,0,9,4,8,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step85909 : Forces 13 101 10 [1,6,0,5,0,9,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step147170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147171⟩, True.intro⟩, step147172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147173⟩, True.intro⟩, step147174⟩, True.intro⟩
  decide +kernel

theorem step85910 : Forces 13 101 10 [1,6,0,5,0,0,4,8,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step85911 : Forces 13 101 10 [1,6,0,5,0,0,4,8,0,3,9,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step41543 : Forces 13 101 9 [1,6,0,5,0,0,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85907⟩, True.intro⟩, step85908⟩, step85909⟩, True.intro⟩, True.intro⟩, step85910⟩, True.intro⟩, step85911⟩, True.intro⟩
  decide +kernel

theorem step41544 : Forces 13 101 9 [1,6,0,5,0,0,4,0,8,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c89e394824418820c2),(834,p 0x64c5a862d254941c79e314824418820c2)] ?_
  decide +kernel

theorem step85912 : Forces 13 101 10 [1,6,0,5,0,0,4,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step85913 : Forces 13 101 10 [1,6,9,5,0,0,4,0,0,3,8,2] [] Required := by
  refine priced 10000 [(714,p 0x32990838f3452902946),(715,p 0x174c841c79a2948),(1428,p 0x134c841c79a2948),(714,p 0x4d121071e294a)] ?_
  decide +kernel

theorem step318495 : Forces 13 101 13 [1,6,0,5,9,0,4,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step318496 : Forces 13 101 13 [1,6,12,5,9,0,4,0,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xca64a0e4473143188),(1,p 0x1544841c398c),(1,p 0x1344841c318c)] ?_
  decide +kernel

theorem step441329 : Forces 13 101 16 [1,6,0,5,9,12,4,0,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step441330 : Forces 13 101 16 [1,6,15,5,9,12,4,0,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step450275 : Forces 13 101 18 [1,6,0,5,9,12,4,15,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450276 : Forces 13 101 18 [1,6,17,5,9,12,4,15,0,3,8,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step450277 : Forces 13 101 18 [1,6,0,5,9,12,4,15,17,3,8,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step448266 : Forces 13 101 17 [1,6,0,5,9,12,4,15,0,3,8,2] [] Required := by
  refine splitGap ?_ step450275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441331 : Forces 13 101 16 [1,6,0,5,9,12,4,15,0,3,8,2] [] Required := by
  refine advance 5 7 ?_ step448266
  decide +kernel

theorem step441332 : Forces 13 101 16 [1,6,0,5,9,12,4,0,15,3,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step424282 : Forces 13 101 15 [1,6,0,5,9,12,4,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step441329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441331⟩, step441332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387491 : Forces 13 101 14 [1,6,0,5,9,12,4,0,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step424282
  decide +kernel

theorem step318497 : Forces 13 101 13 [1,6,0,5,9,12,4,0,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387491
  decide +kernel

theorem step441333 : Forces 13 101 16 [1,6,0,5,9,0,4,12,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step441334 : Forces 13 101 16 [1,6,15,5,9,0,4,12,0,3,8,2] [] Required := by
  refine priced 8 [(1,p 0x64a4a0524e4473143988)] ?_
  decide +kernel

theorem step450278 : Forces 13 101 18 [1,6,0,5,9,15,4,12,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450279 : Forces 13 101 18 [1,6,17,5,9,15,4,12,0,3,8,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step450280 : Forces 13 101 18 [1,6,0,5,9,15,4,12,17,3,8,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step448267 : Forces 13 101 17 [1,6,0,5,9,15,4,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step450278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441335 : Forces 13 101 16 [1,6,0,5,9,15,4,12,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step448267
  decide +kernel

theorem step441336 : Forces 13 101 16 [1,6,0,5,9,0,4,12,15,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step424283 : Forces 13 101 15 [1,6,0,5,9,0,4,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step441333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441334⟩, True.intro⟩, True.intro⟩, step441335⟩, True.intro⟩, True.intro⟩, step441336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387492 : Forces 13 101 14 [1,6,0,5,9,0,4,12,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step424283
  decide +kernel

theorem step318498 : Forces 13 101 13 [1,6,0,5,9,0,4,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387492
  decide +kernel

theorem step318499 : Forces 13 101 13 [1,6,0,5,9,0,4,0,12,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step225266 : Forces 13 101 12 [1,6,0,5,9,0,4,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318496⟩, True.intro⟩, True.intro⟩, step318497⟩, True.intro⟩, step318498⟩, step318499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147175 : Forces 13 101 11 [1,6,0,5,9,0,4,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225266
  decide +kernel

theorem step85914 : Forces 13 101 10 [1,6,0,5,9,0,4,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147175
  decide +kernel

theorem step85915 : Forces 13 101 10 [1,6,0,5,0,9,4,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step85916 : Forces 13 101 10 [1,6,0,5,0,0,4,9,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step85917 : Forces 13 101 10 [1,6,0,5,0,0,4,0,9,3,8,2] [] Required := by
  refine priced 10000 [(909,p 0x5ca41c89e39482c418820c2),(909,p 0x4c841c79a294824318818c2),(455,p 0x6962948)] ?_
  decide +kernel

theorem step41545 : Forces 13 101 9 [1,6,0,5,0,0,4,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85913⟩, True.intro⟩, step85914⟩, step85915⟩, True.intro⟩, step85916⟩, step85917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18808 : Forces 13 101 8 [1,6,0,5,0,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41540⟩, True.intro⟩, step41541⟩, step41542⟩, True.intro⟩, step41543⟩, step41544⟩, True.intro⟩, step41545⟩, True.intro⟩
  decide +kernel

theorem step8669 : Forces 13 101 7 [1,6,0,5,0,0,4,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18808
  decide +kernel

theorem step8670 : Forces 13 101 7 [1,0,6,5,0,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(171,p 0xc98b51964c41caa241481ca3162882),(186,p 0xc98b51964c41c9a239481ca3162882),(586,p 0xc98b51954941c89e394814a3122082),(43,p 0xc98b51544841c89e314814a3122082),(500,p 0x64c5a8aa2420e3cb14a4122082),(185,p 0x64c5a8890838f14a50a1082)] ?_
  decide +kernel

theorem step8671 : Forces 13 101 7 [1,0,0,5,6,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(99,p 0xc98b51964c41c99062883105962882),(891,p 0xc98b51954a41c89062873105962882),(99,p 0xc98b51954a41c88e62873105922082),(396,p 0x64c5a8aa2420e3c631438a1082),(347,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step18809 : Forces 13 101 8 [1,0,0,5,0,6,4,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step85918 : Forces 13 101 10 [1,7,0,5,0,6,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85919 : Forces 13 101 10 [1,7,9,5,0,6,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(192,p 0x3262d465529071483111ca40c51852882942),(962,p 0x64c5a8ca64a0e21061e3148),(769,p 0x64c5a8aa6420e21061e2948)] ?_
  decide +kernel

theorem step85920 : Forces 13 101 10 [1,7,0,5,9,6,4,0,0,3,0,2] [] Required := by
  refine priced 10001 [(1000,p 0x19316a32a948388418420a2c418820c2),(667,p 0x64c5a8aa2420e24318818c2),(333,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step225267 : Forces 13 101 12 [1,7,0,5,0,6,4,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step225268 : Forces 13 101 12 [1,7,11,5,0,6,4,9,0,3,0,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step225269 : Forces 13 101 12 [1,7,0,5,11,6,4,9,0,3,0,2] [] Required := by
  refine priced 9999 [(86,p 0x19316a326250312718930c4944a4844818840c2),(29,p 0x19316a32625031271893094944a4844818840c2),(86,p 0xc98b519312818938c4984a4a3c718838c2),(891,p 0x3262d46494a04a4e24418820c2),(431,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step225270 : Forces 13 101 12 [1,7,0,5,0,6,4,9,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step225271 : Forces 13 101 12 [1,7,0,5,0,6,4,9,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step147176 : Forces 13 101 11 [1,7,0,5,0,6,4,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step225267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225268⟩, True.intro⟩, step225269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225270⟩, True.intro⟩, step225271⟩, True.intro⟩
  decide +kernel

theorem step85921 : Forces 13 101 10 [1,7,0,5,0,6,4,9,0,3,0,2] [] Required := by
  refine advance 5 7 ?_ step147176
  decide +kernel

theorem step85922 : Forces 13 101 10 [1,7,0,5,0,6,4,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step387493 : Forces 13 101 14 [1,7,0,5,0,6,4,0,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step387494 : Forces 13 101 14 [1,7,13,5,0,6,4,0,0,3,9,2] [] Required := by
  refine priced 5 [(1,p 0xca6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step387495 : Forces 13 101 14 [1,7,0,5,13,6,4,0,0,3,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x194c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step441337 : Forces 13 101 16 [1,7,0,5,0,6,4,13,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441338 : Forces 13 101 16 [1,7,15,5,0,6,4,13,0,3,9,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step448268 : Forces 13 101 17 [1,7,0,5,15,6,4,13,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448269 : Forces 13 101 17 [1,7,16,5,15,6,4,13,0,3,9,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step448270 : Forces 13 101 17 [1,7,0,5,15,6,4,13,16,3,9,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step441339 : Forces 13 101 16 [1,7,0,5,15,6,4,13,0,3,9,2] [] Required := by
  refine splitGap ?_ step448268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441340 : Forces 13 101 16 [1,7,0,5,0,6,4,13,15,3,9,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step424284 : Forces 13 101 15 [1,7,0,5,0,6,4,13,0,3,9,2] [] Required := by
  refine splitGap ?_ step441337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441338⟩, True.intro⟩, step441339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387496 : Forces 13 101 14 [1,7,0,5,0,6,4,13,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424284
  decide +kernel

theorem step387497 : Forces 13 101 14 [1,7,0,5,0,6,4,0,13,3,9,2] [] Required := by
  refine priced 10002 [(833,p 0x2a520e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step318500 : Forces 13 101 13 [1,7,0,5,0,6,4,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step387493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387494⟩, True.intro⟩, step387495⟩, True.intro⟩, True.intro⟩, step387496⟩, step387497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225272 : Forces 13 101 12 [1,7,0,5,0,6,4,0,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318500
  decide +kernel

theorem step147177 : Forces 13 101 11 [1,7,0,5,0,6,4,0,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225272
  decide +kernel

theorem step85923 : Forces 13 101 10 [1,7,0,5,0,6,4,0,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step147177
  decide +kernel

theorem step41546 : Forces 13 101 9 [1,7,0,5,0,6,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85919⟩, True.intro⟩, step85920⟩, True.intro⟩, True.intro⟩, step85921⟩, step85922⟩, True.intro⟩, step85923⟩, True.intro⟩
  decide +kernel

theorem step18810 : Forces 13 101 8 [1,7,0,5,0,6,4,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41546
  decide +kernel

theorem step18811 : Forces 13 101 8 [1,0,7,5,0,6,4,0,0,3,0,2] [] Required := by
  refine priced 10002 [(469,p 0x64c5a8cb2520e29062239481ca3162882),(104,p 0x64c5a8caa4a0e21061e394818a3122082),(417,p 0x3262d4653250710830f18a4122082),(104,p 0x3262d4653210710830f18a4122082),(312,p 0x3262d4551210710830d14a4122082),(313,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step18812 : Forces 13 101 8 [1,0,0,5,7,6,4,0,0,3,0,2] [] Required := by
  refine priced 10002 [(27,p 0x64c5a8cb2620e290610828841069a3082),(274,p 0x64c5a8cb2620e29061082884106962882),(28,p 0x64c5a8cb25a0e29061082884106962882),(123,p 0x19316a32c9483884185962082),(164,p 0x19316a32a9283884185962082),(329,p 0x19316a32a9083884185962082),(165,p 0x19316a3299083884184922082),(123,p 0x19316a2a89083884184922082),(329,p 0x3262d421080a1082),(616,p 0x1084)] ?_
  decide +kernel

theorem step18813 : Forces 13 101 8 [1,0,0,5,0,6,4,7,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18814 : Forces 13 101 8 [1,0,0,5,0,6,4,0,7,3,0,2] [] Required := by
  refine collision 5 7 8 10 10 ?_
  decide +kernel

theorem step18815 : Forces 13 101 8 [1,0,0,5,0,6,4,0,0,3,7,2] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step8672 : Forces 13 101 7 [1,0,0,5,0,6,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18810⟩, step18811⟩, True.intro⟩, step18812⟩, True.intro⟩, True.intro⟩, step18813⟩, step18814⟩, True.intro⟩, step18815⟩, True.intro⟩
  decide +kernel

theorem step18816 : Forces 13 101 8 [1,0,0,5,0,0,4,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step85924 : Forces 13 101 10 [1,7,0,5,0,0,4,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85925 : Forces 13 101 10 [1,7,9,5,0,0,4,6,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step85926 : Forces 13 101 10 [1,7,0,5,9,0,4,6,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85927 : Forces 13 101 10 [1,7,0,5,0,9,4,6,0,3,0,2] [] Required := by
  refine priced 10000 [(618,p 0x3262d464c4a0624e29262241483c518828c2),(56,p 0xc98b51525281e314824418820c2),(393,p 0xc98b51525281a294824418820c2),(506,p 0xc98b50529418c6)] ?_
  decide +kernel

theorem step85928 : Forces 13 101 10 [1,7,0,5,0,0,4,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step85929 : Forces 13 101 10 [1,7,0,5,0,0,4,6,0,3,9,2] [] Required := by
  refine priced 10003 [(333,p 0xc98940c49caa2414834518828c2),(334,p 0xc98940c49c9a241482c518828c2),(333,p 0x5494a0896294824418820c2),(1667,p 0x34529418c6)] ?_
  decide +kernel

theorem step41547 : Forces 13 101 9 [1,7,0,5,0,0,4,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85925⟩, True.intro⟩, step85926⟩, step85927⟩, True.intro⟩, True.intro⟩, step85928⟩, True.intro⟩, step85929⟩, True.intro⟩
  decide +kernel

theorem step18817 : Forces 13 101 8 [1,7,0,5,0,0,4,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41547
  decide +kernel

theorem step18818 : Forces 13 101 8 [1,0,7,5,0,0,4,6,0,3,0,2] [] Required := by
  refine priced 9998 [(549,p 0x64c5a8c98940c49caa241481ca3162882),(55,p 0x64c5a8c94940a49c89a294814a3122082),(275,p 0x3262d45494a089a294814a3122082),(247,p 0x64c5a8525244d14a4122082),(275,p 0x64c5a852523cb14a4122082),(247,p 0x3262d414a50a1082)] ?_
  decide +kernel

theorem step18819 : Forces 13 101 8 [1,0,0,5,7,0,4,6,0,3,0,2] [] Required := by
  refine priced 10004 [(264,p 0x64c5a8c98940c49ca9062883107962882),(88,p 0x64c5a8c96940a49c89062883107962882),(264,p 0x64c5a8c96940a49c89062883106962882),(35,p 0x64c5a8c96940a49c88e62863105962882),(353,p 0x64c5a8c94940a49c88e62863105962882),(633,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step18820 : Forces 13 101 8 [1,0,0,5,0,7,4,6,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18821 : Forces 13 101 8 [1,0,0,5,0,0,4,6,7,3,0,2] [] Required := by
  refine collision 6 8 8 10 10 ?_
  decide +kernel

theorem step18822 : Forces 13 101 8 [1,0,0,5,0,0,4,6,0,3,7,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step8673 : Forces 13 101 7 [1,0,0,5,0,0,4,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18817⟩, step18818⟩, True.intro⟩, step18819⟩, step18820⟩, True.intro⟩, True.intro⟩, step18821⟩, True.intro⟩, step18822⟩, True.intro⟩
  decide +kernel

theorem step8674 : Forces 13 101 7 [1,0,0,5,0,0,4,0,6,3,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b50c5a4a9483913c72905922082),(714,p 0x316b0a1082)] ?_
  decide +kernel

theorem step8675 : Forces 13 101 7 [1,0,0,5,0,0,4,0,0,3,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step3284 : Forces 13 101 6 [1,0,0,5,0,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8669⟩, step8670⟩, True.intro⟩, step8671⟩, step8672⟩, True.intro⟩, step8673⟩, step8674⟩, True.intro⟩, step8675⟩, True.intro⟩
  decide +kernel

end Pure13L101
