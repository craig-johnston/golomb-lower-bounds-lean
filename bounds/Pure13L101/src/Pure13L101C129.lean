import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23796 : Forces 13 101 9 [1,2,0,0,7,0,5,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53166 : Forces 13 101 10 [1,2,8,0,7,0,5,0,6,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step53167 : Forces 13 101 10 [1,2,8,9,7,0,5,0,6,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step53168 : Forces 13 101 10 [1,2,8,0,7,9,5,0,6,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a4992d0714830941478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step53169 : Forces 13 101 10 [1,2,8,0,7,0,5,9,6,0,0,4] [] Required := by
  refine priced 10000 [(400,p 0x32c98a48c5205a8e54931478a41852082902),(400,p 0x32c98a48a520528e4c931478a41852082902),(533,p 0x3252943c63142108),(1467,p 0x64a5282108)] ?_
  decide +kernel

theorem step53170 : Forces 13 101 10 [1,2,8,0,7,0,5,0,6,9,0,4] [] Required := by
  refine priced 10001 [(317,p 0x3262d431692a520e4c831478a41852082902),(1112,p 0x3262d431692a4a0e44731458a41842082102),(158,p 0x192d6a26420e3c73142108),(953,p 0xb5ac318c)] ?_
  decide +kernel

theorem step257405 : Forces 13 101 13 [1,2,8,0,7,0,5,0,6,0,9,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step257406 : Forces 13 101 13 [1,2,8,12,7,0,5,0,6,0,9,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step404661 : Forces 13 101 15 [1,2,8,0,7,12,5,0,6,0,9,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404662 : Forces 13 101 15 [1,2,8,14,7,12,5,0,6,0,9,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step404663 : Forces 13 101 15 [1,2,8,0,7,12,5,14,6,0,9,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step432529 : Forces 13 101 16 [1,2,8,0,7,12,5,0,6,14,9,4] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step432530 : Forces 13 101 16 [1,2,8,15,7,12,5,0,6,14,9,4] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step432531 : Forces 13 101 16 [1,2,8,0,7,12,5,15,6,14,9,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step404664 : Forces 13 101 15 [1,2,8,0,7,12,5,0,6,14,9,4] [] Required := by
  refine splitGap ?_ step432529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350626 : Forces 13 101 14 [1,2,8,0,7,12,5,0,6,0,9,4] [] Required := by
  refine splitGap ?_ step404661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404663⟩, True.intro⟩, step404664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257407 : Forces 13 101 13 [1,2,8,0,7,12,5,0,6,0,9,4] [] Required := by
  refine advance 10 12 ?_ step350626
  decide +kernel

theorem step257408 : Forces 13 101 13 [1,2,8,0,7,0,5,12,6,0,9,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48a520528e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step257409 : Forces 13 101 13 [1,2,8,0,7,0,5,0,6,12,9,4] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e44731458a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step169713 : Forces 13 101 12 [1,2,8,0,7,0,5,0,6,0,9,4] [] Required := by
  refine splitGap ?_ step257405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step257406⟩, True.intro⟩, step257407⟩, True.intro⟩, step257408⟩, True.intro⟩, step257409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104170 : Forces 13 101 11 [1,2,8,0,7,0,5,0,6,0,9,4] [] Required := by
  refine advance 0 3 ?_ step169713
  decide +kernel

theorem step53171 : Forces 13 101 10 [1,2,8,0,7,0,5,0,6,0,9,4] [] Required := by
  refine advance 1 3 ?_ step104170
  decide +kernel

theorem step23797 : Forces 13 101 9 [1,2,8,0,7,0,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step53166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53167⟩, True.intro⟩, step53168⟩, True.intro⟩, step53169⟩, True.intro⟩, step53170⟩, step53171⟩, True.intro⟩
  decide +kernel

theorem step23798 : Forces 13 101 9 [1,2,0,8,7,0,5,0,6,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x5ca528318c)] ?_
  decide +kernel

theorem step53172 : Forces 13 101 10 [1,2,0,0,7,8,5,0,6,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step53173 : Forces 13 101 10 [1,2,9,0,7,8,5,0,6,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a4992d0714830941478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step53174 : Forces 13 101 10 [1,2,0,9,7,8,5,0,6,0,0,4] [] Required := by
  refine priced 4998 [(128,p 0x32c98a499310716830a4144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step53175 : Forces 13 101 10 [1,2,0,0,7,8,5,9,6,0,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step53176 : Forces 13 101 10 [1,2,0,0,7,8,5,0,6,9,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step53177 : Forces 13 101 10 [1,2,0,0,7,8,5,0,6,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23799 : Forces 13 101 9 [1,2,0,0,7,8,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step53172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53173⟩, step53174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53175⟩, True.intro⟩, step53176⟩, step53177⟩, True.intro⟩
  decide +kernel

theorem step23800 : Forces 13 101 9 [1,2,0,0,7,0,5,8,6,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step53178 : Forces 13 101 10 [1,2,0,0,7,0,5,0,6,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53179 : Forces 13 101 10 [1,2,9,0,7,0,5,0,6,8,0,4] [] Required := by
  refine priced 10002 [(357,p 0x3262d431692a520e4c831468a41852082902),(357,p 0x3262d431692a520e44731468a41852082902),(715,p 0x3262d431692a4a0e44731458841842082102),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53180 : Forces 13 101 10 [1,2,0,9,7,0,5,0,6,8,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53181 : Forces 13 101 10 [1,2,0,0,7,9,5,0,6,8,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step53182 : Forces 13 101 10 [1,2,0,0,7,0,5,9,6,8,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step104171 : Forces 13 101 11 [1,2,0,0,7,0,5,0,6,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step104172 : Forces 13 101 11 [1,2,10,0,7,0,5,0,6,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104173 : Forces 13 101 11 [1,2,0,10,7,0,5,0,6,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104174 : Forces 13 101 11 [1,2,0,0,7,10,5,0,6,8,9,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104175 : Forces 13 101 11 [1,2,0,0,7,0,5,10,6,8,9,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53183 : Forces 13 101 10 [1,2,0,0,7,0,5,0,6,8,9,4] [] Required := by
  refine splitGap ?_ step104171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104172⟩, step104173⟩, True.intro⟩, step104174⟩, True.intro⟩, step104175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23801 : Forces 13 101 9 [1,2,0,0,7,0,5,0,6,8,0,4] [] Required := by
  refine splitGap ?_ step53178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53179⟩, step53180⟩, True.intro⟩, step53181⟩, True.intro⟩, step53182⟩, True.intro⟩, True.intro⟩, step53183⟩, True.intro⟩
  decide +kernel

theorem step53184 : Forces 13 101 10 [1,2,0,0,7,0,5,0,6,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53185 : Forces 13 101 10 [1,2,9,0,7,0,5,0,6,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104176 : Forces 13 101 11 [1,2,0,9,7,0,5,0,6,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104177 : Forces 13 101 11 [1,2,10,9,7,0,5,0,6,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104178 : Forces 13 101 11 [1,2,0,9,7,10,5,0,6,0,8,4] [] Required := by
  refine priced 9 [(1,p 0x64c524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104179 : Forces 13 101 11 [1,2,0,9,7,0,5,10,6,0,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step104180 : Forces 13 101 11 [1,2,0,9,7,0,5,0,6,10,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step53186 : Forces 13 101 10 [1,2,0,9,7,0,5,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step104176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104177⟩, True.intro⟩, True.intro⟩, step104178⟩, True.intro⟩, step104179⟩, True.intro⟩, step104180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104181 : Forces 13 101 11 [1,2,0,0,7,9,5,0,6,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step104182 : Forces 13 101 11 [1,2,10,0,7,9,5,0,6,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step169714 : Forces 13 101 12 [1,2,0,10,7,9,5,0,6,0,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step169715 : Forces 13 101 12 [1,2,11,10,7,9,5,0,6,0,8,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step169716 : Forces 13 101 12 [1,2,0,10,7,9,5,11,6,0,8,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step169717 : Forces 13 101 12 [1,2,0,10,7,9,5,0,6,11,8,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step104183 : Forces 13 101 11 [1,2,0,10,7,9,5,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step169714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169716⟩, True.intro⟩, step169717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104184 : Forces 13 101 11 [1,2,0,0,7,9,5,10,6,0,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step104185 : Forces 13 101 11 [1,2,0,0,7,9,5,0,6,10,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step53187 : Forces 13 101 10 [1,2,0,0,7,9,5,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step104181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104182⟩, step104183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104184⟩, True.intro⟩, step104185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53188 : Forces 13 101 10 [1,2,0,0,7,0,5,9,6,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step104186 : Forces 13 101 11 [1,2,0,0,7,0,5,0,6,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step104187 : Forces 13 101 11 [1,2,10,0,7,0,5,0,6,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104188 : Forces 13 101 11 [1,2,0,10,7,0,5,0,6,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104189 : Forces 13 101 11 [1,2,0,0,7,10,5,0,6,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104190 : Forces 13 101 11 [1,2,0,0,7,0,5,10,6,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53189 : Forces 13 101 10 [1,2,0,0,7,0,5,0,6,9,8,4] [] Required := by
  refine splitGap ?_ step104186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104187⟩, step104188⟩, True.intro⟩, step104189⟩, True.intro⟩, step104190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23802 : Forces 13 101 9 [1,2,0,0,7,0,5,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step53184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53185⟩, step53186⟩, True.intro⟩, step53187⟩, True.intro⟩, step53188⟩, True.intro⟩, step53189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10864 : Forces 13 101 8 [1,2,0,0,7,0,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step23796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23797⟩, step23798⟩, True.intro⟩, step23799⟩, True.intro⟩, step23800⟩, True.intro⟩, step23801⟩, step23802⟩, True.intro⟩
  decide +kernel

theorem step23803 : Forces 13 101 9 [1,2,0,0,0,7,5,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step23804 : Forces 13 101 9 [1,2,8,0,0,7,5,0,6,0,0,4] [] Required := by
  refine priced 9999 [(215,p 0x6593149325a0e29062678e41872083902),(1290,p 0x6592d49264a0e21061e58841842082102),(108,p 0x32b94a49321071e2108),(215,p 0xc94a508420314a),(430,p 0x64a528294a)] ?_
  decide +kernel

theorem step23805 : Forces 13 101 9 [1,2,0,8,0,7,5,0,6,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53190 : Forces 13 101 10 [1,2,0,0,8,7,5,0,6,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step53191 : Forces 13 101 10 [1,2,9,0,8,7,5,0,6,0,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step53192 : Forces 13 101 10 [1,2,0,9,8,7,5,0,6,0,0,4] [] Required := by
  refine priced 4998 [(128,p 0x32c98a499310716830a4144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step53193 : Forces 13 101 10 [1,2,0,0,8,7,5,9,6,0,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step53194 : Forces 13 101 10 [1,2,0,0,8,7,5,0,6,9,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step104191 : Forces 13 101 11 [1,2,0,0,8,7,5,0,6,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step104192 : Forces 13 101 11 [1,2,10,0,8,7,5,0,6,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104193 : Forces 13 101 11 [1,2,0,10,8,7,5,0,6,0,9,4] [] Required := by
  refine priced 9 [(1,p 0x64c524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104194 : Forces 13 101 11 [1,2,0,0,8,7,5,10,6,0,9,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step169718 : Forces 13 101 12 [1,2,0,0,8,7,5,0,6,10,9,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step169719 : Forces 13 101 12 [1,2,11,0,8,7,5,0,6,10,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step169720 : Forces 13 101 12 [1,2,0,11,8,7,5,0,6,10,9,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step169721 : Forces 13 101 12 [1,2,0,0,8,7,5,11,6,10,9,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step104195 : Forces 13 101 11 [1,2,0,0,8,7,5,0,6,10,9,4] [] Required := by
  refine splitGap ?_ step169718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169719⟩, step169720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53195 : Forces 13 101 10 [1,2,0,0,8,7,5,0,6,0,9,4] [] Required := by
  refine splitGap ?_ step104191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104192⟩, step104193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104194⟩, True.intro⟩, step104195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23806 : Forces 13 101 9 [1,2,0,0,8,7,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step53190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53191⟩, step53192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53193⟩, True.intro⟩, step53194⟩, step53195⟩, True.intro⟩
  decide +kernel

theorem step23807 : Forces 13 101 9 [1,2,0,0,0,7,5,8,6,0,0,4] [] Required := by
  refine priced 10002 [(250,p 0x659314918a40b51c528c4d13c618830c2),(438,p 0x659314916a40a51c528c4cd24418820c2),(187,p 0xcb262923cd24418820c2),(500,p 0xcae52923cb24418820c2)] ?_
  decide +kernel

theorem step53196 : Forces 13 101 10 [1,2,0,0,0,7,5,0,6,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step53197 : Forces 13 101 10 [1,2,9,0,0,7,5,0,6,8,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step53198 : Forces 13 101 10 [1,2,0,9,0,7,5,0,6,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step104196 : Forces 13 101 11 [1,2,0,0,9,7,5,0,6,8,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step104197 : Forces 13 101 11 [1,2,10,0,9,7,5,0,6,8,0,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step104198 : Forces 13 101 11 [1,2,0,10,9,7,5,0,6,8,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104199 : Forces 13 101 11 [1,2,0,0,9,7,5,10,6,8,0,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step104200 : Forces 13 101 11 [1,2,0,0,9,7,5,0,6,8,10,4] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step53199 : Forces 13 101 10 [1,2,0,0,9,7,5,0,6,8,0,4] [] Required := by
  refine splitGap ?_ step104196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104197⟩, step104198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104199⟩, True.intro⟩, True.intro⟩, step104200⟩, True.intro⟩
  decide +kernel

theorem step53200 : Forces 13 101 10 [1,2,0,0,0,7,5,9,6,8,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step53201 : Forces 13 101 10 [1,2,0,0,0,7,5,0,6,8,9,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23808 : Forces 13 101 9 [1,2,0,0,0,7,5,0,6,8,0,4] [] Required := by
  refine splitGap ?_ step53196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53197⟩, step53198⟩, step53199⟩, True.intro⟩, True.intro⟩, step53200⟩, True.intro⟩, True.intro⟩, step53201⟩, True.intro⟩
  decide +kernel

theorem step23809 : Forces 13 101 9 [1,2,0,0,0,7,5,0,6,0,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step10865 : Forces 13 101 8 [1,2,0,0,0,7,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step23803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23804⟩, step23805⟩, step23806⟩, True.intro⟩, True.intro⟩, step23807⟩, True.intro⟩, step23808⟩, step23809⟩, True.intro⟩
  decide +kernel

theorem step10866 : Forces 13 101 8 [1,2,0,0,0,0,5,7,6,0,0,4] [] Required := by
  refine priced 10003 [(247,p 0xcb26292314818a3954d134618830c2),(494,p 0xcb26292314816a3954cf2c518828c2),(864,p 0xc94a50d2c91c318818c2)] ?_
  decide +kernel

theorem step23810 : Forces 13 101 9 [1,2,0,0,0,0,5,0,6,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step23811 : Forces 13 101 9 [1,2,8,0,0,0,5,0,6,7,0,4] [] Required := by
  refine priced 10003 [(244,p 0x64c5a862d254a41c99e68a41852082902),(488,p 0x64c5a862d254a41c89e68a41852082902),(244,p 0x64c5a862d254a41c89e58841842082102),(975,p 0x325ad44c841c79a2108),(1220,p 0xb5ac6962108)] ?_
  decide +kernel

theorem step23812 : Forces 13 101 9 [1,2,0,8,0,0,5,0,6,7,0,4] [] Required := by
  refine priced 9997 [(56,p 0x64c5a862d264b41c9a239482c518828c2),(57,p 0x64c5a862d264b41c99e39482c518828c2),(395,p 0x64c5a862d254a41c89e39482c518828c2),(509,p 0x64c5a862d254a41c89e394824418820c2),(339,p 0x64c5a862d254941c89e394824418820c2),(56,p 0x64c5a862d254941c89e314824418820c2)] ?_
  decide +kernel

theorem step53202 : Forces 13 101 10 [1,2,0,0,8,0,5,0,6,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53203 : Forces 13 101 10 [1,2,9,0,8,0,5,0,6,7,0,4] [] Required := by
  refine priced 10002 [(357,p 0x3262d431692a520e4c831468a41852082902),(357,p 0x3262d431692a520e44731468a41852082902),(715,p 0x3262d431692a4a0e44731458841842082102),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53204 : Forces 13 101 10 [1,2,0,9,8,0,5,0,6,7,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step104201 : Forces 13 101 11 [1,2,0,0,8,9,5,0,6,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step104202 : Forces 13 101 11 [1,2,10,0,8,9,5,0,6,7,0,4] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step104203 : Forces 13 101 11 [1,2,0,10,8,9,5,0,6,7,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104204 : Forces 13 101 11 [1,2,0,0,8,9,5,10,6,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step104205 : Forces 13 101 11 [1,2,0,0,8,9,5,0,6,7,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step53205 : Forces 13 101 10 [1,2,0,0,8,9,5,0,6,7,0,4] [] Required := by
  refine splitGap ?_ step104201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104202⟩, step104203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104204⟩, True.intro⟩, True.intro⟩, step104205⟩, True.intro⟩
  decide +kernel

theorem step53206 : Forces 13 101 10 [1,2,0,0,8,0,5,9,6,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step53207 : Forces 13 101 10 [1,2,0,0,8,0,5,0,6,7,9,4] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step23813 : Forces 13 101 9 [1,2,0,0,8,0,5,0,6,7,0,4] [] Required := by
  refine splitGap ?_ step53202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53203⟩, step53204⟩, True.intro⟩, step53205⟩, True.intro⟩, step53206⟩, True.intro⟩, True.intro⟩, step53207⟩, True.intro⟩
  decide +kernel

theorem step23814 : Forces 13 101 9 [1,2,0,0,0,8,5,0,6,7,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step23815 : Forces 13 101 9 [1,2,0,0,0,0,5,8,6,7,0,4] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step23816 : Forces 13 101 9 [1,2,0,0,0,0,5,0,6,7,8,4] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10867 : Forces 13 101 8 [1,2,0,0,0,0,5,0,6,7,0,4] [] Required := by
  refine splitGap ?_ step23810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23811⟩, step23812⟩, step23813⟩, step23814⟩, True.intro⟩, step23815⟩, True.intro⟩, True.intro⟩, step23816⟩, True.intro⟩
  decide +kernel

end Pure13L101
