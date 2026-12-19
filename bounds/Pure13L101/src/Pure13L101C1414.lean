import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39950 : Forces 13 101 9 [1,4,0,0,6,0,7,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83230 : Forces 13 101 10 [1,4,8,0,6,0,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83231 : Forces 13 101 10 [1,4,8,9,6,0,7,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step144065 : Forces 13 101 11 [1,4,8,0,6,9,7,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step144066 : Forces 13 101 11 [1,4,8,10,6,9,7,0,3,0,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step144067 : Forces 13 101 11 [1,4,8,0,6,9,7,10,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144068 : Forces 13 101 11 [1,4,8,0,6,9,7,0,3,10,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step144069 : Forces 13 101 11 [1,4,8,0,6,9,7,0,3,0,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step83232 : Forces 13 101 10 [1,4,8,0,6,9,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144067⟩, True.intro⟩, step144068⟩, step144069⟩, True.intro⟩
  decide +kernel

theorem step83233 : Forces 13 101 10 [1,4,8,0,6,0,7,9,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step83234 : Forces 13 101 10 [1,4,8,0,6,0,7,0,3,9,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step144070 : Forces 13 101 11 [1,4,8,0,6,0,7,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144071 : Forces 13 101 11 [1,4,8,10,6,0,7,0,3,0,9,2] [] Required := by
  refine priced 9998 [(1034,p 0x1931492a4a0e4c73143188),(345,p 0xc96a49325071e318a),(345,p 0x2e52924c941c398c)] ?_
  decide +kernel

theorem step422893 : Forces 13 101 15 [1,4,8,0,6,10,7,0,3,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step422894 : Forces 13 101 15 [1,4,8,14,6,10,7,0,3,0,9,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step422895 : Forces 13 101 15 [1,4,8,0,6,10,7,14,3,0,9,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step422896 : Forces 13 101 15 [1,4,8,0,6,10,7,0,3,14,9,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step385565 : Forces 13 101 14 [1,4,8,0,6,10,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step422893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422895⟩, True.intro⟩, step422896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315426 : Forces 13 101 13 [1,4,8,0,6,10,7,0,3,0,9,2] [] Required := by
  refine advance 0 3 ?_ step385565
  decide +kernel

theorem step222155 : Forces 13 101 12 [1,4,8,0,6,10,7,0,3,0,9,2] [] Required := by
  refine advance 1 3 ?_ step315426
  decide +kernel

theorem step144072 : Forces 13 101 11 [1,4,8,0,6,10,7,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222155
  decide +kernel

theorem step144073 : Forces 13 101 11 [1,4,8,0,6,0,7,10,3,0,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144074 : Forces 13 101 11 [1,4,8,0,6,0,7,0,3,10,9,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83235 : Forces 13 101 10 [1,4,8,0,6,0,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144071⟩, True.intro⟩, step144072⟩, True.intro⟩, step144073⟩, True.intro⟩, step144074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39951 : Forces 13 101 9 [1,4,8,0,6,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83231⟩, True.intro⟩, step83232⟩, True.intro⟩, step83233⟩, True.intro⟩, step83234⟩, step83235⟩, True.intro⟩
  decide +kernel

theorem step83236 : Forces 13 101 10 [1,4,0,8,6,0,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step83237 : Forces 13 101 10 [1,4,9,8,6,0,7,0,3,0,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step144075 : Forces 13 101 11 [1,4,0,8,6,9,7,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step144076 : Forces 13 101 11 [1,4,10,8,6,9,7,0,3,0,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step144077 : Forces 13 101 11 [1,4,0,8,6,9,7,10,3,0,0,2] [] Required := by
  refine priced 10006 [(36,p 0x659314918a40c51c628c44818840c2),(250,p 0x659314918a40c51c628c34518828c2),(1143,p 0x1964a524529024418820c2)] ?_
  decide +kernel

theorem step144078 : Forces 13 101 11 [1,4,0,8,6,9,7,0,3,10,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a18b499310714830a4144a083c718838c2),(833,p 0x64c5a862d254941c420c2c418820c2)] ?_
  decide +kernel

theorem step222156 : Forces 13 101 12 [1,4,0,8,6,9,7,0,3,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step222157 : Forces 13 101 12 [1,4,11,8,6,9,7,0,3,0,10,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step222158 : Forces 13 101 12 [1,4,0,8,6,9,7,11,3,0,10,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step222159 : Forces 13 101 12 [1,4,0,8,6,9,7,0,3,11,10,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step144079 : Forces 13 101 11 [1,4,0,8,6,9,7,0,3,0,10,2] [] Required := by
  refine splitGap ?_ step222156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222158⟩, True.intro⟩, step222159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83238 : Forces 13 101 10 [1,4,0,8,6,9,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144077⟩, True.intro⟩, step144078⟩, step144079⟩, True.intro⟩
  decide +kernel

theorem step83239 : Forces 13 101 10 [1,4,0,8,6,0,7,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step144080 : Forces 13 101 11 [1,4,0,8,6,0,7,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step144081 : Forces 13 101 11 [1,4,10,8,6,0,7,0,3,9,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step144082 : Forces 13 101 11 [1,4,0,8,6,10,7,0,3,9,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b50c5a4c9483894184a0a2c518828c2),(833,p 0x64c5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step144083 : Forces 13 101 11 [1,4,0,8,6,0,7,10,3,9,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144084 : Forces 13 101 11 [1,4,0,8,6,0,7,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83240 : Forces 13 101 10 [1,4,0,8,6,0,7,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144081⟩, True.intro⟩, True.intro⟩, step144082⟩, True.intro⟩, step144083⟩, True.intro⟩, True.intro⟩, step144084⟩, True.intro⟩
  decide +kernel

theorem step144085 : Forces 13 101 11 [1,4,0,8,6,0,7,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step144086 : Forces 13 101 11 [1,4,10,8,6,0,7,0,3,0,9,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step315427 : Forces 13 101 13 [1,4,0,8,6,10,7,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315428 : Forces 13 101 13 [1,4,12,8,6,10,7,0,3,0,9,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315429 : Forces 13 101 13 [1,4,0,8,6,10,7,12,3,0,9,2] [] Required := by
  refine priced 49 [(4,p 0xc98a48c520528e34518828c2),(1,p 0x64a52452902c518828c2)] ?_
  decide +kernel

theorem step315430 : Forces 13 101 13 [1,4,0,8,6,10,7,0,3,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step222160 : Forces 13 101 12 [1,4,0,8,6,10,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315429⟩, True.intro⟩, step315430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144087 : Forces 13 101 11 [1,4,0,8,6,10,7,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222160
  decide +kernel

theorem step144088 : Forces 13 101 11 [1,4,0,8,6,0,7,10,3,0,9,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c9314398834518828c2),(527,p 0x64c52462904c831431882c518828c2)] ?_
  decide +kernel

theorem step315431 : Forces 13 101 13 [1,4,0,8,6,0,7,0,3,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315432 : Forces 13 101 13 [1,4,12,8,6,0,7,0,3,10,9,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step315433 : Forces 13 101 13 [1,4,0,8,6,12,7,0,3,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step315434 : Forces 13 101 13 [1,4,0,8,6,0,7,12,3,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step222161 : Forces 13 101 12 [1,4,0,8,6,0,7,0,3,10,9,2] [] Required := by
  refine splitGap ?_ step315431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315432⟩, True.intro⟩, True.intro⟩, step315433⟩, True.intro⟩, step315434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144089 : Forces 13 101 11 [1,4,0,8,6,0,7,0,3,10,9,2] [] Required := by
  refine advance 10 12 ?_ step222161
  decide +kernel

theorem step83241 : Forces 13 101 10 [1,4,0,8,6,0,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144086⟩, True.intro⟩, True.intro⟩, step144087⟩, True.intro⟩, step144088⟩, True.intro⟩, step144089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39952 : Forces 13 101 9 [1,4,0,8,6,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83237⟩, True.intro⟩, True.intro⟩, step83238⟩, True.intro⟩, step83239⟩, True.intro⟩, step83240⟩, step83241⟩, True.intro⟩
  decide +kernel

theorem step83242 : Forces 13 101 10 [1,4,0,0,6,8,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83243 : Forces 13 101 10 [1,4,9,0,6,8,7,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step83244 : Forces 13 101 10 [1,4,0,9,6,8,7,0,3,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step83245 : Forces 13 101 10 [1,4,0,0,6,8,7,9,3,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0xcb26292314814a38f34518828c2),(294,p 0x659314916a40f2c518828c2),(294,p 0x659314916a40d2c518828c2),(589,p 0x32c94a48b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step144090 : Forces 13 101 11 [1,4,0,0,6,8,7,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144091 : Forces 13 101 11 [1,4,10,0,6,8,7,0,3,9,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step222162 : Forces 13 101 12 [1,4,0,10,6,8,7,0,3,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step222163 : Forces 13 101 12 [1,4,11,10,6,8,7,0,3,9,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step222164 : Forces 13 101 12 [1,4,0,10,6,8,7,11,3,9,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step450131 : Forces 13 101 18 [1,4,0,10,6,8,7,0,3,9,11,2] [17] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step450132 : Forces 13 101 18 [1,4,17,10,6,8,7,0,3,9,11,2] [] Required := by
  refine collision 0 3 9 12 22 ?_
  decide +kernel

theorem step450133 : Forces 13 101 18 [1,4,0,10,6,8,7,17,3,9,11,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step447867 : Forces 13 101 17 [1,4,0,10,6,8,7,0,3,9,11,2] [] Required := by
  refine splitGap ?_ step450131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440530 : Forces 13 101 16 [1,4,0,10,6,8,7,0,3,9,11,2] [] Required := by
  refine advance 3 5 ?_ step447867
  decide +kernel

theorem step422897 : Forces 13 101 15 [1,4,0,10,6,8,7,0,3,9,11,2] [] Required := by
  refine advance 5 7 ?_ step440530
  decide +kernel

theorem step385566 : Forces 13 101 14 [1,4,0,10,6,8,7,0,3,9,11,2] [] Required := by
  refine advance 4 6 ?_ step422897
  decide +kernel

theorem step315435 : Forces 13 101 13 [1,4,0,10,6,8,7,0,3,9,11,2] [] Required := by
  refine advance 10 12 ?_ step385566
  decide +kernel

theorem step222165 : Forces 13 101 12 [1,4,0,10,6,8,7,0,3,9,11,2] [] Required := by
  refine advance 8 10 ?_ step315435
  decide +kernel

theorem step144092 : Forces 13 101 11 [1,4,0,10,6,8,7,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step222162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222164⟩, True.intro⟩, True.intro⟩, step222165⟩, True.intro⟩
  decide +kernel

theorem step144093 : Forces 13 101 11 [1,4,0,0,6,8,7,10,3,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step144094 : Forces 13 101 11 [1,4,0,0,6,8,7,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83246 : Forces 13 101 10 [1,4,0,0,6,8,7,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144091⟩, step144092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144093⟩, True.intro⟩, True.intro⟩, step144094⟩, True.intro⟩
  decide +kernel

theorem step144095 : Forces 13 101 11 [1,4,0,0,6,8,7,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step144096 : Forces 13 101 11 [1,4,10,0,6,8,7,0,3,0,9,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step315436 : Forces 13 101 13 [1,4,0,10,6,8,7,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315437 : Forces 13 101 13 [1,4,12,10,6,8,7,0,3,0,9,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step315438 : Forces 13 101 13 [1,4,0,10,6,8,7,12,3,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step315439 : Forces 13 101 13 [1,4,0,10,6,8,7,0,3,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step222166 : Forces 13 101 12 [1,4,0,10,6,8,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315438⟩, True.intro⟩, step315439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144097 : Forces 13 101 11 [1,4,0,10,6,8,7,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222166
  decide +kernel

theorem step144098 : Forces 13 101 11 [1,4,0,0,6,8,7,10,3,0,9,2] [] Required := by
  refine priced 9999 [(159,p 0x64c52462902d4714a30f2c518828c2),(793,p 0x19314918a40f2c518828c2),(477,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step144099 : Forces 13 101 11 [1,4,0,0,6,8,7,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step83247 : Forces 13 101 10 [1,4,0,0,6,8,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144096⟩, step144097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144098⟩, True.intro⟩, step144099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39953 : Forces 13 101 9 [1,4,0,0,6,8,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83243⟩, step83244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83245⟩, True.intro⟩, step83246⟩, step83247⟩, True.intro⟩
  decide +kernel

theorem step39954 : Forces 13 101 9 [1,4,0,0,6,0,7,8,3,0,0,2] [] Required := by
  refine priced 10001 [(130,p 0x659314918a40a51c992628f34518828c2),(779,p 0x659314918a40a51c992628d2c518828c2),(130,p 0x32c98a48a520992628d2c518828c2),(130,p 0xc5ac78c628b24318818c2)] ?_
  decide +kernel

theorem step83248 : Forces 13 101 10 [1,4,0,0,6,0,7,0,3,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step144100 : Forces 13 101 11 [1,4,9,0,6,0,7,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step144101 : Forces 13 101 11 [1,4,9,10,6,0,7,0,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step315440 : Forces 13 101 13 [1,4,9,0,6,10,7,0,3,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step315441 : Forces 13 101 13 [1,4,9,12,6,10,7,0,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step315442 : Forces 13 101 13 [1,4,9,0,6,10,7,12,3,8,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step315443 : Forces 13 101 13 [1,4,9,0,6,10,7,0,3,8,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step222167 : Forces 13 101 12 [1,4,9,0,6,10,7,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step315440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315442⟩, True.intro⟩, True.intro⟩, step315443⟩, True.intro⟩
  decide +kernel

theorem step144102 : Forces 13 101 11 [1,4,9,0,6,10,7,0,3,8,0,2] [] Required := by
  refine advance 8 10 ?_ step222167
  decide +kernel

theorem step144103 : Forces 13 101 11 [1,4,9,0,6,0,7,10,3,8,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144104 : Forces 13 101 11 [1,4,9,0,6,0,7,0,3,8,10,2] [] Required := by
  refine priced 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step83249 : Forces 13 101 10 [1,4,9,0,6,0,7,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144101⟩, True.intro⟩, step144102⟩, True.intro⟩, step144103⟩, True.intro⟩, True.intro⟩, step144104⟩, True.intro⟩
  decide +kernel

theorem step144105 : Forces 13 101 11 [1,4,0,9,6,0,7,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step144106 : Forces 13 101 11 [1,4,10,9,6,0,7,0,3,8,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step144107 : Forces 13 101 11 [1,4,0,9,6,10,7,0,3,8,0,2] [] Required := by
  refine priced 10003 [(526,p 0xc98b50c5a4c948389418420a34518828c2),(527,p 0x64c5a862d254a41c4a0c2c518828c2),(2631,p 0x5ad6)] ?_
  decide +kernel

theorem step144108 : Forces 13 101 11 [1,4,0,9,6,0,7,10,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144109 : Forces 13 101 11 [1,4,0,9,6,0,7,0,3,8,10,2] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731439882c418820c2),(3,p 0x318c)] ?_
  decide +kernel

theorem step83250 : Forces 13 101 10 [1,4,0,9,6,0,7,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144106⟩, True.intro⟩, True.intro⟩, step144107⟩, True.intro⟩, step144108⟩, True.intro⟩, True.intro⟩, step144109⟩, True.intro⟩
  decide +kernel

theorem step144110 : Forces 13 101 11 [1,4,0,0,6,9,7,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144111 : Forces 13 101 11 [1,4,10,0,6,9,7,0,3,8,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step144112 : Forces 13 101 11 [1,4,0,10,6,9,7,0,3,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step144113 : Forces 13 101 11 [1,4,0,0,6,9,7,10,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step144114 : Forces 13 101 11 [1,4,0,0,6,9,7,0,3,8,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step83251 : Forces 13 101 10 [1,4,0,0,6,9,7,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144111⟩, step144112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144113⟩, True.intro⟩, True.intro⟩, step144114⟩, True.intro⟩
  decide +kernel

theorem step83252 : Forces 13 101 10 [1,4,0,0,6,0,7,9,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step83253 : Forces 13 101 10 [1,4,0,0,6,0,7,0,3,8,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step39955 : Forces 13 101 9 [1,4,0,0,6,0,7,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step83248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83249⟩, step83250⟩, True.intro⟩, step83251⟩, True.intro⟩, step83252⟩, True.intro⟩, True.intro⟩, step83253⟩, True.intro⟩
  decide +kernel

theorem step83254 : Forces 13 101 10 [1,4,0,0,6,0,7,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step222168 : Forces 13 101 12 [1,4,9,0,6,0,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step222169 : Forces 13 101 12 [1,4,9,11,6,0,7,0,3,0,8,2] [] Required := by
  refine priced 10002 [(682,p 0x1931492a520e4c83143988),(227,p 0x1931492a520e4473143188),(227,p 0x193149264a0e4473143188),(228,p 0xc98a493250722398a)] ?_
  decide +kernel

theorem step315444 : Forces 13 101 13 [1,4,9,0,6,11,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step315445 : Forces 13 101 13 [1,4,9,12,6,11,7,0,3,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step447868 : Forces 13 101 17 [1,4,9,0,6,11,7,12,3,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447869 : Forces 13 101 17 [1,4,9,16,6,11,7,12,3,0,8,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step447870 : Forces 13 101 17 [1,4,9,0,6,11,7,12,3,16,8,2] [] Required := by
  refine collision 4 7 9 11 24 ?_
  decide +kernel

theorem step440531 : Forces 13 101 16 [1,4,9,0,6,11,7,12,3,0,8,2] [] Required := by
  refine splitGap ?_ step447868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422898 : Forces 13 101 15 [1,4,9,0,6,11,7,12,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step440531
  decide +kernel

theorem step385567 : Forces 13 101 14 [1,4,9,0,6,11,7,12,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step422898
  decide +kernel

theorem step315446 : Forces 13 101 13 [1,4,9,0,6,11,7,12,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step385567
  decide +kernel

theorem step315447 : Forces 13 101 13 [1,4,9,0,6,11,7,0,3,12,8,2] [] Required := by
  refine priced 3 [(1,p 0x132107162106)] ?_
  decide +kernel

theorem step222170 : Forces 13 101 12 [1,4,9,0,6,11,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315446⟩, True.intro⟩, step315447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222171 : Forces 13 101 12 [1,4,9,0,6,0,7,11,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222172 : Forces 13 101 12 [1,4,9,0,6,0,7,0,3,11,8,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144115 : Forces 13 101 11 [1,4,9,0,6,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222169⟩, True.intro⟩, step222170⟩, True.intro⟩, step222171⟩, True.intro⟩, step222172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83255 : Forces 13 101 10 [1,4,9,0,6,0,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144115
  decide +kernel

theorem step222173 : Forces 13 101 12 [1,4,0,9,6,0,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222174 : Forces 13 101 12 [1,4,11,9,6,0,7,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step315448 : Forces 13 101 13 [1,4,0,9,6,11,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315449 : Forces 13 101 13 [1,4,12,9,6,11,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315450 : Forces 13 101 13 [1,4,0,9,6,11,7,12,3,0,8,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step315451 : Forces 13 101 13 [1,4,0,9,6,11,7,0,3,12,8,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step222175 : Forces 13 101 12 [1,4,0,9,6,11,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315450⟩, True.intro⟩, step315451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222176 : Forces 13 101 12 [1,4,0,9,6,0,7,11,3,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step315452 : Forces 13 101 13 [1,4,0,9,6,0,7,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315453 : Forces 13 101 13 [1,4,12,9,6,0,7,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step315454 : Forces 13 101 13 [1,4,0,9,6,12,7,0,3,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step315455 : Forces 13 101 13 [1,4,0,9,6,0,7,12,3,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step222177 : Forces 13 101 12 [1,4,0,9,6,0,7,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315453⟩, True.intro⟩, True.intro⟩, step315454⟩, True.intro⟩, step315455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144116 : Forces 13 101 11 [1,4,0,9,6,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222174⟩, True.intro⟩, True.intro⟩, step222175⟩, True.intro⟩, step222176⟩, True.intro⟩, step222177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83256 : Forces 13 101 10 [1,4,0,9,6,0,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144116
  decide +kernel

theorem step222178 : Forces 13 101 12 [1,4,0,0,6,9,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222179 : Forces 13 101 12 [1,4,11,0,6,9,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step315456 : Forces 13 101 13 [1,4,0,11,6,9,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315457 : Forces 13 101 13 [1,4,12,11,6,9,7,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315458 : Forces 13 101 13 [1,4,0,11,6,9,7,12,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step315459 : Forces 13 101 13 [1,4,0,11,6,9,7,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step222180 : Forces 13 101 12 [1,4,0,11,6,9,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315458⟩, True.intro⟩, step315459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315460 : Forces 13 101 13 [1,4,0,0,6,9,7,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step315461 : Forces 13 101 13 [1,4,12,0,6,9,7,11,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315462 : Forces 13 101 13 [1,4,0,12,6,9,7,11,3,0,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step315463 : Forces 13 101 13 [1,4,0,0,6,9,7,11,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step222181 : Forces 13 101 12 [1,4,0,0,6,9,7,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315461⟩, step315462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222182 : Forces 13 101 12 [1,4,0,0,6,9,7,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step144117 : Forces 13 101 11 [1,4,0,0,6,9,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222179⟩, step222180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222181⟩, True.intro⟩, step222182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83257 : Forces 13 101 10 [1,4,0,0,6,9,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144117
  decide +kernel

theorem step83258 : Forces 13 101 10 [1,4,0,0,6,0,7,9,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step222183 : Forces 13 101 12 [1,4,0,0,6,0,7,0,3,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step222184 : Forces 13 101 12 [1,4,11,0,6,0,7,0,3,9,8,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step222185 : Forces 13 101 12 [1,4,0,11,6,0,7,0,3,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step222186 : Forces 13 101 12 [1,4,0,0,6,11,7,0,3,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step222187 : Forces 13 101 12 [1,4,0,0,6,0,7,11,3,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step144118 : Forces 13 101 11 [1,4,0,0,6,0,7,0,3,9,8,2] [] Required := by
  refine splitGap ?_ step222183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222184⟩, step222185⟩, True.intro⟩, step222186⟩, True.intro⟩, step222187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83259 : Forces 13 101 10 [1,4,0,0,6,0,7,0,3,9,8,2] [] Required := by
  refine advance 10 12 ?_ step144118
  decide +kernel

theorem step39956 : Forces 13 101 9 [1,4,0,0,6,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83255⟩, step83256⟩, True.intro⟩, step83257⟩, True.intro⟩, step83258⟩, True.intro⟩, step83259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18008 : Forces 13 101 8 [1,4,0,0,6,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39951⟩, step39952⟩, True.intro⟩, step39953⟩, True.intro⟩, step39954⟩, True.intro⟩, step39955⟩, step39956⟩, True.intro⟩
  decide +kernel

theorem step18009 : Forces 13 101 8 [1,4,0,0,6,0,0,7,3,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2629231482a992628d34618830c2),(667,p 0xcb2629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step39957 : Forces 13 101 9 [1,4,0,0,6,0,0,0,3,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step39958 : Forces 13 101 9 [1,4,8,0,6,0,0,0,3,7,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d265554931478c41862083102),(885,p 0x64c5a862d25533c731458a41842082102),(208,p 0x19316a18b4954cf1cc5162106),(469,p 0x316b2279a318a),(313,p 0x1e318c)] ?_
  decide +kernel

theorem step39959 : Forces 13 101 9 [1,4,0,8,6,0,0,0,3,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d26554c7314398834518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step83260 : Forces 13 101 10 [1,4,0,0,6,8,0,0,3,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step83261 : Forces 13 101 10 [1,4,9,0,6,8,0,0,3,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step83262 : Forces 13 101 10 [1,4,0,9,6,8,0,0,3,7,0,2] [] Required := by
  refine priced 10002 [(588,p 0x3262d4316932a94730939439c834618830c2),(294,p 0x19316a18b49544739839ca24318818c2),(589,p 0x19316a18b4933c739839ca1c318818c2)] ?_
  decide +kernel

theorem step222188 : Forces 13 101 12 [1,4,0,0,6,8,9,0,3,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step315464 : Forces 13 101 13 [1,4,11,0,6,8,9,0,3,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step315465 : Forces 13 101 13 [1,4,11,12,6,8,9,0,3,7,0,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step315466 : Forces 13 101 13 [1,4,11,0,6,8,9,12,3,7,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315467 : Forces 13 101 13 [1,4,11,0,6,8,9,0,3,7,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step222189 : Forces 13 101 12 [1,4,11,0,6,8,9,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step315464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315466⟩, True.intro⟩, True.intro⟩, step315467⟩, True.intro⟩
  decide +kernel

theorem step222190 : Forces 13 101 12 [1,4,0,11,6,8,9,0,3,7,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step222191 : Forces 13 101 12 [1,4,0,0,6,8,9,11,3,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step222192 : Forces 13 101 12 [1,4,0,0,6,8,9,0,3,7,11,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step144119 : Forces 13 101 11 [1,4,0,0,6,8,9,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step222188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222189⟩, step222190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222191⟩, True.intro⟩, True.intro⟩, step222192⟩, True.intro⟩
  decide +kernel

theorem step83263 : Forces 13 101 10 [1,4,0,0,6,8,9,0,3,7,0,2] [] Required := by
  refine advance 8 10 ?_ step144119
  decide +kernel

theorem step83264 : Forces 13 101 10 [1,4,0,0,6,8,0,9,3,7,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step83265 : Forces 13 101 10 [1,4,0,0,6,8,0,0,3,7,9,2] [] Required := by
  refine priced 9999 [(476,p 0x55320e60e728d1c318818c2),(1429,p 0x54f1ce60e728d1c318818c2),(1428,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step39960 : Forces 13 101 9 [1,4,0,0,6,8,0,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step83260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83261⟩, step83262⟩, True.intro⟩, True.intro⟩, step83263⟩, step83264⟩, True.intro⟩, True.intro⟩, step83265⟩, True.intro⟩
  decide +kernel

theorem step83266 : Forces 13 101 10 [1,4,0,0,6,0,8,0,3,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83267 : Forces 13 101 10 [1,4,9,0,6,0,8,0,3,7,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e44731468a41842082102),(417,p 0x3262d431692a4a0e3c731468a41842082102),(417,p 0xc98b50c5a4a92838f1cc5162106),(1250,p 0x318c)] ?_
  decide +kernel

theorem step83268 : Forces 13 101 10 [1,4,0,9,6,0,8,0,3,7,0,2] [] Required := by
  refine priced 50 [(4,p 0x3262d4316932520e4c731439882c518828c2),(2,p 0x3262d431692a4a0e3c731439882c418820c2),(3,p 0xc5ac318c)] ?_
  decide +kernel

theorem step222193 : Forces 13 101 12 [1,4,0,0,6,9,8,0,3,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step222194 : Forces 13 101 12 [1,4,11,0,6,9,8,0,3,7,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step222195 : Forces 13 101 12 [1,4,0,11,6,9,8,0,3,7,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step222196 : Forces 13 101 12 [1,4,0,0,6,9,8,11,3,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step222197 : Forces 13 101 12 [1,4,0,0,6,9,8,0,3,7,11,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step144120 : Forces 13 101 11 [1,4,0,0,6,9,8,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step222193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222194⟩, step222195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222196⟩, True.intro⟩, True.intro⟩, step222197⟩, True.intro⟩
  decide +kernel

theorem step83269 : Forces 13 101 10 [1,4,0,0,6,9,8,0,3,7,0,2] [] Required := by
  refine advance 8 10 ?_ step144120
  decide +kernel

theorem step83270 : Forces 13 101 10 [1,4,0,0,6,0,8,9,3,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step83271 : Forces 13 101 10 [1,4,0,0,6,0,8,0,3,7,9,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step39961 : Forces 13 101 9 [1,4,0,0,6,0,8,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step83266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83267⟩, step83268⟩, True.intro⟩, step83269⟩, True.intro⟩, step83270⟩, True.intro⟩, True.intro⟩, step83271⟩, True.intro⟩
  decide +kernel

theorem step39962 : Forces 13 101 9 [1,4,0,0,6,0,0,8,3,7,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d231682e990628f2c518828c2),(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0x64c5a862d231682a88e628d2c418820c2),(1,p 0x64c5a862d231682688e628d2c418820c2)] ?_
  decide +kernel

theorem step39963 : Forces 13 101 9 [1,4,0,0,6,0,0,0,3,7,8,2] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step18010 : Forces 13 101 8 [1,4,0,0,6,0,0,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step39957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39958⟩, step39959⟩, True.intro⟩, step39960⟩, step39961⟩, step39962⟩, True.intro⟩, True.intro⟩, step39963⟩, True.intro⟩
  decide +kernel

end Pure13L101
