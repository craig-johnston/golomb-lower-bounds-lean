import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23831 : Forces 13 101 9 [1,2,0,0,7,0,5,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step23832 : Forces 13 101 9 [1,2,8,0,7,0,5,0,0,6,0,4] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step23833 : Forces 13 101 9 [1,2,0,8,7,0,5,0,0,6,0,4] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e4c831439882c518828c2),(555,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53250 : Forces 13 101 10 [1,2,0,0,7,8,5,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step53251 : Forces 13 101 10 [1,2,9,0,7,8,5,0,0,6,0,4] [] Required := by
  refine priced 5000 [(330,p 0x3262d4655290712830841478a41852082902),(236,p 0xc98b5154c841c58841842082102),(283,p 0xc98b5154c841c2108),(236,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step53252 : Forces 13 101 10 [1,2,0,9,7,8,5,0,0,6,0,4] [] Required := by
  refine priced 9996 [(95,p 0x3262d4659310718830a4144a083c718838c2),(381,p 0x3262d46592d0714830941442083c718838c2),(476,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step53253 : Forces 13 101 10 [1,2,0,0,7,8,5,9,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53254 : Forces 13 101 10 [1,2,0,0,7,8,5,0,9,6,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step53255 : Forces 13 101 10 [1,2,0,0,7,8,5,0,0,6,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23834 : Forces 13 101 9 [1,2,0,0,7,8,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step53250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53251⟩, step53252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53253⟩, step53254⟩, True.intro⟩, step53255⟩, True.intro⟩
  decide +kernel

theorem step53256 : Forces 13 101 10 [1,2,0,0,7,0,5,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53257 : Forces 13 101 10 [1,2,9,0,7,0,5,8,0,6,0,4] [] Required := by
  refine priced 10000 [(1017,p 0x3262d464a4a0524e44831468a41852082902),(339,p 0x19316a2a4a503c63142108),(508,p 0x64b5a84a523c63142108),(339,p 0xc96b5094a4318c)] ?_
  decide +kernel

theorem step53258 : Forces 13 101 10 [1,2,0,9,7,0,5,8,0,6,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53259 : Forces 13 101 10 [1,2,0,0,7,9,5,8,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53260 : Forces 13 101 10 [1,2,0,0,7,0,5,8,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step53261 : Forces 13 101 10 [1,2,0,0,7,0,5,8,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23835 : Forces 13 101 9 [1,2,0,0,7,0,5,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step53256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53257⟩, step53258⟩, True.intro⟩, step53259⟩, True.intro⟩, True.intro⟩, step53260⟩, True.intro⟩, step53261⟩, True.intro⟩
  decide +kernel

theorem step53262 : Forces 13 101 10 [1,2,0,0,7,0,5,0,8,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53263 : Forces 13 101 10 [1,2,9,0,7,0,5,0,8,6,0,4] [] Required := by
  refine priced 10003 [(233,p 0x3262d431692a520e4c831478a41852082902),(387,p 0x3262d431692a4a0e44731468a41852082902),(698,p 0x3262d431692a4a0e44731458841842082102),(698,p 0x192d6a22420e3c63142108)] ?_
  decide +kernel

theorem step53264 : Forces 13 101 10 [1,2,0,9,7,0,5,0,8,6,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53265 : Forces 13 101 10 [1,2,0,0,7,9,5,0,8,6,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step53266 : Forces 13 101 10 [1,2,0,0,7,0,5,9,8,6,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step104271 : Forces 13 101 11 [1,2,0,0,7,0,5,0,8,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step104272 : Forces 13 101 11 [1,2,10,0,7,0,5,0,8,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step169739 : Forces 13 101 12 [1,2,0,10,7,0,5,0,8,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169740 : Forces 13 101 12 [1,2,11,10,7,0,5,0,8,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step169741 : Forces 13 101 12 [1,2,0,10,7,11,5,0,8,6,9,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step169742 : Forces 13 101 12 [1,2,0,10,7,0,5,11,8,6,9,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step104273 : Forces 13 101 11 [1,2,0,10,7,0,5,0,8,6,9,4] [] Required := by
  refine splitGap ?_ step169739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169740⟩, True.intro⟩, True.intro⟩, step169741⟩, True.intro⟩, step169742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104274 : Forces 13 101 11 [1,2,0,0,7,10,5,0,8,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step104275 : Forces 13 101 11 [1,2,0,0,7,0,5,10,8,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step53267 : Forces 13 101 10 [1,2,0,0,7,0,5,0,8,6,9,4] [] Required := by
  refine splitGap ?_ step104271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104272⟩, step104273⟩, True.intro⟩, step104274⟩, True.intro⟩, step104275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23836 : Forces 13 101 9 [1,2,0,0,7,0,5,0,8,6,0,4] [] Required := by
  refine splitGap ?_ step53262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53263⟩, step53264⟩, True.intro⟩, step53265⟩, True.intro⟩, step53266⟩, True.intro⟩, True.intro⟩, step53267⟩, True.intro⟩
  decide +kernel

theorem step53268 : Forces 13 101 10 [1,2,0,0,7,0,5,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53269 : Forces 13 101 10 [1,2,9,0,7,0,5,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104276 : Forces 13 101 11 [1,2,0,9,7,0,5,0,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104277 : Forces 13 101 11 [1,2,10,9,7,0,5,0,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step169743 : Forces 13 101 12 [1,2,0,9,7,10,5,0,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step169744 : Forces 13 101 12 [1,2,11,9,7,10,5,0,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169745 : Forces 13 101 12 [1,2,0,9,7,10,5,11,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step169746 : Forces 13 101 12 [1,2,0,9,7,10,5,0,11,6,8,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step104278 : Forces 13 101 11 [1,2,0,9,7,10,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step169743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169745⟩, step169746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169747 : Forces 13 101 12 [1,2,0,9,7,0,5,10,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169748 : Forces 13 101 12 [1,2,11,9,7,0,5,10,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169749 : Forces 13 101 12 [1,2,0,9,7,11,5,10,0,6,8,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step169750 : Forces 13 101 12 [1,2,0,9,7,0,5,10,11,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step104279 : Forces 13 101 11 [1,2,0,9,7,0,5,10,0,6,8,4] [] Required := by
  refine splitGap ?_ step169747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169748⟩, True.intro⟩, True.intro⟩, step169749⟩, True.intro⟩, True.intro⟩, step169750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104280 : Forces 13 101 11 [1,2,0,9,7,0,5,0,10,6,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step53270 : Forces 13 101 10 [1,2,0,9,7,0,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step104276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104277⟩, True.intro⟩, True.intro⟩, step104278⟩, True.intro⟩, step104279⟩, step104280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53271 : Forces 13 101 10 [1,2,0,0,7,9,5,0,0,6,8,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step53272 : Forces 13 101 10 [1,2,0,0,7,0,5,9,0,6,8,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step104281 : Forces 13 101 11 [1,2,0,0,7,0,5,0,9,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step104282 : Forces 13 101 11 [1,2,10,0,7,0,5,0,9,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step169751 : Forces 13 101 12 [1,2,0,10,7,0,5,0,9,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169752 : Forces 13 101 12 [1,2,11,10,7,0,5,0,9,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169753 : Forces 13 101 12 [1,2,0,10,7,11,5,0,9,6,8,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step169754 : Forces 13 101 12 [1,2,0,10,7,0,5,11,9,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step104283 : Forces 13 101 11 [1,2,0,10,7,0,5,0,9,6,8,4] [] Required := by
  refine splitGap ?_ step169751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169752⟩, True.intro⟩, True.intro⟩, step169753⟩, True.intro⟩, step169754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104284 : Forces 13 101 11 [1,2,0,0,7,10,5,0,9,6,8,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step104285 : Forces 13 101 11 [1,2,0,0,7,0,5,10,9,6,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step53273 : Forces 13 101 10 [1,2,0,0,7,0,5,0,9,6,8,4] [] Required := by
  refine splitGap ?_ step104281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104282⟩, step104283⟩, True.intro⟩, step104284⟩, True.intro⟩, step104285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23837 : Forces 13 101 9 [1,2,0,0,7,0,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step53268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53269⟩, step53270⟩, True.intro⟩, step53271⟩, True.intro⟩, step53272⟩, step53273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10872 : Forces 13 101 8 [1,2,0,0,7,0,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step23831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23832⟩, step23833⟩, True.intro⟩, step23834⟩, True.intro⟩, step23835⟩, step23836⟩, True.intro⟩, step23837⟩, True.intro⟩
  decide +kernel

theorem step23838 : Forces 13 101 9 [1,2,0,0,0,7,5,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step23839 : Forces 13 101 9 [1,2,8,0,0,7,5,0,0,6,0,4] [] Required := by
  refine priced 10001 [(275,p 0x64c5a8cae520e29062278e41862083102),(92,p 0x64c5a8caa4a0e21061e68841842082102),(321,p 0x64c5a8caa4a0e21061e58841842082102),(92,p 0x64c5a8ca64a0e21061e58841842082102),(504,p 0x64c5a8aa6420e21061e58841842082102),(1010,p 0x325ad455121071a2108)] ?_
  decide +kernel

theorem step53274 : Forces 13 101 10 [1,2,0,8,0,7,5,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step53275 : Forces 13 101 10 [1,2,9,8,0,7,5,0,0,6,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step53276 : Forces 13 101 10 [1,2,0,8,9,7,5,0,0,6,0,4] [] Required := by
  refine priced 9996 [(95,p 0x3262d4659310718830a4144a083c718838c2),(381,p 0x3262d46592d0714830941442083c718838c2),(476,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step104286 : Forces 13 101 11 [1,2,0,8,0,7,5,9,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104287 : Forces 13 101 11 [1,2,10,8,0,7,5,9,0,6,0,4] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step104288 : Forces 13 101 11 [1,2,0,8,10,7,5,9,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104289 : Forces 13 101 11 [1,2,0,8,0,7,5,9,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step104290 : Forces 13 101 11 [1,2,0,8,0,7,5,9,0,6,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step53277 : Forces 13 101 10 [1,2,0,8,0,7,5,9,0,6,0,4] [] Required := by
  refine splitGap ?_ step104286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104287⟩, True.intro⟩, step104288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104289⟩, True.intro⟩, step104290⟩, True.intro⟩
  decide +kernel

theorem step53278 : Forces 13 101 10 [1,2,0,8,0,7,5,0,9,6,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step104291 : Forces 13 101 11 [1,2,0,8,0,7,5,0,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step104292 : Forces 13 101 11 [1,2,10,8,0,7,5,0,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step169755 : Forces 13 101 12 [1,2,0,8,10,7,5,0,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step169756 : Forces 13 101 12 [1,2,11,8,10,7,5,0,0,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step404665 : Forces 13 101 15 [1,2,0,8,10,7,5,11,0,6,9,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404666 : Forces 13 101 15 [1,2,14,8,10,7,5,11,0,6,9,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step404667 : Forces 13 101 15 [1,2,0,8,10,7,5,11,14,6,9,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step350627 : Forces 13 101 14 [1,2,0,8,10,7,5,11,0,6,9,4] [] Required := by
  refine splitGap ?_ step404665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257446 : Forces 13 101 13 [1,2,0,8,10,7,5,11,0,6,9,4] [] Required := by
  refine advance 10 12 ?_ step350627
  decide +kernel

theorem step169757 : Forces 13 101 12 [1,2,0,8,10,7,5,11,0,6,9,4] [] Required := by
  refine advance 5 7 ?_ step257446
  decide +kernel

theorem step169758 : Forces 13 101 12 [1,2,0,8,10,7,5,0,11,6,9,4] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step104293 : Forces 13 101 11 [1,2,0,8,10,7,5,0,0,6,9,4] [] Required := by
  refine splitGap ?_ step169755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169757⟩, step169758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104294 : Forces 13 101 11 [1,2,0,8,0,7,5,10,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step104295 : Forces 13 101 11 [1,2,0,8,0,7,5,0,10,6,9,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53279 : Forces 13 101 10 [1,2,0,8,0,7,5,0,0,6,9,4] [] Required := by
  refine splitGap ?_ step104291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104292⟩, True.intro⟩, step104293⟩, True.intro⟩, True.intro⟩, step104294⟩, step104295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23840 : Forces 13 101 9 [1,2,0,8,0,7,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step53274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53275⟩, True.intro⟩, step53276⟩, True.intro⟩, True.intro⟩, step53277⟩, step53278⟩, True.intro⟩, step53279⟩, True.intro⟩
  decide +kernel

theorem step23841 : Forces 13 101 9 [1,2,0,0,8,7,5,0,0,6,0,4] [] Required := by
  refine priced 9999 [(333,p 0x64c5a8cb2620e2d061482913c718838c2),(334,p 0x3262d4655250710830f24418820c2),(1000,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step53280 : Forces 13 101 10 [1,2,0,0,0,7,5,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53281 : Forces 13 101 10 [1,2,9,0,0,7,5,8,0,6,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step104296 : Forces 13 101 11 [1,2,0,9,0,7,5,8,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104297 : Forces 13 101 11 [1,2,10,9,0,7,5,8,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104298 : Forces 13 101 11 [1,2,0,9,10,7,5,8,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104299 : Forces 13 101 11 [1,2,0,9,0,7,5,8,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step104300 : Forces 13 101 11 [1,2,0,9,0,7,5,8,0,6,10,4] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step53282 : Forces 13 101 10 [1,2,0,9,0,7,5,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step104296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104297⟩, True.intro⟩, step104298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104299⟩, True.intro⟩, step104300⟩, True.intro⟩
  decide +kernel

theorem step53283 : Forces 13 101 10 [1,2,0,0,9,7,5,8,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53284 : Forces 13 101 10 [1,2,0,0,0,7,5,8,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step53285 : Forces 13 101 10 [1,2,0,0,0,7,5,8,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23842 : Forces 13 101 9 [1,2,0,0,0,7,5,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step53280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53281⟩, step53282⟩, step53283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53284⟩, True.intro⟩, step53285⟩, True.intro⟩
  decide +kernel

theorem step53286 : Forces 13 101 10 [1,2,0,0,0,7,5,0,8,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step53287 : Forces 13 101 10 [1,2,9,0,0,7,5,0,8,6,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step53288 : Forces 13 101 10 [1,2,0,9,0,7,5,0,8,6,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step104301 : Forces 13 101 11 [1,2,0,0,9,7,5,0,8,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step104302 : Forces 13 101 11 [1,2,10,0,9,7,5,0,8,6,0,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step104303 : Forces 13 101 11 [1,2,0,10,9,7,5,0,8,6,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104304 : Forces 13 101 11 [1,2,0,0,9,7,5,10,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step104305 : Forces 13 101 11 [1,2,0,0,9,7,5,0,8,6,10,4] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step53289 : Forces 13 101 10 [1,2,0,0,9,7,5,0,8,6,0,4] [] Required := by
  refine splitGap ?_ step104301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104302⟩, step104303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104304⟩, True.intro⟩, True.intro⟩, step104305⟩, True.intro⟩
  decide +kernel

theorem step53290 : Forces 13 101 10 [1,2,0,0,0,7,5,9,8,6,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step53291 : Forces 13 101 10 [1,2,0,0,0,7,5,0,8,6,9,4] [] Required := by
  refine priced 10000 [(1333,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cd1c318818c2)] ?_
  decide +kernel

theorem step23843 : Forces 13 101 9 [1,2,0,0,0,7,5,0,8,6,0,4] [] Required := by
  refine splitGap ?_ step53286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53287⟩, step53288⟩, step53289⟩, True.intro⟩, True.intro⟩, step53290⟩, True.intro⟩, True.intro⟩, step53291⟩, True.intro⟩
  decide +kernel

theorem step23844 : Forces 13 101 9 [1,2,0,0,0,7,5,0,0,6,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step10873 : Forces 13 101 8 [1,2,0,0,0,7,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step23838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23839⟩, step23840⟩, step23841⟩, True.intro⟩, True.intro⟩, step23842⟩, step23843⟩, True.intro⟩, step23844⟩, True.intro⟩
  decide +kernel

theorem step23845 : Forces 13 101 9 [1,2,0,0,0,0,5,7,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step23846 : Forces 13 101 9 [1,2,8,0,0,0,5,7,0,6,0,4] [] Required := by
  refine priced 10000 [(345,p 0x64c5a8b94940a49c89e68a41852082902),(689,p 0x64c5a8b94940a49c89e58841842082102),(345,p 0x64c5a8b94940949c89e58841842082102),(345,p 0xc98b50a4a479a58841842082102),(1724,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step53292 : Forces 13 101 10 [1,2,0,8,0,0,5,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53293 : Forces 13 101 10 [1,2,9,8,0,0,5,7,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step53294 : Forces 13 101 10 [1,2,0,8,9,0,5,7,0,6,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step104306 : Forces 13 101 11 [1,2,0,8,0,9,5,7,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104307 : Forces 13 101 11 [1,2,10,8,0,9,5,7,0,6,0,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step104308 : Forces 13 101 11 [1,2,0,8,10,9,5,7,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104309 : Forces 13 101 11 [1,2,0,8,0,9,5,7,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step104310 : Forces 13 101 11 [1,2,0,8,0,9,5,7,0,6,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step53295 : Forces 13 101 10 [1,2,0,8,0,9,5,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step104306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104307⟩, True.intro⟩, step104308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104309⟩, True.intro⟩, step104310⟩, True.intro⟩
  decide +kernel

theorem step53296 : Forces 13 101 10 [1,2,0,8,0,0,5,7,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step104311 : Forces 13 101 11 [1,2,0,8,0,0,5,7,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104312 : Forces 13 101 11 [1,2,10,8,0,0,5,7,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step169759 : Forces 13 101 12 [1,2,0,8,10,0,5,7,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169760 : Forces 13 101 12 [1,2,11,8,10,0,5,7,0,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step404668 : Forces 13 101 15 [1,2,0,8,10,11,5,7,0,6,9,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404669 : Forces 13 101 15 [1,2,14,8,10,11,5,7,0,6,9,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step404670 : Forces 13 101 15 [1,2,0,8,10,11,5,7,14,6,9,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step350628 : Forces 13 101 14 [1,2,0,8,10,11,5,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step404668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257447 : Forces 13 101 13 [1,2,0,8,10,11,5,7,0,6,9,4] [] Required := by
  refine advance 10 12 ?_ step350628
  decide +kernel

theorem step169761 : Forces 13 101 12 [1,2,0,8,10,11,5,7,0,6,9,4] [] Required := by
  refine advance 6 8 ?_ step257447
  decide +kernel

theorem step169762 : Forces 13 101 12 [1,2,0,8,10,0,5,7,11,6,9,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step104313 : Forces 13 101 11 [1,2,0,8,10,0,5,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step169759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169760⟩, True.intro⟩, True.intro⟩, step169761⟩, True.intro⟩, True.intro⟩, step169762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104314 : Forces 13 101 11 [1,2,0,8,0,10,5,7,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step104315 : Forces 13 101 11 [1,2,0,8,0,0,5,7,10,6,9,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step53297 : Forces 13 101 10 [1,2,0,8,0,0,5,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step104311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104312⟩, True.intro⟩, step104313⟩, step104314⟩, True.intro⟩, True.intro⟩, step104315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23847 : Forces 13 101 9 [1,2,0,8,0,0,5,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step53292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53293⟩, True.intro⟩, step53294⟩, step53295⟩, True.intro⟩, True.intro⟩, step53296⟩, True.intro⟩, step53297⟩, True.intro⟩
  decide +kernel

theorem step53298 : Forces 13 101 10 [1,2,0,0,8,0,5,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53299 : Forces 13 101 10 [1,2,9,0,8,0,5,7,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step53300 : Forces 13 101 10 [1,2,0,9,8,0,5,7,0,6,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53301 : Forces 13 101 10 [1,2,0,0,8,9,5,7,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53302 : Forces 13 101 10 [1,2,0,0,8,0,5,7,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step104316 : Forces 13 101 11 [1,2,0,0,8,0,5,7,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104317 : Forces 13 101 11 [1,2,10,0,8,0,5,7,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step169763 : Forces 13 101 12 [1,2,0,10,8,0,5,7,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169764 : Forces 13 101 12 [1,2,11,10,8,0,5,7,0,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step169765 : Forces 13 101 12 [1,2,0,10,8,11,5,7,0,6,9,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step169766 : Forces 13 101 12 [1,2,0,10,8,0,5,7,11,6,9,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step104318 : Forces 13 101 11 [1,2,0,10,8,0,5,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step169763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169764⟩, True.intro⟩, True.intro⟩, step169765⟩, True.intro⟩, True.intro⟩, step169766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104319 : Forces 13 101 11 [1,2,0,0,8,10,5,7,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step104320 : Forces 13 101 11 [1,2,0,0,8,0,5,7,10,6,9,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step53303 : Forces 13 101 10 [1,2,0,0,8,0,5,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step104316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104317⟩, step104318⟩, True.intro⟩, step104319⟩, True.intro⟩, True.intro⟩, step104320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23848 : Forces 13 101 9 [1,2,0,0,8,0,5,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step53298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53299⟩, step53300⟩, True.intro⟩, step53301⟩, True.intro⟩, True.intro⟩, step53302⟩, True.intro⟩, step53303⟩, True.intro⟩
  decide +kernel

theorem step53304 : Forces 13 101 10 [1,2,0,0,0,8,5,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53305 : Forces 13 101 10 [1,2,9,0,0,8,5,7,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step104321 : Forces 13 101 11 [1,2,0,9,0,8,5,7,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104322 : Forces 13 101 11 [1,2,10,9,0,8,5,7,0,6,0,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step104323 : Forces 13 101 11 [1,2,0,9,10,8,5,7,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104324 : Forces 13 101 11 [1,2,0,9,0,8,5,7,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step104325 : Forces 13 101 11 [1,2,0,9,0,8,5,7,0,6,10,4] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step53306 : Forces 13 101 10 [1,2,0,9,0,8,5,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step104321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104322⟩, True.intro⟩, step104323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104324⟩, True.intro⟩, step104325⟩, True.intro⟩
  decide +kernel

theorem step53307 : Forces 13 101 10 [1,2,0,0,9,8,5,7,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53308 : Forces 13 101 10 [1,2,0,0,0,8,5,7,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step53309 : Forces 13 101 10 [1,2,0,0,0,8,5,7,0,6,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23849 : Forces 13 101 9 [1,2,0,0,0,8,5,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step53304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53305⟩, step53306⟩, step53307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53308⟩, True.intro⟩, step53309⟩, True.intro⟩
  decide +kernel

theorem step23850 : Forces 13 101 9 [1,2,0,0,0,0,5,7,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step23851 : Forces 13 101 9 [1,2,0,0,0,0,5,7,0,6,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step10874 : Forces 13 101 8 [1,2,0,0,0,0,5,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step23845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23846⟩, step23847⟩, step23848⟩, step23849⟩, True.intro⟩, True.intro⟩, step23850⟩, True.intro⟩, step23851⟩, True.intro⟩
  decide +kernel

theorem step23852 : Forces 13 101 9 [1,2,0,0,0,0,5,0,7,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step23853 : Forces 13 101 9 [1,2,8,0,0,0,5,0,7,6,0,4] [] Required := by
  refine priced 10003 [(244,p 0x64c5a862d254a41c99e68a41852082902),(488,p 0x64c5a862d254a41c89e68a41852082902),(244,p 0x64c5a862d254a41c89e58841842082102),(975,p 0x325ad44c841c79a2108),(1220,p 0xb5ac6962108)] ?_
  decide +kernel

theorem step23854 : Forces 13 101 9 [1,2,0,8,0,0,5,0,7,6,0,4] [] Required := by
  refine priced 9997 [(56,p 0x64c5a862d264b41c9a239482c518828c2),(57,p 0x64c5a862d264b41c99e39482c518828c2),(395,p 0x64c5a862d254a41c89e39482c518828c2),(509,p 0x64c5a862d254a41c89e394824418820c2),(339,p 0x64c5a862d254941c89e394824418820c2),(56,p 0x64c5a862d254941c89e314824418820c2)] ?_
  decide +kernel

theorem step53310 : Forces 13 101 10 [1,2,0,0,8,0,5,0,7,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53311 : Forces 13 101 10 [1,2,9,0,8,0,5,0,7,6,0,4] [] Required := by
  refine priced 10003 [(233,p 0x3262d431692a520e4c831478a41852082902),(387,p 0x3262d431692a4a0e44731468a41852082902),(698,p 0x3262d431692a4a0e44731458841842082102),(698,p 0x192d6a22420e3c63142108)] ?_
  decide +kernel

theorem step53312 : Forces 13 101 10 [1,2,0,9,8,0,5,0,7,6,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step104326 : Forces 13 101 11 [1,2,0,0,8,9,5,0,7,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step104327 : Forces 13 101 11 [1,2,10,0,8,9,5,0,7,6,0,4] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step104328 : Forces 13 101 11 [1,2,0,10,8,9,5,0,7,6,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104329 : Forces 13 101 11 [1,2,0,0,8,9,5,10,7,6,0,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step104330 : Forces 13 101 11 [1,2,0,0,8,9,5,0,7,6,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step53313 : Forces 13 101 10 [1,2,0,0,8,9,5,0,7,6,0,4] [] Required := by
  refine splitGap ?_ step104326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104327⟩, step104328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104329⟩, True.intro⟩, True.intro⟩, step104330⟩, True.intro⟩
  decide +kernel

theorem step53314 : Forces 13 101 10 [1,2,0,0,8,0,5,9,7,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step53315 : Forces 13 101 10 [1,2,0,0,8,0,5,0,7,6,9,4] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step23855 : Forces 13 101 9 [1,2,0,0,8,0,5,0,7,6,0,4] [] Required := by
  refine splitGap ?_ step53310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53311⟩, step53312⟩, True.intro⟩, step53313⟩, True.intro⟩, step53314⟩, True.intro⟩, True.intro⟩, step53315⟩, True.intro⟩
  decide +kernel

theorem step23856 : Forces 13 101 9 [1,2,0,0,0,8,5,0,7,6,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step23857 : Forces 13 101 9 [1,2,0,0,0,0,5,8,7,6,0,4] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step23858 : Forces 13 101 9 [1,2,0,0,0,0,5,0,7,6,8,4] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10875 : Forces 13 101 8 [1,2,0,0,0,0,5,0,7,6,0,4] [] Required := by
  refine splitGap ?_ step23852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23853⟩, step23854⟩, step23855⟩, step23856⟩, True.intro⟩, step23857⟩, True.intro⟩, True.intro⟩, step23858⟩, True.intro⟩
  decide +kernel

end Pure13L101
