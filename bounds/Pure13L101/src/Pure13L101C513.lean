import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13436 : Forces 13 101 8 [1,5,0,0,0,0,4,0,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13437 : Forces 13 101 8 [1,5,7,0,0,0,4,0,0,2,0,3] [] Required := by
  refine priced 9998 [(213,p 0xc98b51954a41c9a278a41852082902),(425,p 0xc98b51954a41c8a268a41852082902),(319,p 0xc98b51954a41c8a258a41842082102),(1064,p 0x3262d455121071e6922106)] ?_
  decide +kernel

theorem step29307 : Forces 13 101 9 [1,5,0,7,0,0,4,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step29308 : Forces 13 101 9 [1,5,8,7,0,0,4,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step29309 : Forces 13 101 9 [1,5,0,7,8,0,4,0,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8cae520e44831439882c518828c2),(527,p 0x64c5a8caa520e44831439882c518828c2),(526,p 0x64c5a8aa2420e3c631418c6)] ?_
  decide +kernel

theorem step62328 : Forces 13 101 10 [1,5,0,7,0,8,4,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step62329 : Forces 13 101 10 [1,5,9,7,0,8,4,0,0,2,0,3] [] Required := by
  refine priced 10000 [(312,p 0x3262d465529071483111ca40c51852882942),(938,p 0x64c5a8ca64a0e21061e3148),(625,p 0x64c5a8aa2420e21061a2948)] ?_
  decide +kernel

theorem step62330 : Forces 13 101 10 [1,5,0,7,9,8,4,0,0,2,0,3] [] Required := by
  refine priced 10002 [(244,p 0x3262d4659310716830a41442083c718838c2),(732,p 0xc98b51954841c420c24418820c2),(609,p 0xc98b51544841c420c1c318818c2),(122,p 0x3262d454842018c6)] ?_
  decide +kernel

theorem step115097 : Forces 13 101 11 [1,5,0,7,0,8,4,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115098 : Forces 13 101 11 [1,5,10,7,0,8,4,9,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8c98940a49c88e520528c2944),(588,p 0xc98b51729281e3148),(589,p 0x3262d429291a2948)] ?_
  decide +kernel

theorem step115099 : Forces 13 101 11 [1,5,0,7,10,8,4,9,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(2,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step115100 : Forces 13 101 11 [1,5,0,7,0,8,4,9,10,2,0,3] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step115101 : Forces 13 101 11 [1,5,0,7,0,8,4,9,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step62331 : Forces 13 101 10 [1,5,0,7,0,8,4,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step115097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115098⟩, True.intro⟩, step115099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115100⟩, True.intro⟩, step115101⟩, True.intro⟩
  decide +kernel

theorem step62332 : Forces 13 101 10 [1,5,0,7,0,8,4,0,9,2,0,3] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e21061e39482c418820c2)] ?_
  decide +kernel

theorem step62333 : Forces 13 101 10 [1,5,0,7,0,8,4,0,0,2,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step29310 : Forces 13 101 9 [1,5,0,7,0,8,4,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step62328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62329⟩, True.intro⟩, step62330⟩, True.intro⟩, True.intro⟩, step62331⟩, step62332⟩, True.intro⟩, step62333⟩, True.intro⟩
  decide +kernel

theorem step62334 : Forces 13 101 10 [1,5,0,7,0,0,4,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62335 : Forces 13 101 10 [1,5,9,7,0,0,4,8,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x3262d454a4a089a2948)] ?_
  decide +kernel

theorem step62336 : Forces 13 101 10 [1,5,0,7,9,0,4,8,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step115102 : Forces 13 101 11 [1,5,0,7,0,9,4,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115103 : Forces 13 101 11 [1,5,10,7,0,9,4,8,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8c98940a49c88e520528c2944),(588,p 0xc98b51729281e3148),(589,p 0x3262d429291a2948)] ?_
  decide +kernel

theorem step115104 : Forces 13 101 11 [1,5,0,7,10,9,4,8,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(2,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step115105 : Forces 13 101 11 [1,5,0,7,0,9,4,8,10,2,0,3] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step115106 : Forces 13 101 11 [1,5,0,7,0,9,4,8,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step62337 : Forces 13 101 10 [1,5,0,7,0,9,4,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step115102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115103⟩, True.intro⟩, step115104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115105⟩, True.intro⟩, step115106⟩, True.intro⟩
  decide +kernel

theorem step62338 : Forces 13 101 10 [1,5,0,7,0,0,4,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step62339 : Forces 13 101 10 [1,5,0,7,0,0,4,8,0,2,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step29311 : Forces 13 101 9 [1,5,0,7,0,0,4,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62335⟩, True.intro⟩, step62336⟩, step62337⟩, True.intro⟩, True.intro⟩, step62338⟩, True.intro⟩, step62339⟩, True.intro⟩
  decide +kernel

theorem step29312 : Forces 13 101 9 [1,5,0,7,0,0,4,0,8,2,0,3] [] Required := by
  refine priced 10000 [(244,p 0x64c5a862d264a41c89e39482c418820c2),(976,p 0x64c5a862d254a41c89e39482c418820c2),(243,p 0x64c5a862d254841c79e314824418820c2),(244,p 0x192d6a1a294a)] ?_
  decide +kernel

theorem step62340 : Forces 13 101 10 [1,5,0,7,0,0,4,0,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step62341 : Forces 13 101 10 [1,5,9,7,0,0,4,0,0,2,8,3] [] Required := by
  refine priced 10001 [(833,p 0x3299283913c62902946),(834,p 0x194c841c79a2948),(833,p 0x1344841c79a2948)] ?_
  decide +kernel

theorem step270630 : Forces 13 101 13 [1,5,0,7,9,0,4,0,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step270631 : Forces 13 101 13 [1,5,12,7,9,0,4,0,0,2,8,3] [] Required := by
  refine priced 20 [(2,p 0xcae520e4483143988),(1,p 0x55121071e398a)] ?_
  decide +kernel

theorem step270632 : Forces 13 101 13 [1,5,0,7,9,12,4,0,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step270633 : Forces 13 101 13 [1,5,0,7,9,0,4,12,0,2,8,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step270634 : Forces 13 101 13 [1,5,0,7,9,0,4,0,12,2,8,3] [] Required := by
  refine priced 10002 [(476,p 0x32520e44731439882c518828c2),(953,p 0x2a420e3c7314318824418820c2),(1904,p 0x8420318c)] ?_
  decide +kernel

theorem step182863 : Forces 13 101 12 [1,5,0,7,9,0,4,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step270630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270631⟩, True.intro⟩, True.intro⟩, step270632⟩, True.intro⟩, step270633⟩, step270634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115107 : Forces 13 101 11 [1,5,0,7,9,0,4,0,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182863
  decide +kernel

theorem step62342 : Forces 13 101 10 [1,5,0,7,9,0,4,0,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115107
  decide +kernel

theorem step62343 : Forces 13 101 10 [1,5,0,7,0,9,4,0,0,2,8,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step62344 : Forces 13 101 10 [1,5,0,7,0,0,4,9,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step62345 : Forces 13 101 10 [1,5,0,7,0,0,4,0,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29313 : Forces 13 101 9 [1,5,0,7,0,0,4,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step62340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62341⟩, True.intro⟩, step62342⟩, step62343⟩, True.intro⟩, step62344⟩, step62345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13438 : Forces 13 101 8 [1,5,0,7,0,0,4,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29308⟩, True.intro⟩, step29309⟩, step29310⟩, True.intro⟩, step29311⟩, step29312⟩, True.intro⟩, step29313⟩, True.intro⟩
  decide +kernel

theorem step29314 : Forces 13 101 9 [1,5,0,0,7,0,4,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step29315 : Forces 13 101 9 [1,5,8,0,7,0,4,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step29316 : Forces 13 101 9 [1,5,0,8,7,0,4,0,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8cae520e44831439882c518828c2),(527,p 0x64c5a8caa520e44831439882c518828c2),(526,p 0x64c5a8aa2420e3c631418c6)] ?_
  decide +kernel

theorem step29317 : Forces 13 101 9 [1,5,0,0,7,8,4,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step62346 : Forces 13 101 10 [1,5,0,0,7,0,4,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step62347 : Forces 13 101 10 [1,5,9,0,7,0,4,8,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x64c5a852523c63142108)] ?_
  decide +kernel

theorem step62348 : Forces 13 101 10 [1,5,0,9,7,0,4,8,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step62349 : Forces 13 101 10 [1,5,0,0,7,9,4,8,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62350 : Forces 13 101 10 [1,5,0,0,7,0,4,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step62351 : Forces 13 101 10 [1,5,0,0,7,0,4,8,0,2,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step29318 : Forces 13 101 9 [1,5,0,0,7,0,4,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62347⟩, step62348⟩, True.intro⟩, step62349⟩, True.intro⟩, True.intro⟩, step62350⟩, True.intro⟩, step62351⟩, True.intro⟩
  decide +kernel

theorem step29319 : Forces 13 101 9 [1,5,0,0,7,0,4,0,8,2,0,3] [] Required := by
  refine priced 10004 [(60,p 0x64c5a862d264b41ca90628f34518828c2),(60,p 0x64c5a862d25ca41ca90628f34518828c2),(60,p 0x64c5a862d25ca41ca90628f2c518828c2),(539,p 0x64c5a862d254a41c890628f2c518828c2),(179,p 0x64c5a862d254841c78e628d24318818c2),(539,p 0x64c5a862d254841c78e628b24318818c2),(180,p 0x64c5a862d254841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step62352 : Forces 13 101 10 [1,5,0,0,7,0,4,0,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step62353 : Forces 13 101 10 [1,5,9,0,7,0,4,0,0,2,8,3] [] Required := by
  refine priced 10000 [(588,p 0xca6420e3c731458a41842082102),(1765,p 0x2a890838f18c5162106),(1176,p 0x2a89083863182108),(1177,p 0x1344841c318c)] ?_
  decide +kernel

theorem step270635 : Forces 13 101 13 [1,5,0,9,7,0,4,0,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step270636 : Forces 13 101 13 [1,5,12,9,7,0,4,0,0,2,8,3] [] Required := by
  refine priced 20 [(2,p 0xcae520e4483143988),(1,p 0x55121071e398a)] ?_
  decide +kernel

theorem step270637 : Forces 13 101 13 [1,5,0,9,7,12,4,0,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step270638 : Forces 13 101 13 [1,5,0,9,7,0,4,12,0,2,8,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step270639 : Forces 13 101 13 [1,5,0,9,7,0,4,0,12,2,8,3] [] Required := by
  refine priced 10004 [(385,p 0x32620e44831439882c518828c2),(1538,p 0x1321071e398a24318818c2),(385,p 0x890838731818c6)] ?_
  decide +kernel

theorem step182864 : Forces 13 101 12 [1,5,0,9,7,0,4,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step270635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270636⟩, True.intro⟩, True.intro⟩, step270637⟩, True.intro⟩, step270638⟩, step270639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115108 : Forces 13 101 11 [1,5,0,9,7,0,4,0,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182864
  decide +kernel

theorem step62354 : Forces 13 101 10 [1,5,0,9,7,0,4,0,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115108
  decide +kernel

theorem step62355 : Forces 13 101 10 [1,5,0,0,7,9,4,0,0,2,8,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step62356 : Forces 13 101 10 [1,5,0,0,7,0,4,9,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step62357 : Forces 13 101 10 [1,5,0,0,7,0,4,0,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29320 : Forces 13 101 9 [1,5,0,0,7,0,4,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step62352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62353⟩, step62354⟩, True.intro⟩, step62355⟩, True.intro⟩, step62356⟩, step62357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13439 : Forces 13 101 8 [1,5,0,0,7,0,4,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29315⟩, step29316⟩, True.intro⟩, step29317⟩, True.intro⟩, step29318⟩, step29319⟩, True.intro⟩, step29320⟩, True.intro⟩
  decide +kernel

theorem step29321 : Forces 13 101 9 [1,5,0,0,0,7,4,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step29322 : Forces 13 101 9 [1,5,8,0,0,7,4,0,0,2,0,3] [] Required := by
  refine priced 10001 [(385,p 0x64c5a8cb2520e29062278c41862083102),(384,p 0x64c5a8caa520e21062268a41842082102),(1154,p 0xc98b51544841c6922106)] ?_
  decide +kernel

theorem step62358 : Forces 13 101 10 [1,5,0,8,0,7,4,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step62359 : Forces 13 101 10 [1,5,9,8,0,7,4,0,0,2,0,3] [] Required := by
  refine priced 10000 [(312,p 0x3262d465529071483111ca40c51852882942),(938,p 0x64c5a8ca64a0e21061e3148),(625,p 0x64c5a8aa2420e21061a2948)] ?_
  decide +kernel

theorem step62360 : Forces 13 101 10 [1,5,0,8,9,7,4,0,0,2,0,3] [] Required := by
  refine priced 10002 [(244,p 0x3262d4659310716830a41442083c718838c2),(732,p 0xc98b51954841c420c24418820c2),(609,p 0xc98b51544841c420c1c318818c2),(122,p 0x3262d454842018c6)] ?_
  decide +kernel

theorem step62361 : Forces 13 101 10 [1,5,0,8,0,7,4,9,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a325250292722394824418820c2),(1,p 0x3262d429291a294824318818c2)] ?_
  decide +kernel

theorem step62362 : Forces 13 101 10 [1,5,0,8,0,7,4,0,9,2,0,3] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step62363 : Forces 13 101 10 [1,5,0,8,0,7,4,0,0,2,9,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step29323 : Forces 13 101 9 [1,5,0,8,0,7,4,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step62358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62359⟩, True.intro⟩, step62360⟩, True.intro⟩, True.intro⟩, step62361⟩, step62362⟩, True.intro⟩, step62363⟩, True.intro⟩
  decide +kernel

theorem step29324 : Forces 13 101 9 [1,5,0,0,8,7,4,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step29325 : Forces 13 101 9 [1,5,0,0,0,7,4,8,0,2,0,3] [] Required := by
  refine priced 20 [(1,p 0x3262d464a4a0524e44f2c418820c2),(1,p 0x3262d464a4a0524e44f24418820c2),(1,p 0x64c5a8525234b24318818c2),(1,p 0x64c5a852523491c318818c2)] ?_
  decide +kernel

theorem step29326 : Forces 13 101 9 [1,5,0,0,0,7,4,0,8,2,0,3] [] Required := by
  refine priced 10002 [(455,p 0x64c5a862d254a41c420c3cf2c418820c2),(454,p 0x64c5a862d254a41c420c3cf24418820c2),(455,p 0x64c5a862d254a41c420c3cd24418820c2),(454,p 0x64c5a842103491c318818c2)] ?_
  decide +kernel

theorem step29327 : Forces 13 101 9 [1,5,0,0,0,7,4,0,0,2,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step13440 : Forces 13 101 8 [1,5,0,0,0,7,4,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29322⟩, step29323⟩, step29324⟩, True.intro⟩, True.intro⟩, step29325⟩, step29326⟩, True.intro⟩, step29327⟩, True.intro⟩
  decide +kernel

theorem step29328 : Forces 13 101 9 [1,5,0,0,0,0,4,7,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step29329 : Forces 13 101 9 [1,5,8,0,0,0,4,7,0,2,0,3] [] Required := by
  refine priced 10002 [(323,p 0x64c5a8c96940a49c8a268a41852082902),(1290,p 0x64c5a8a94940949c89e58841842082102),(645,p 0xc98b5094a47962108)] ?_
  decide +kernel

theorem step62364 : Forces 13 101 10 [1,5,0,8,0,0,4,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62365 : Forces 13 101 10 [1,5,9,8,0,0,4,7,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x3262d454a4a089a2948)] ?_
  decide +kernel

theorem step62366 : Forces 13 101 10 [1,5,0,8,9,0,4,7,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step115109 : Forces 13 101 11 [1,5,0,8,0,9,4,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115110 : Forces 13 101 11 [1,5,10,8,0,9,4,7,0,2,0,3] [] Required := by
  refine priced 10000 [(238,p 0x19316a326250312714931120a40e51862883142),(714,p 0x19316a2a525029271e2948),(1191,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step115111 : Forces 13 101 11 [1,5,0,8,10,9,4,7,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(2,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step115112 : Forces 13 101 11 [1,5,0,8,0,9,4,7,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step115113 : Forces 13 101 11 [1,5,0,8,0,9,4,7,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step62367 : Forces 13 101 10 [1,5,0,8,0,9,4,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step115109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115110⟩, True.intro⟩, step115111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115112⟩, True.intro⟩, step115113⟩, True.intro⟩
  decide +kernel

theorem step62368 : Forces 13 101 10 [1,5,0,8,0,0,4,7,9,2,0,3] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step62369 : Forces 13 101 10 [1,5,0,8,0,0,4,7,0,2,9,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step29330 : Forces 13 101 9 [1,5,0,8,0,0,4,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62365⟩, True.intro⟩, step62366⟩, step62367⟩, True.intro⟩, True.intro⟩, step62368⟩, True.intro⟩, step62369⟩, True.intro⟩
  decide +kernel

theorem step62370 : Forces 13 101 10 [1,5,0,0,8,0,4,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step62371 : Forces 13 101 10 [1,5,9,0,8,0,4,7,0,2,0,3] [] Required := by
  refine priced 10000 [(517,p 0x3262d464a4a0524e44831468a41852082902),(690,p 0x3262d45ca4a0524e44831458a41842082102),(172,p 0x19316a1494911cc5162106),(690,p 0x19316a1294873182108)] ?_
  decide +kernel

theorem step62372 : Forces 13 101 10 [1,5,0,9,8,0,4,7,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step62373 : Forces 13 101 10 [1,5,0,0,8,9,4,7,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62374 : Forces 13 101 10 [1,5,0,0,8,0,4,7,9,2,0,3] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step62375 : Forces 13 101 10 [1,5,0,0,8,0,4,7,0,2,9,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step29331 : Forces 13 101 9 [1,5,0,0,8,0,4,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62371⟩, step62372⟩, True.intro⟩, step62373⟩, True.intro⟩, True.intro⟩, step62374⟩, True.intro⟩, step62375⟩, True.intro⟩
  decide +kernel

theorem step29332 : Forces 13 101 9 [1,5,0,0,0,8,4,7,0,2,0,3] [] Required := by
  refine priced 10006 [(556,p 0x64c5a8c98940c49c524c45134518828c2),(1111,p 0x64c5a8525234b24318818c2)] ?_
  decide +kernel

theorem step29333 : Forces 13 101 9 [1,5,0,0,0,0,4,7,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step29334 : Forces 13 101 9 [1,5,0,0,0,0,4,7,0,2,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step13441 : Forces 13 101 8 [1,5,0,0,0,0,4,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step29328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29329⟩, step29330⟩, step29331⟩, step29332⟩, True.intro⟩, True.intro⟩, step29333⟩, True.intro⟩, step29334⟩, True.intro⟩
  decide +kernel

theorem step13442 : Forces 13 101 8 [1,5,0,0,0,0,4,0,7,2,0,3] [] Required := by
  refine priced 10000 [(122,p 0xc98b50c5a4c94839544f34518828c2),(858,p 0xc98b50c5a4a9483913cf2c418820c2),(142,p 0xc98b50c5a4a94838f3cb2c418820c2),(368,p 0xc98b50c5a4a90838f3cb1c318818c2),(204,p 0x19316a10840f3491c318818c2),(61,p 0x529418c6)] ?_
  decide +kernel

theorem step13443 : Forces 13 101 8 [1,5,0,0,0,0,4,0,0,2,7,3] [] Required := by
  refine priced 4 [(1,p 0x2a890838f2cb1c318818c2),(1,p 0x55121071e59618c6)] ?_
  decide +kernel

theorem step6329 : Forces 13 101 7 [1,5,0,0,0,0,4,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step13436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13437⟩, step13438⟩, step13439⟩, step13440⟩, True.intro⟩, step13441⟩, step13442⟩, True.intro⟩, step13443⟩, True.intro⟩
  decide +kernel

theorem step2468 : Forces 13 101 6 [1,5,0,0,0,0,4,0,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step6329
  decide +kernel

theorem step2469 : Forces 13 101 6 [1,0,5,0,0,0,4,0,0,2,0,3] [] Required := by
  refine priced 9999 [(323,p 0x19316a32c96839344f1c83162882),(322,p 0x19316a32b94839144d1883162882),(161,p 0x19316a32a94839144b1483122082),(968,p 0x19316a2a890838f34910830e1882)] ?_
  decide +kernel

theorem step6330 : Forces 13 101 7 [1,0,0,5,0,0,4,0,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step29335 : Forces 13 101 9 [1,6,0,5,0,0,4,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step29336 : Forces 13 101 9 [1,6,8,5,0,0,4,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step29337 : Forces 13 101 9 [1,6,0,5,8,0,4,0,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8cae520e44831439882c518828c2),(527,p 0x64c5a8caa520e44831439882c518828c2),(526,p 0x64c5a8aa2420e3c631418c6)] ?_
  decide +kernel

theorem step62376 : Forces 13 101 10 [1,6,0,5,0,8,4,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step62377 : Forces 13 101 10 [1,6,9,5,0,8,4,0,0,2,0,3] [] Required := by
  refine priced 10000 [(312,p 0x3262d465529071483111ca40c51852882942),(938,p 0x64c5a8ca64a0e21061e3148),(625,p 0x64c5a8aa2420e21061a2948)] ?_
  decide +kernel

theorem step62378 : Forces 13 101 10 [1,6,0,5,9,8,4,0,0,2,0,3] [] Required := by
  refine priced 10002 [(244,p 0x3262d4659310716830a41442083c718838c2),(732,p 0xc98b51954841c420c24418820c2),(609,p 0xc98b51544841c420c1c318818c2),(122,p 0x3262d454842018c6)] ?_
  decide +kernel

theorem step62379 : Forces 13 101 10 [1,6,0,5,0,8,4,9,0,2,0,3] [] Required := by
  refine priced 10002 [(1034,p 0x19316a32525029272239482c418820c2),(173,p 0x19316a32525029271e39482c418820c2),(172,p 0x3262d429291a294824418820c2),(518,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step62380 : Forces 13 101 10 [1,6,0,5,0,8,4,0,9,2,0,3] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e21061e39482c418820c2)] ?_
  decide +kernel

theorem step62381 : Forces 13 101 10 [1,6,0,5,0,8,4,0,0,2,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step29338 : Forces 13 101 9 [1,6,0,5,0,8,4,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step62376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62377⟩, True.intro⟩, step62378⟩, True.intro⟩, True.intro⟩, step62379⟩, step62380⟩, True.intro⟩, step62381⟩, True.intro⟩
  decide +kernel

theorem step62382 : Forces 13 101 10 [1,6,0,5,0,0,4,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62383 : Forces 13 101 10 [1,6,9,5,0,0,4,8,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x3262d454a4a089a2948)] ?_
  decide +kernel

theorem step62384 : Forces 13 101 10 [1,6,0,5,9,0,4,8,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step62385 : Forces 13 101 10 [1,6,0,5,0,9,4,8,0,2,0,3] [] Required := by
  refine priced 10002 [(1034,p 0x19316a32525029272239482c418820c2),(173,p 0x19316a32525029271e39482c418820c2),(172,p 0x3262d429291a294824418820c2),(518,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step62386 : Forces 13 101 10 [1,6,0,5,0,0,4,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step62387 : Forces 13 101 10 [1,6,0,5,0,0,4,8,0,2,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step29339 : Forces 13 101 9 [1,6,0,5,0,0,4,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62383⟩, True.intro⟩, step62384⟩, step62385⟩, True.intro⟩, True.intro⟩, step62386⟩, True.intro⟩, step62387⟩, True.intro⟩
  decide +kernel

theorem step29340 : Forces 13 101 9 [1,6,0,5,0,0,4,0,8,2,0,3] [] Required := by
  refine priced 10000 [(244,p 0x64c5a862d264a41c89e39482c418820c2),(976,p 0x64c5a862d254a41c89e39482c418820c2),(243,p 0x64c5a862d254841c79e314824418820c2),(244,p 0x192d6a1a294a)] ?_
  decide +kernel

theorem step62388 : Forces 13 101 10 [1,6,0,5,0,0,4,0,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step62389 : Forces 13 101 10 [1,6,9,5,0,0,4,0,0,2,8,3] [] Required := by
  refine priced 10001 [(833,p 0x3299283913c62902946),(834,p 0x194c841c79a2948),(833,p 0x1344841c79a2948)] ?_
  decide +kernel

theorem step62390 : Forces 13 101 10 [1,6,0,5,9,0,4,0,0,2,8,3] [] Required := by
  refine priced 40 [(2,p 0xcaa520e44831439882c518828c2),(1,p 0xcaa520e44831439882c418820c2),(2,p 0xcaa520e44731439882c418820c2),(1,p 0x890838731818c6)] ?_
  decide +kernel

theorem step62391 : Forces 13 101 10 [1,6,0,5,0,9,4,0,0,2,8,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step62392 : Forces 13 101 10 [1,6,0,5,0,0,4,9,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step62393 : Forces 13 101 10 [1,6,0,5,0,0,4,0,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29341 : Forces 13 101 9 [1,6,0,5,0,0,4,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step62388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62389⟩, True.intro⟩, step62390⟩, step62391⟩, True.intro⟩, step62392⟩, step62393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13444 : Forces 13 101 8 [1,6,0,5,0,0,4,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29336⟩, True.intro⟩, step29337⟩, step29338⟩, True.intro⟩, step29339⟩, step29340⟩, True.intro⟩, step29341⟩, True.intro⟩
  decide +kernel

theorem step6331 : Forces 13 101 7 [1,6,0,5,0,0,4,0,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13444
  decide +kernel

theorem step6332 : Forces 13 101 7 [1,0,6,5,0,0,4,0,0,2,0,3] [] Required := by
  refine priced 10002 [(335,p 0xc98b51964c41caa241481ca31a3082),(112,p 0xc98b51964c41c9a241481ca3162882),(112,p 0xc98b51954a41c89e314814a3162882),(335,p 0x64c5a8ca64a0e44f18a4122082),(475,p 0x64c5a8aa2420e3cb14a4122082)] ?_
  decide +kernel

theorem step6333 : Forces 13 101 7 [1,0,0,5,6,0,4,0,0,2,0,3] [] Required := by
  refine priced 10002 [(368,p 0xc98b51964c41c89062883106962882),(147,p 0xc98b51954a41c89062873106962882),(367,p 0xc98b51954a41c89062873105962882),(147,p 0xc98b51954941c88e62873105962882),(221,p 0x19316a2a42103c631438a1082),(368,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step6334 : Forces 13 101 7 [1,0,0,5,0,6,4,0,0,2,0,3] [] Required := by
  refine priced 10004 [(94,p 0xc98b51964c41c620c44829079a3082),(156,p 0xc98b51954a41c420c3c72905922082),(281,p 0xc98b51954a41c420c3c72904922082),(157,p 0xc98b51954841c420c3c72904922082),(812,p 0xc98b51754841c420c3c72904922082),(187,p 0x3262d444841c38a1082),(126,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step6335 : Forces 13 101 7 [1,0,0,5,0,0,4,6,0,2,0,3] [] Required := by
  refine priced 10000 [(31,p 0xc98b519312818939544829089e3882),(251,p 0xc98b51931281893954482906962882),(422,p 0xc98b51931281693914482905962882),(470,p 0x64c5a8a9294113452904922082),(375,p 0x3262d43c529438a1082)] ?_
  decide +kernel

theorem step6336 : Forces 13 101 7 [1,0,0,5,0,0,4,0,6,2,0,3] [] Required := by
  refine priced 7 [(1,p 0xc98b50c5a4a9483913c72905922082)] ?_
  decide +kernel

theorem step6337 : Forces 13 101 7 [1,0,0,5,0,0,4,0,0,2,6,3] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step2470 : Forces 13 101 6 [1,0,0,5,0,0,4,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step6330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6331⟩, step6332⟩, True.intro⟩, step6333⟩, step6334⟩, True.intro⟩, step6335⟩, step6336⟩, True.intro⟩, step6337⟩, True.intro⟩
  decide +kernel

theorem step2471 : Forces 13 101 6 [1,0,0,0,5,0,4,0,0,2,0,3] [] Required := by
  refine priced 10001 [(278,p 0x19316a32c98839120c51e5962882),(555,p 0x19316a32b94839120c51e5962882),(834,p 0x19316a2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step2472 : Forces 13 101 6 [1,0,0,0,0,5,4,0,0,2,0,3] [] Required := by
  refine priced 10000 [(278,p 0x19316a32a94838941889e5922082),(833,p 0x19316a32a92838841879e4922082),(556,p 0x19316a2a890838841879648e1882),(277,p 0x19316a2a890838841869238e1882)] ?_
  decide +kernel

theorem step2473 : Forces 13 101 6 [1,0,0,0,0,0,4,5,0,2,0,3] [] Required := by
  refine priced 9999 [(500,p 0x19316a32625031272a8a26962882),(333,p 0x19316a325a5029272289e5962882),(667,p 0x19316a1e59238e1882)] ?_
  decide +kernel

theorem step2474 : Forces 13 101 6 [1,0,0,0,0,0,4,0,5,2,0,3] [] Required := by
  refine priced 10002 [(254,p 0x19316a18b49931072a99e7962882),(355,p 0x19316a18b49529072279e5922082),(76,p 0x19316a18b49529071e79e5922082),(356,p 0x19316a18b49325071e79a4922082),(456,p 0x19316a18b49325071e79648e1882),(77,p 0x3c529438e1882)] ?_
  decide +kernel

theorem step2475 : Forces 13 101 6 [1,0,0,0,0,0,4,0,0,2,5,3] [] Required := by
  refine priced 10000 [(269,p 0x65931072a8a27962882),(180,p 0x65931072289e6962882),(958,p 0x5d121071e69648e1882),(120,p 0x55121071e69648a1082),(120,p 0x55121071e59638a1082),(359,p 0x55121071e59238a1082),(689,p 0x21081a59238a1082)] ?_
  decide +kernel

end Pure13L101
