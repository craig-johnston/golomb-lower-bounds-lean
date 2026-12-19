import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38168 : Forces 14 118 11 [1,7,0,0,4,0,6,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step38169 : Forces 14 118 11 [1,7,10,0,4,0,6,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xdaa992838f1cc5162906),(1666,p 0x2a9a2420e3463142908)] ?_
  decide +kernel

theorem step38170 : Forces 14 118 11 [1,7,0,10,4,0,6,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step38171 : Forces 14 118 11 [1,7,0,0,4,10,6,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step72260 : Forces 14 118 12 [1,7,0,0,4,0,6,10,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step72261 : Forces 14 118 12 [1,7,11,0,4,0,6,10,0,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x6d5252812938f1cc5162106),(1,p 0xba64a503c63142908),(1,p 0x2a99294063182908),(1,p 0xa9294863182908)] ?_
  decide +kernel

theorem step72262 : Forces 14 118 12 [1,7,0,11,4,0,6,10,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step72263 : Forces 14 118 12 [1,7,0,0,4,11,6,10,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940d1c318818c2),(1,p 0x2a992940b1c318818c2),(1,p 0x1525291618c6),(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step153548 : Forces 14 118 14 [1,7,0,0,4,0,6,10,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step153549 : Forces 14 118 14 [1,7,13,0,4,0,6,10,11,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step153550 : Forces 14 118 14 [1,7,0,13,4,0,6,10,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step153551 : Forces 14 118 14 [1,7,0,0,4,13,6,10,11,0,9,3,2] [] Required := by
  refine priced 11 [(2,p 0xd94a48d24318818c2),(1,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step153552 : Forces 14 118 14 [1,7,0,0,4,0,6,10,11,13,9,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step119332 : Forces 14 118 13 [1,7,0,0,4,0,6,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step153548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153549⟩, step153550⟩, True.intro⟩, step153551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72264 : Forces 14 118 12 [1,7,0,0,4,0,6,10,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step119332
  decide +kernel

theorem step72265 : Forces 14 118 12 [1,7,0,0,4,0,6,10,0,11,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0xd94940a49c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step38172 : Forces 14 118 11 [1,7,0,0,4,0,6,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step72260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72261⟩, step72262⟩, True.intro⟩, step72263⟩, True.intro⟩, True.intro⟩, step72264⟩, step72265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72266 : Forces 14 118 12 [1,7,0,0,4,0,6,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step153553 : Forces 14 118 14 [1,7,11,0,4,0,6,0,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step153554 : Forces 14 118 14 [1,7,11,13,4,0,6,0,10,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step153555 : Forces 14 118 14 [1,7,11,0,4,13,6,0,10,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step153556 : Forces 14 118 14 [1,7,11,0,4,0,6,13,10,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step153557 : Forces 14 118 14 [1,7,11,0,4,0,6,0,10,13,9,3,2] [] Required := by
  refine priced 10002 [(667,p 0x2a4a0e44831468a41852082902),(1333,p 0x990838f1cc5162106),(1333,p 0x4210)] ?_
  decide +kernel

theorem step119333 : Forces 14 118 13 [1,7,11,0,4,0,6,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step153553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153554⟩, True.intro⟩, step153555⟩, True.intro⟩, step153556⟩, True.intro⟩, step153557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72267 : Forces 14 118 12 [1,7,11,0,4,0,6,0,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step119333
  decide +kernel

theorem step72268 : Forces 14 118 12 [1,7,0,11,4,0,6,0,10,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44831439882c518828c2),(1,p 0x8420318c),(1,p 0x4210)] ?_
  decide +kernel

theorem step72269 : Forces 14 118 12 [1,7,0,0,4,11,6,0,10,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x5ca524990838b1c318818c2),(1,p 0x529421081618c6)] ?_
  decide +kernel

theorem step153558 : Forces 14 118 14 [1,7,0,0,4,0,6,11,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step153559 : Forces 14 118 14 [1,7,13,0,4,0,6,11,10,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step153560 : Forces 14 118 14 [1,7,0,13,4,0,6,11,10,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step153561 : Forces 14 118 14 [1,7,0,0,4,13,6,11,10,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step153562 : Forces 14 118 14 [1,7,0,0,4,0,6,11,10,13,9,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step119334 : Forces 14 118 13 [1,7,0,0,4,0,6,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step153558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153559⟩, step153560⟩, True.intro⟩, step153561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72270 : Forces 14 118 12 [1,7,0,0,4,0,6,11,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step119334
  decide +kernel

theorem step72271 : Forces 14 118 12 [1,7,0,0,4,0,6,0,10,11,9,3,2] [] Required := by
  refine priced 13 [(1,p 0x5ca41c990628f34518828c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step38173 : Forces 14 118 11 [1,7,0,0,4,0,6,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step72266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72267⟩, step72268⟩, True.intro⟩, step72269⟩, True.intro⟩, step72270⟩, True.intro⟩, step72271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38174 : Forces 14 118 11 [1,7,0,0,4,0,6,0,0,10,9,3,2] [] Required := by
  refine priced 9998 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(790,p 0x154c841c78e628b1c318818c2),(526,p 0x21081218c6)] ?_
  decide +kernel

theorem step20547 : Forces 14 118 10 [1,7,0,0,4,0,6,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step38168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38169⟩, step38170⟩, True.intro⟩, step38171⟩, True.intro⟩, step38172⟩, step38173⟩, step38174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10912 : Forces 14 118 9 [1,0,7,0,4,0,6,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38175 : Forces 14 118 11 [1,8,7,0,4,0,6,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step38176 : Forces 14 118 11 [1,8,7,10,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step38177 : Forces 14 118 11 [1,8,7,0,4,10,6,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step38178 : Forces 14 118 11 [1,8,7,0,4,0,6,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step72272 : Forces 14 118 12 [1,8,7,0,4,0,6,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72273 : Forces 14 118 12 [1,8,7,11,4,0,6,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72274 : Forces 14 118 12 [1,8,7,0,4,11,6,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119335 : Forces 14 118 13 [1,8,7,0,4,0,6,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119336 : Forces 14 118 13 [1,8,7,12,4,0,6,11,10,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step119337 : Forces 14 118 13 [1,8,7,0,4,12,6,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153563 : Forces 14 118 14 [1,8,7,0,4,0,6,11,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153564 : Forces 14 118 14 [1,8,7,13,4,0,6,11,10,12,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step153565 : Forces 14 118 14 [1,8,7,0,4,13,6,11,10,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step153566 : Forces 14 118 14 [1,8,7,0,4,0,6,11,10,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step119338 : Forces 14 118 13 [1,8,7,0,4,0,6,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step153563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153564⟩, True.intro⟩, step153565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119339 : Forces 14 118 13 [1,8,7,0,4,0,6,11,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72275 : Forces 14 118 12 [1,8,7,0,4,0,6,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119336⟩, True.intro⟩, step119337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119338⟩, step119339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119340 : Forces 14 118 13 [1,8,7,0,4,0,6,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119341 : Forces 14 118 13 [1,8,7,12,4,0,6,0,10,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119342 : Forces 14 118 13 [1,8,7,0,4,12,6,0,10,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153567 : Forces 14 118 14 [1,8,7,0,4,0,6,12,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153568 : Forces 14 118 14 [1,8,7,13,4,0,6,12,10,11,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step153569 : Forces 14 118 14 [1,8,7,0,4,13,6,12,10,11,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a478c41852082902),(834,p 0xd5ac2108)] ?_
  decide +kernel

theorem step153570 : Forces 14 118 14 [1,8,7,0,4,0,6,12,10,11,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119343 : Forces 14 118 13 [1,8,7,0,4,0,6,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step153567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153568⟩, True.intro⟩, step153569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119344 : Forces 14 118 13 [1,8,7,0,4,0,6,0,10,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72276 : Forces 14 118 12 [1,8,7,0,4,0,6,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step119340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119341⟩, True.intro⟩, step119342⟩, True.intro⟩, step119343⟩, True.intro⟩, True.intro⟩, step119344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72277 : Forces 14 118 12 [1,8,7,0,4,0,6,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38179 : Forces 14 118 11 [1,8,7,0,4,0,6,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72273⟩, True.intro⟩, step72274⟩, True.intro⟩, step72275⟩, True.intro⟩, step72276⟩, step72277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72278 : Forces 14 118 12 [1,8,7,0,4,0,6,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72279 : Forces 14 118 12 [1,8,7,11,4,0,6,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72280 : Forces 14 118 12 [1,8,7,0,4,11,6,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119345 : Forces 14 118 13 [1,8,7,0,4,0,6,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119346 : Forces 14 118 13 [1,8,7,12,4,0,6,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119347 : Forces 14 118 13 [1,8,7,0,4,12,6,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153571 : Forces 14 118 14 [1,8,7,0,4,0,6,11,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153572 : Forces 14 118 14 [1,8,7,13,4,0,6,11,12,10,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step153573 : Forces 14 118 14 [1,8,7,0,4,13,6,11,12,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step153574 : Forces 14 118 14 [1,8,7,0,4,0,6,11,12,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step119348 : Forces 14 118 13 [1,8,7,0,4,0,6,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step153571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153572⟩, True.intro⟩, step153573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119349 : Forces 14 118 13 [1,8,7,0,4,0,6,11,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72281 : Forces 14 118 12 [1,8,7,0,4,0,6,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119346⟩, True.intro⟩, step119347⟩, True.intro⟩, True.intro⟩, step119348⟩, True.intro⟩, step119349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119350 : Forces 14 118 13 [1,8,7,0,4,0,6,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119351 : Forces 14 118 13 [1,8,7,12,4,0,6,0,11,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119352 : Forces 14 118 13 [1,8,7,0,4,12,6,0,11,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153575 : Forces 14 118 14 [1,8,7,0,4,0,6,12,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153576 : Forces 14 118 14 [1,8,7,13,4,0,6,12,11,10,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step153577 : Forces 14 118 14 [1,8,7,0,4,13,6,12,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step153578 : Forces 14 118 14 [1,8,7,0,4,0,6,12,11,10,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119353 : Forces 14 118 13 [1,8,7,0,4,0,6,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step153575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153576⟩, True.intro⟩, step153577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119354 : Forces 14 118 13 [1,8,7,0,4,0,6,0,11,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72282 : Forces 14 118 12 [1,8,7,0,4,0,6,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119351⟩, True.intro⟩, step119352⟩, True.intro⟩, step119353⟩, True.intro⟩, True.intro⟩, step119354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72283 : Forces 14 118 12 [1,8,7,0,4,0,6,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38180 : Forces 14 118 11 [1,8,7,0,4,0,6,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72279⟩, True.intro⟩, step72280⟩, True.intro⟩, step72281⟩, step72282⟩, True.intro⟩, step72283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38181 : Forces 14 118 11 [1,8,7,0,4,0,6,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20548 : Forces 14 118 10 [1,8,7,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38176⟩, True.intro⟩, step38177⟩, True.intro⟩, step38178⟩, step38179⟩, step38180⟩, step38181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10913 : Forces 14 118 9 [1,8,7,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20548
  decide +kernel

theorem step10914 : Forces 14 118 9 [1,0,7,8,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10915 : Forces 14 118 9 [1,0,7,0,4,8,6,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step20549 : Forces 14 118 10 [1,0,7,0,4,0,6,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72284 : Forces 14 118 12 [1,9,7,0,4,0,6,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72285 : Forces 14 118 12 [1,9,7,11,4,0,6,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step72286 : Forces 14 118 12 [1,9,7,0,4,11,6,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step119355 : Forces 14 118 13 [1,9,7,0,4,0,6,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119356 : Forces 14 118 13 [1,9,7,12,4,0,6,8,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step119357 : Forces 14 118 13 [1,9,7,0,4,12,6,8,11,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153579 : Forces 14 118 14 [1,9,7,0,4,0,6,8,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153580 : Forces 14 118 14 [1,9,7,13,4,0,6,8,11,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step153581 : Forces 14 118 14 [1,9,7,0,4,13,6,8,11,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step153582 : Forces 14 118 14 [1,9,7,0,4,0,6,8,11,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step119358 : Forces 14 118 13 [1,9,7,0,4,0,6,8,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step153579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153580⟩, True.intro⟩, step153581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119359 : Forces 14 118 13 [1,9,7,0,4,0,6,8,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72287 : Forces 14 118 12 [1,9,7,0,4,0,6,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step119355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119356⟩, True.intro⟩, step119357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119358⟩, step119359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119360 : Forces 14 118 13 [1,9,7,0,4,0,6,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119361 : Forces 14 118 13 [1,9,7,12,4,0,6,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step119362 : Forces 14 118 13 [1,9,7,0,4,12,6,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153583 : Forces 14 118 14 [1,9,7,0,4,0,6,8,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153584 : Forces 14 118 14 [1,9,7,13,4,0,6,8,12,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step153585 : Forces 14 118 14 [1,9,7,0,4,13,6,8,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step153586 : Forces 14 118 14 [1,9,7,0,4,0,6,8,12,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step119363 : Forces 14 118 13 [1,9,7,0,4,0,6,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step153583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153584⟩, True.intro⟩, step153585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119364 : Forces 14 118 13 [1,9,7,0,4,0,6,8,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72288 : Forces 14 118 12 [1,9,7,0,4,0,6,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119361⟩, True.intro⟩, step119362⟩, True.intro⟩, True.intro⟩, step119363⟩, True.intro⟩, step119364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72289 : Forces 14 118 12 [1,9,7,0,4,0,6,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38182 : Forces 14 118 11 [1,9,7,0,4,0,6,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72285⟩, True.intro⟩, step72286⟩, True.intro⟩, True.intro⟩, step72287⟩, step72288⟩, step72289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20550 : Forces 14 118 10 [1,9,7,0,4,0,6,8,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38182
  decide +kernel

theorem step20551 : Forces 14 118 10 [1,0,7,9,4,0,6,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20552 : Forces 14 118 10 [1,0,7,0,4,9,6,8,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20553 : Forces 14 118 10 [1,0,7,0,4,0,6,8,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20554 : Forces 14 118 10 [1,0,7,0,4,0,6,8,0,9,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20555 : Forces 14 118 10 [1,0,7,0,4,0,6,8,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step10916 : Forces 14 118 9 [1,0,7,0,4,0,6,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20550⟩, True.intro⟩, step20551⟩, True.intro⟩, step20552⟩, True.intro⟩, True.intro⟩, step20553⟩, step20554⟩, step20555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20556 : Forces 14 118 10 [1,0,7,0,4,0,6,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72290 : Forces 14 118 12 [1,9,7,0,4,0,6,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72291 : Forces 14 118 12 [1,9,7,11,4,0,6,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step72292 : Forces 14 118 12 [1,9,7,0,4,11,6,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step72293 : Forces 14 118 12 [1,9,7,0,4,0,6,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step72294 : Forces 14 118 12 [1,9,7,0,4,0,6,0,8,11,0,3,2] [] Required := by
  refine priced 73 [(3,p 0x366ad435692a520e4c931478c41852082902),(4,p 0x366ad435692a520e4c831468a41852082902),(1,p 0x6cd5a8992838f1cc5162106),(1,p 0x1b2d6a26420e3c73142108)] ?_
  decide +kernel

theorem step72295 : Forces 14 118 12 [1,9,7,0,4,0,6,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38183 : Forces 14 118 11 [1,9,7,0,4,0,6,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step72290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72291⟩, True.intro⟩, step72292⟩, True.intro⟩, step72293⟩, True.intro⟩, step72294⟩, step72295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20557 : Forces 14 118 10 [1,9,7,0,4,0,6,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38183
  decide +kernel

theorem step20558 : Forces 14 118 10 [1,0,7,9,4,0,6,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20559 : Forces 14 118 10 [1,0,7,0,4,9,6,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step20560 : Forces 14 118 10 [1,0,7,0,4,0,6,9,8,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20561 : Forces 14 118 10 [1,0,7,0,4,0,6,0,8,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step20562 : Forces 14 118 10 [1,0,7,0,4,0,6,0,8,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step10917 : Forces 14 118 9 [1,0,7,0,4,0,6,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20557⟩, True.intro⟩, step20558⟩, True.intro⟩, step20559⟩, True.intro⟩, step20560⟩, True.intro⟩, step20561⟩, step20562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20563 : Forces 14 118 10 [1,0,7,0,4,0,6,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72296 : Forces 14 118 12 [1,9,7,0,4,0,6,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72297 : Forces 14 118 12 [1,9,7,11,4,0,6,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step72298 : Forces 14 118 12 [1,9,7,0,4,11,6,0,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step72299 : Forces 14 118 12 [1,9,7,0,4,0,6,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step119365 : Forces 14 118 13 [1,9,7,0,4,0,6,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119366 : Forces 14 118 13 [1,9,7,12,4,0,6,0,11,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step119367 : Forces 14 118 13 [1,9,7,0,4,12,6,0,11,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step119368 : Forces 14 118 13 [1,9,7,0,4,0,6,12,11,8,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab50d5a45ad04c931478c41852082902),(370,p 0x6cd5a86ad24c831468a41852082902),(185,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step119369 : Forces 14 118 13 [1,9,7,0,4,0,6,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72300 : Forces 14 118 12 [1,9,7,0,4,0,6,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step119365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119366⟩, True.intro⟩, step119367⟩, True.intro⟩, step119368⟩, True.intro⟩, True.intro⟩, step119369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72301 : Forces 14 118 12 [1,9,7,0,4,0,6,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38184 : Forces 14 118 11 [1,9,7,0,4,0,6,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step72296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72297⟩, True.intro⟩, step72298⟩, True.intro⟩, step72299⟩, step72300⟩, True.intro⟩, step72301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20564 : Forces 14 118 10 [1,9,7,0,4,0,6,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38184
  decide +kernel

theorem step20565 : Forces 14 118 10 [1,0,7,9,4,0,6,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20566 : Forces 14 118 10 [1,0,7,0,4,9,6,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step20567 : Forces 14 118 10 [1,0,7,0,4,0,6,9,0,8,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20568 : Forces 14 118 10 [1,0,7,0,4,0,6,0,9,8,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step20569 : Forces 14 118 10 [1,0,7,0,4,0,6,0,0,8,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step10918 : Forces 14 118 9 [1,0,7,0,4,0,6,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20564⟩, True.intro⟩, step20565⟩, True.intro⟩, step20566⟩, True.intro⟩, step20567⟩, step20568⟩, True.intro⟩, step20569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10919 : Forces 14 118 9 [1,0,7,0,4,0,6,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db5ca41c990628f1883162882),(681,p 0x6d54c941c78e628b14830e1882),(682,p 0x5d34c841c78c628b10830e1882),(227,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step4657 : Forces 14 118 8 [1,0,7,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10913⟩, True.intro⟩, step10914⟩, True.intro⟩, step10915⟩, True.intro⟩, step10916⟩, step10917⟩, step10918⟩, step10919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4658 : Forces 14 118 8 [1,0,0,7,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(169,p 0x1b6db5ca41c99062883106962882),(594,p 0x1b6db5ca41c99062873106962882),(169,p 0x1b6d754941c99062873105962882),(85,p 0x1b6d54c941c89062873105962882),(85,p 0x1ab59344841c38a1082)] ?_
  decide +kernel

theorem step4659 : Forces 14 118 8 [1,0,0,0,4,7,6,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(288,p 0x1b6db54a41c520c25052279a3082),(168,p 0x1b6db54a41c520c25051e6962882),(288,p 0x1b6db54941c4a0c25051e6962882),(7,p 0x1b6d54c841c420c21051a48e1882),(204,p 0x1b6d54c841c420c21051a38e1882),(7,p 0x6db55121071a38e1882),(997,p 0x6554c842038a1082),(35,p 0x14a50842038a1082),(267,p 0x294a0a1082)] ?_
  decide +kernel

end Pure14L118
