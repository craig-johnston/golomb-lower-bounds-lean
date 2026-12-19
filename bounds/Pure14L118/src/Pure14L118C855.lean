import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39142 : Forces 14 118 11 [1,6,0,0,8,0,4,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39143 : Forces 14 118 11 [1,6,10,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 9999 [(588,p 0x36daa4a0e44831468a41852082902),(392,p 0xdaa990838f1cc5162106),(785,p 0x2a9a2420e3c63142908),(1176,p 0xaa689083863182108),(784,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step74634 : Forces 14 118 12 [1,6,0,10,8,0,4,0,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74635 : Forces 14 118 12 [1,6,11,10,8,0,4,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step74636 : Forces 14 118 12 [1,6,0,10,8,11,4,0,0,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6a928389418420a2c518828c2),(1,p 0x55344841c18c6)] ?_
  decide +kernel

theorem step74637 : Forces 14 118 12 [1,6,0,10,8,0,4,11,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step155135 : Forces 14 118 14 [1,6,0,10,8,0,4,0,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step155136 : Forces 14 118 14 [1,6,13,10,8,0,4,0,11,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step155137 : Forces 14 118 14 [1,6,0,10,8,13,4,0,11,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x529444841c18c6)] ?_
  decide +kernel

theorem step179396 : Forces 14 118 16 [1,6,0,10,8,0,4,13,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step184186 : Forces 14 118 17 [1,6,15,10,8,0,4,13,11,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step184187 : Forces 14 118 17 [1,6,15,10,8,16,4,13,11,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step184188 : Forces 14 118 17 [1,6,15,10,8,0,4,13,11,16,9,3,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step179397 : Forces 14 118 16 [1,6,15,10,8,0,4,13,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step184186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179398 : Forces 14 118 16 [1,6,0,10,8,15,4,13,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step179399 : Forces 14 118 16 [1,6,0,10,8,0,4,13,11,15,9,3,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step170922 : Forces 14 118 15 [1,6,0,10,8,0,4,13,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step179396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179397⟩, True.intro⟩, True.intro⟩, step179398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155138 : Forces 14 118 14 [1,6,0,10,8,0,4,13,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170922
  decide +kernel

theorem step155139 : Forces 14 118 14 [1,6,0,10,8,0,4,0,11,13,9,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step122198 : Forces 14 118 13 [1,6,0,10,8,0,4,0,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step155135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155136⟩, True.intro⟩, True.intro⟩, step155137⟩, True.intro⟩, step155138⟩, True.intro⟩, step155139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74638 : Forces 14 118 12 [1,6,0,10,8,0,4,0,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step122198
  decide +kernel

theorem step74639 : Forces 14 118 12 [1,6,0,10,8,0,4,0,0,11,9,3,2] [] Required := by
  refine priced 10 [(1,p 0xdaa520e44831439882c518828c2),(1,p 0x26890838731818c6)] ?_
  decide +kernel

theorem step39144 : Forces 14 118 11 [1,6,0,10,8,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step74634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74635⟩, True.intro⟩, True.intro⟩, step74636⟩, True.intro⟩, step74637⟩, step74638⟩, step74639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39145 : Forces 14 118 11 [1,6,0,0,8,10,4,0,0,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step39146 : Forces 14 118 11 [1,6,0,0,8,0,4,10,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step74640 : Forces 14 118 12 [1,6,0,0,8,0,4,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step74641 : Forces 14 118 12 [1,6,11,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x1b2d49264a0e3c731458a41842082102),(2,p 0xa52889083873182108)] ?_
  decide +kernel

theorem step155140 : Forces 14 118 14 [1,6,0,11,8,0,4,0,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step155141 : Forces 14 118 14 [1,6,13,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step179400 : Forces 14 118 16 [1,6,0,11,8,13,4,0,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179401 : Forces 14 118 16 [1,6,15,11,8,13,4,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step179402 : Forces 14 118 16 [1,6,0,11,8,13,4,15,10,0,9,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step179403 : Forces 14 118 16 [1,6,0,11,8,13,4,0,10,15,9,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step170923 : Forces 14 118 15 [1,6,0,11,8,13,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step179400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179402⟩, True.intro⟩, step179403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155142 : Forces 14 118 14 [1,6,0,11,8,13,4,0,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170923
  decide +kernel

theorem step179404 : Forces 14 118 16 [1,6,0,11,8,0,4,13,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step184189 : Forces 14 118 17 [1,6,15,11,8,0,4,13,10,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step184190 : Forces 14 118 17 [1,6,15,11,8,16,4,13,10,0,9,3,2] [] Required := by
  refine collision 0 4 5 8 33 ?_
  decide +kernel

theorem step184191 : Forces 14 118 17 [1,6,15,11,8,0,4,13,10,16,9,3,2] [] Required := by
  refine collision 1 5 8 13 40 ?_
  decide +kernel

theorem step179405 : Forces 14 118 16 [1,6,15,11,8,0,4,13,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step184189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179406 : Forces 14 118 16 [1,6,0,11,8,15,4,13,10,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step179407 : Forces 14 118 16 [1,6,0,11,8,0,4,13,10,15,9,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step170924 : Forces 14 118 15 [1,6,0,11,8,0,4,13,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step179404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179405⟩, True.intro⟩, True.intro⟩, step179406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155143 : Forces 14 118 14 [1,6,0,11,8,0,4,13,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170924
  decide +kernel

theorem step155144 : Forces 14 118 14 [1,6,0,11,8,0,4,0,10,13,9,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step122199 : Forces 14 118 13 [1,6,0,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step155140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155141⟩, True.intro⟩, True.intro⟩, step155142⟩, True.intro⟩, step155143⟩, True.intro⟩, step155144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74642 : Forces 14 118 12 [1,6,0,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step122199
  decide +kernel

theorem step74643 : Forces 14 118 12 [1,6,0,0,8,11,4,0,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step74644 : Forces 14 118 12 [1,6,0,0,8,0,4,11,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step74645 : Forces 14 118 12 [1,6,0,0,8,0,4,0,10,11,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c990628f2c518828c2),(357,p 0x4c941c88e628b24418820c2),(358,p 0x4c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step39147 : Forces 14 118 11 [1,6,0,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step74640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74641⟩, step74642⟩, True.intro⟩, step74643⟩, True.intro⟩, step74644⟩, True.intro⟩, step74645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39148 : Forces 14 118 11 [1,6,0,0,8,0,4,0,0,10,9,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21043 : Forces 14 118 10 [1,6,0,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step39142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39143⟩, step39144⟩, True.intro⟩, step39145⟩, True.intro⟩, step39146⟩, step39147⟩, step39148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21044 : Forces 14 118 10 [1,6,0,0,0,8,4,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step39149 : Forces 14 118 11 [1,6,9,0,0,8,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step39150 : Forces 14 118 11 [1,6,9,10,0,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b6d54c941c420c3c62902946),(1,p 0xdaeaa64a0e21061e2948)] ?_
  decide +kernel

theorem step39151 : Forces 14 118 11 [1,6,9,0,10,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x6db6d5290714830941488e41872083902),(1818,p 0x1b55544841c2108),(454,p 0x1755344841c2108),(455,p 0x2a4a52)] ?_
  decide +kernel

theorem step39152 : Forces 14 118 11 [1,6,9,0,0,8,4,10,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step74646 : Forces 14 118 12 [1,6,9,0,0,8,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step74647 : Forces 14 118 12 [1,6,9,11,0,8,4,0,10,0,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x36d9aa49529071283111ca40e51852882942),(1250,p 0x6d92949264a0e21061e2948),(833,p 0x5294)] ?_
  decide +kernel

theorem step155145 : Forces 14 118 14 [1,6,9,0,11,8,4,0,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step155146 : Forces 14 118 14 [1,6,9,13,11,8,4,0,10,0,0,3,2] [] Required := by
  refine priced 10001 [(376,p 0x1b6cd524b948389418420a),(422,p 0x1b6cc524a948389418420a),(94,p 0xdb65a924c941c420c),(235,p 0xdb252924c941c420c),(141,p 0xdae52924c841c420c),(47,p 0x1b294a26420e),(93,p 0x6ca5284210),(47,p 0x5ad6)] ?_
  decide +kernel

theorem step155147 : Forces 14 118 14 [1,6,9,0,11,8,4,13,10,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step155148 : Forces 14 118 14 [1,6,9,0,11,8,4,0,10,13,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155149 : Forces 14 118 14 [1,6,9,0,11,8,4,0,10,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122200 : Forces 14 118 13 [1,6,9,0,11,8,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step155145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155147⟩, True.intro⟩, step155148⟩, step155149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74648 : Forces 14 118 12 [1,6,9,0,11,8,4,0,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122200
  decide +kernel

theorem step74649 : Forces 14 118 12 [1,6,9,0,0,8,4,11,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step155150 : Forces 14 118 14 [1,6,9,0,0,8,4,0,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170925 : Forces 14 118 15 [1,6,9,13,0,8,4,0,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170926 : Forces 14 118 15 [1,6,9,13,14,8,4,0,10,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step170927 : Forces 14 118 15 [1,6,9,13,0,8,4,14,10,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step170928 : Forces 14 118 15 [1,6,9,13,0,8,4,0,10,11,14,3,2] [] Required := by
  refine collision 1 4 9 12 28 ?_
  decide +kernel

theorem step155151 : Forces 14 118 14 [1,6,9,13,0,8,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step170925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170926⟩, True.intro⟩, True.intro⟩, step170927⟩, True.intro⟩, True.intro⟩, step170928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155152 : Forces 14 118 14 [1,6,9,0,13,8,4,0,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step155153 : Forces 14 118 14 [1,6,9,0,0,8,4,13,10,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step155154 : Forces 14 118 14 [1,6,9,0,0,8,4,0,10,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122201 : Forces 14 118 13 [1,6,9,0,0,8,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step155150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155151⟩, step155152⟩, True.intro⟩, True.intro⟩, step155153⟩, True.intro⟩, True.intro⟩, step155154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74650 : Forces 14 118 12 [1,6,9,0,0,8,4,0,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122201
  decide +kernel

theorem step74651 : Forces 14 118 12 [1,6,9,0,0,8,4,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39153 : Forces 14 118 11 [1,6,9,0,0,8,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74647⟩, step74648⟩, True.intro⟩, True.intro⟩, step74649⟩, True.intro⟩, step74650⟩, step74651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74652 : Forces 14 118 12 [1,6,9,0,0,8,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step74653 : Forces 14 118 12 [1,6,9,11,0,8,4,0,0,10,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xd9ab5154c941c420c3c62902946),(1,p 0x6cc5a8aa64a0e21061e2948),(1,p 0x4c8420294a),(2,p 0x4a52)] ?_
  decide +kernel

theorem step155155 : Forces 14 118 14 [1,6,9,0,11,8,4,0,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step155156 : Forces 14 118 14 [1,6,9,13,11,8,4,0,0,10,0,3,2] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step155157 : Forces 14 118 14 [1,6,9,0,11,8,4,13,0,10,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x18b5894a42108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step155158 : Forces 14 118 14 [1,6,9,0,11,8,4,0,13,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155159 : Forces 14 118 14 [1,6,9,0,11,8,4,0,0,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122202 : Forces 14 118 13 [1,6,9,0,11,8,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step155155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155157⟩, step155158⟩, True.intro⟩, step155159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74654 : Forces 14 118 12 [1,6,9,0,11,8,4,0,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122202
  decide +kernel

theorem step74655 : Forces 14 118 12 [1,6,9,0,0,8,4,11,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step155160 : Forces 14 118 14 [1,6,9,0,0,8,4,0,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170929 : Forces 14 118 15 [1,6,9,13,0,8,4,0,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170930 : Forces 14 118 15 [1,6,9,13,14,8,4,0,11,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step170931 : Forces 14 118 15 [1,6,9,13,0,8,4,14,11,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step170932 : Forces 14 118 15 [1,6,9,13,0,8,4,0,11,10,14,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step155161 : Forces 14 118 14 [1,6,9,13,0,8,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step170929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170930⟩, True.intro⟩, True.intro⟩, step170931⟩, True.intro⟩, True.intro⟩, step170932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155162 : Forces 14 118 14 [1,6,9,0,13,8,4,0,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step155163 : Forces 14 118 14 [1,6,9,0,0,8,4,13,11,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step155164 : Forces 14 118 14 [1,6,9,0,0,8,4,0,11,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122203 : Forces 14 118 13 [1,6,9,0,0,8,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step155160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155161⟩, step155162⟩, True.intro⟩, True.intro⟩, step155163⟩, True.intro⟩, True.intro⟩, step155164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74656 : Forces 14 118 12 [1,6,9,0,0,8,4,0,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122203
  decide +kernel

theorem step74657 : Forces 14 118 12 [1,6,9,0,0,8,4,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39154 : Forces 14 118 11 [1,6,9,0,0,8,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74653⟩, step74654⟩, True.intro⟩, True.intro⟩, step74655⟩, step74656⟩, True.intro⟩, step74657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39155 : Forces 14 118 11 [1,6,9,0,0,8,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21045 : Forces 14 118 10 [1,6,9,0,0,8,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39150⟩, step39151⟩, True.intro⟩, True.intro⟩, step39152⟩, step39153⟩, step39154⟩, step39155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39156 : Forces 14 118 11 [1,6,0,9,0,8,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step39157 : Forces 14 118 11 [1,6,10,9,0,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(208,p 0x1b6d554941c420c3c62902946),(834,p 0x1b6d54c941c420c3c62902946),(208,p 0xdb6aa64a0e21061e3148),(625,p 0xdaaaa64a0e21061e2948),(208,p 0x1b55344841c294a),(2084,p 0x2a4a52)] ?_
  decide +kernel

theorem step39158 : Forces 14 118 11 [1,6,0,9,10,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(139,p 0x6db6d5290712830941442083c618830c2),(139,p 0x36db6a948389418420a34518828c2),(278,p 0x36db6a948389418420a2c418820c2),(138,p 0x36db6a928389418420a2c418820c2),(417,p 0x36dae9928389418420a2c418820c2),(139,p 0x1b6d54c941c420c2c418820c2)] ?_
  decide +kernel

theorem step39159 : Forces 14 118 11 [1,6,0,9,0,8,4,10,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step74658 : Forces 14 118 12 [1,6,0,9,0,8,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155165 : Forces 14 118 14 [1,6,11,9,0,8,4,0,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step155166 : Forces 14 118 14 [1,6,11,9,13,8,4,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step155167 : Forces 14 118 14 [1,6,11,9,0,8,4,13,10,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step170933 : Forces 14 118 15 [1,6,11,9,0,8,4,0,10,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170934 : Forces 14 118 15 [1,6,11,9,14,8,4,0,10,13,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step170935 : Forces 14 118 15 [1,6,11,9,0,8,4,14,10,13,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step170936 : Forces 14 118 15 [1,6,11,9,0,8,4,0,10,13,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155168 : Forces 14 118 14 [1,6,11,9,0,8,4,0,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step170933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170934⟩, True.intro⟩, True.intro⟩, step170935⟩, True.intro⟩, True.intro⟩, step170936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155169 : Forces 14 118 14 [1,6,11,9,0,8,4,0,10,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122204 : Forces 14 118 13 [1,6,11,9,0,8,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step155165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155166⟩, True.intro⟩, True.intro⟩, step155167⟩, True.intro⟩, step155168⟩, step155169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74659 : Forces 14 118 12 [1,6,11,9,0,8,4,0,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122204
  decide +kernel

theorem step74660 : Forces 14 118 12 [1,6,0,9,11,8,4,0,10,0,0,3,2] [] Required := by
  refine priced 10000 [(256,p 0x36d9aa4952907128309414420834518828c2),(257,p 0x36d9aa4952907128308414420834518828c2),(256,p 0x1b6cd524a928389418420a2c418820c2),(513,p 0xdb652924c941c420c24418820c2)] ?_
  decide +kernel

theorem step74661 : Forces 14 118 12 [1,6,0,9,0,8,4,11,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6529229481e394824418820c2)] ?_
  decide +kernel

theorem step155170 : Forces 14 118 14 [1,6,0,9,0,8,4,0,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step170937 : Forces 14 118 15 [1,6,13,9,0,8,4,0,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170938 : Forces 14 118 15 [1,6,13,9,14,8,4,0,10,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step170939 : Forces 14 118 15 [1,6,13,9,0,8,4,14,10,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step170940 : Forces 14 118 15 [1,6,13,9,0,8,4,0,10,11,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step155171 : Forces 14 118 14 [1,6,13,9,0,8,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step170937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170938⟩, True.intro⟩, True.intro⟩, step170939⟩, True.intro⟩, True.intro⟩, step170940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155172 : Forces 14 118 14 [1,6,0,9,13,8,4,0,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step155173 : Forces 14 118 14 [1,6,0,9,0,8,4,13,10,11,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step155174 : Forces 14 118 14 [1,6,0,9,0,8,4,0,10,11,13,3,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e39482c418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step122205 : Forces 14 118 13 [1,6,0,9,0,8,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step155170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155171⟩, True.intro⟩, step155172⟩, True.intro⟩, True.intro⟩, step155173⟩, True.intro⟩, True.intro⟩, step155174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74662 : Forces 14 118 12 [1,6,0,9,0,8,4,0,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122205
  decide +kernel

theorem step74663 : Forces 14 118 12 [1,6,0,9,0,8,4,0,10,0,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step39160 : Forces 14 118 11 [1,6,0,9,0,8,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74659⟩, True.intro⟩, step74660⟩, True.intro⟩, True.intro⟩, step74661⟩, True.intro⟩, step74662⟩, step74663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74664 : Forces 14 118 12 [1,6,0,9,0,8,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step74665 : Forces 14 118 12 [1,6,11,9,0,8,4,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ab51554941c420c3c72902946),(834,p 0x6cd5a8aa64a0e21061e3148),(833,p 0x264210),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step74666 : Forces 14 118 12 [1,6,0,9,11,8,4,0,0,10,0,3,2] [] Required := by
  refine priced 9999 [(193,p 0x366ad46d52907128308414420834518828c2),(290,p 0x1b356a36a948389418420a34518828c2),(193,p 0x1b356a36a948389418420a2c418820c2),(49,p 0xd9ab51b54941c420c2c418820c2),(531,p 0xd9ab51554941c420c24418820c2),(48,p 0xd9ab5154c941c420c24418820c2)] ?_
  decide +kernel

theorem step74667 : Forces 14 118 12 [1,6,0,9,0,8,4,11,0,10,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step155175 : Forces 14 118 14 [1,6,0,9,0,8,4,0,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step170941 : Forces 14 118 15 [1,6,13,9,0,8,4,0,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170942 : Forces 14 118 15 [1,6,13,9,14,8,4,0,11,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step170943 : Forces 14 118 15 [1,6,13,9,0,8,4,14,11,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step170944 : Forces 14 118 15 [1,6,13,9,0,8,4,0,11,10,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step155176 : Forces 14 118 14 [1,6,13,9,0,8,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step170941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170942⟩, True.intro⟩, True.intro⟩, step170943⟩, True.intro⟩, True.intro⟩, step170944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155177 : Forces 14 118 14 [1,6,0,9,13,8,4,0,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step155178 : Forces 14 118 14 [1,6,0,9,0,8,4,13,11,10,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step155179 : Forces 14 118 14 [1,6,0,9,0,8,4,0,11,10,13,3,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e39482c418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step122206 : Forces 14 118 13 [1,6,0,9,0,8,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step155175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155176⟩, True.intro⟩, step155177⟩, True.intro⟩, True.intro⟩, step155178⟩, True.intro⟩, True.intro⟩, step155179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74668 : Forces 14 118 12 [1,6,0,9,0,8,4,0,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122206
  decide +kernel

theorem step74669 : Forces 14 118 12 [1,6,0,9,0,8,4,0,0,10,11,3,2] [] Required := by
  refine priced 10001 [(423,p 0xdaa4a0e25062239482c418820c2),(140,p 0xdaa4a0e21061e394824418820c2),(282,p 0xbaa4a0e21061e314824418820c2),(282,p 0xaaa4a0e21061e314824418820c2),(141,p 0xaa64a0e21061e314824418820c2),(281,p 0xaa6420e21061e314824318818c2),(282,p 0x1544841c394a1c318818c2)] ?_
  decide +kernel

theorem step39161 : Forces 14 118 11 [1,6,0,9,0,8,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74665⟩, True.intro⟩, step74666⟩, True.intro⟩, True.intro⟩, step74667⟩, step74668⟩, True.intro⟩, step74669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39162 : Forces 14 118 11 [1,6,0,9,0,8,4,0,0,0,10,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36ba64a0e25061e394824418820c2),(769,p 0x36aa64a0e21061e314824418820c2),(770,p 0x2a990840629418c6),(769,p 0xaa64210)] ?_
  decide +kernel

theorem step21046 : Forces 14 118 10 [1,6,0,9,0,8,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39157⟩, True.intro⟩, step39158⟩, True.intro⟩, True.intro⟩, step39159⟩, step39160⟩, step39161⟩, step39162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39163 : Forces 14 118 11 [1,6,0,0,9,8,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step39164 : Forces 14 118 11 [1,6,10,0,9,8,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step39165 : Forces 14 118 11 [1,6,0,10,9,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(139,p 0x6db6d5290712830941442083c618830c2),(139,p 0x36db6a948389418420a34518828c2),(278,p 0x36db6a948389418420a2c418820c2),(138,p 0x36db6a928389418420a2c418820c2),(417,p 0x36dae9928389418420a2c418820c2),(139,p 0x1b6d54c941c420c2c418820c2)] ?_
  decide +kernel

theorem step39166 : Forces 14 118 11 [1,6,0,0,9,8,4,10,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step74670 : Forces 14 118 12 [1,6,0,0,9,8,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step74671 : Forces 14 118 12 [1,6,11,0,9,8,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step74672 : Forces 14 118 12 [1,6,0,11,9,8,4,0,10,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step74673 : Forces 14 118 12 [1,6,0,0,9,8,4,11,10,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step74674 : Forces 14 118 12 [1,6,0,0,9,8,4,0,10,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step74675 : Forces 14 118 12 [1,6,0,0,9,8,4,0,10,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step39167 : Forces 14 118 11 [1,6,0,0,9,8,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74671⟩, step74672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74673⟩, True.intro⟩, step74674⟩, step74675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74676 : Forces 14 118 12 [1,6,0,0,9,8,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step74677 : Forces 14 118 12 [1,6,11,0,9,8,4,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step74678 : Forces 14 118 12 [1,6,0,11,9,8,4,0,0,10,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a36a948389418420a34518828c2),(417,p 0x1b356a2a9928388418420a24318818c2)] ?_
  decide +kernel

theorem step74679 : Forces 14 118 12 [1,6,0,0,9,8,4,11,0,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step74680 : Forces 14 118 12 [1,6,0,0,9,8,4,0,11,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step74681 : Forces 14 118 12 [1,6,0,0,9,8,4,0,0,10,11,3,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step39168 : Forces 14 118 11 [1,6,0,0,9,8,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74677⟩, step74678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74679⟩, step74680⟩, True.intro⟩, step74681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39169 : Forces 14 118 11 [1,6,0,0,9,8,4,0,0,0,10,3,2] [] Required := by
  refine priced 10000 [(789,p 0x1b653250710830f2c418820c2),(264,p 0xdaa890838b24318818c2),(263,p 0xba689083891c318818c2),(2368,p 0x154d121071218c6),(263,p 0x55321081218c6)] ?_
  decide +kernel

theorem step21047 : Forces 14 118 10 [1,6,0,0,9,8,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39164⟩, step39165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39166⟩, step39167⟩, step39168⟩, step39169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21048 : Forces 14 118 10 [1,6,0,0,0,8,4,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(244,p 0xdb6b94940a49c4a4c44f2c418820c2),(244,p 0xdb6a94940a49c4a4c44f2c418820c2),(244,p 0xdb6a94940a49c4a4c44d24418820c2),(488,p 0x6db54a4a04a4e3cd24418820c2),(487,p 0x6d75494a04a4e3cb24318818c2),(244,p 0x195494a459218c6)] ?_
  decide +kernel

end Pure14L118
