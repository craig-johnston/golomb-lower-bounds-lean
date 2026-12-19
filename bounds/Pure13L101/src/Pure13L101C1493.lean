import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8528 : Forces 13 101 7 [1,0,4,0,0,0,0,0,0,3,5,2] [6] Required := by
  refine priced 18 [(1,p 0x6594d344f1483162882),(1,p 0x6534d13cd1083122082),(1,p 0x134d13cd14840e1882)] ?_
  decide +kernel

theorem step8529 : Forces 13 101 7 [1,6,4,0,0,0,0,0,0,3,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step8530 : Forces 13 101 7 [1,0,4,6,0,0,0,0,0,3,5,2] [] Required := by
  refine collision 2 4 9 12 10 ?_
  decide +kernel

theorem step8531 : Forces 13 101 7 [1,0,4,0,6,0,0,0,0,3,5,2] [] Required := by
  refine priced 10002 [(417,p 0x32caa890628d1883162882),(208,p 0x32aa288e628d14830e1882),(417,p 0x32aa288e628b14830e1882),(1041,p 0x2a8a278c628b10830e1882),(209,p 0x89e318c),(208,p 0x2239ce),(208,p 0x4210)] ?_
  decide +kernel

theorem step8532 : Forces 13 101 7 [1,0,4,0,0,6,0,0,0,3,5,2] [] Required := by
  refine priced 20 [(1,p 0x32ca641cc44d1883122082),(1,p 0x32aa641cc44d1883122082),(2,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step8533 : Forces 13 101 7 [1,0,4,0,0,0,6,0,0,3,5,2] [] Required := by
  refine priced 10004 [(278,p 0x32c98839544f1c83162882),(278,p 0x32c98839144f1883162882),(833,p 0x2a890838f34b10830e1882),(555,p 0x2a890838f34910830e1882)] ?_
  decide +kernel

theorem step85195 : Forces 13 101 10 [1,0,4,0,0,0,0,6,0,3,5,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step85196 : Forces 13 101 10 [1,9,4,0,0,0,0,6,0,3,5,2] [] Required := by
  refine collision 0 2 9 12 10 ?_
  decide +kernel

theorem step85197 : Forces 13 101 10 [1,0,4,9,0,0,0,6,0,3,5,2] [] Required := by
  refine priced 10001 [(1111,p 0x1931282289a294814a3122082),(556,p 0x29292279a294814a30e1882),(555,p 0x44d14a50a1082),(2778,p 0x79a294a)] ?_
  decide +kernel

theorem step225000 : Forces 13 101 12 [1,0,4,0,9,0,0,6,0,3,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step225001 : Forces 13 101 12 [1,11,4,0,9,0,0,6,0,3,5,2] [] Required := by
  refine priced 5 [(1,p 0x2a4a5044d18c5162106),(1,p 0x14948f3463142108),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step225002 : Forces 13 101 12 [1,0,4,11,9,0,0,6,0,3,5,2] [] Required := by
  refine priced 20 [(2,p 0xc989413447314318818c3162882),(1,p 0x264a5044f18c50e1882)] ?_
  decide +kernel

theorem step318271 : Forces 13 101 13 [1,0,4,0,9,11,0,6,0,3,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step318272 : Forces 13 101 13 [1,12,4,0,9,11,0,6,0,3,5,2] [] Required := by
  refine priced 2 [(1,p 0x525220e7122106)] ?_
  decide +kernel

theorem step318273 : Forces 13 101 13 [1,0,4,12,9,11,0,6,0,3,5,2] [] Required := by
  refine priced 10000 [(1071,p 0x1931282641cc20e5162882),(358,p 0x1294911ce60e1882)] ?_
  decide +kernel

theorem step387316 : Forces 13 101 14 [1,0,4,0,9,11,12,6,0,3,5,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387317 : Forces 13 101 14 [1,13,4,0,9,11,12,6,0,3,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step387318 : Forces 13 101 14 [1,0,4,13,9,11,12,6,0,3,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262502527122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step387319 : Forces 13 101 14 [1,0,4,0,9,11,12,6,13,3,5,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step318274 : Forces 13 101 13 [1,0,4,0,9,11,12,6,0,3,5,2] [] Required := by
  refine splitGap ?_ step387316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387317⟩, True.intro⟩, step387318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318275 : Forces 13 101 13 [1,0,4,0,9,11,0,6,12,3,5,2] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step225003 : Forces 13 101 12 [1,0,4,0,9,11,0,6,0,3,5,2] [] Required := by
  refine splitGap ?_ step318271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318272⟩, True.intro⟩, step318273⟩, True.intro⟩, True.intro⟩, step318274⟩, True.intro⟩, step318275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318276 : Forces 13 101 13 [1,0,4,0,9,0,11,6,0,3,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step318277 : Forces 13 101 13 [1,12,4,0,9,0,11,6,0,3,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step318278 : Forces 13 101 13 [1,0,4,12,9,0,11,6,0,3,5,2] [] Required := by
  refine priced 10000 [(833,p 0x64c4a0524e448314318818c3162882),(834,p 0x525218c60e1882)] ?_
  decide +kernel

theorem step387320 : Forces 13 101 14 [1,0,4,0,9,12,11,6,0,3,5,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387321 : Forces 13 101 14 [1,13,4,0,9,12,11,6,0,3,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step387322 : Forces 13 101 14 [1,0,4,13,9,12,11,6,0,3,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387323 : Forces 13 101 14 [1,0,4,0,9,12,11,6,13,3,5,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step318279 : Forces 13 101 13 [1,0,4,0,9,12,11,6,0,3,5,2] [] Required := by
  refine splitGap ?_ step387320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387321⟩, True.intro⟩, step387322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318280 : Forces 13 101 13 [1,0,4,0,9,0,11,6,12,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step225004 : Forces 13 101 12 [1,0,4,0,9,0,11,6,0,3,5,2] [] Required := by
  refine splitGap ?_ step318276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318277⟩, True.intro⟩, step318278⟩, True.intro⟩, step318279⟩, True.intro⟩, True.intro⟩, step318280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225005 : Forces 13 101 12 [1,0,4,0,9,0,0,6,11,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step146476 : Forces 13 101 11 [1,0,4,0,9,0,0,6,0,3,5,2] [] Required := by
  refine splitGap ?_ step225000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225001⟩, True.intro⟩, step225002⟩, True.intro⟩, step225003⟩, step225004⟩, True.intro⟩, step225005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85198 : Forces 13 101 10 [1,0,4,0,9,0,0,6,0,3,5,2] [] Required := by
  refine advance 9 12 ?_ step146476
  decide +kernel

theorem step85199 : Forces 13 101 10 [1,0,4,0,0,9,0,6,0,3,5,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step85200 : Forces 13 101 10 [1,0,4,0,0,0,9,6,0,3,5,2] [] Required := by
  refine priced 10 [(1,p 0x19312814939144d1483122082),(2,p 0x34b10840a1082),(1,p 0x6962108)] ?_
  decide +kernel

theorem step85201 : Forces 13 101 10 [1,0,4,0,0,0,0,6,9,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step41073 : Forces 13 101 9 [1,0,4,0,0,0,0,6,0,3,5,2] [] Required := by
  refine splitGap ?_ step85195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85196⟩, True.intro⟩, step85197⟩, step85198⟩, step85199⟩, step85200⟩, True.intro⟩, step85201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18512 : Forces 13 101 8 [1,0,4,0,0,0,0,6,0,3,5,2] [] Required := by
  refine advance 9 11 ?_ step41073
  decide +kernel

theorem step8534 : Forces 13 101 7 [1,0,4,0,0,0,0,6,0,3,5,2] [] Required := by
  refine advance 10 12 ?_ step18512
  decide +kernel

theorem step8535 : Forces 13 101 7 [1,0,4,0,0,0,0,0,6,3,5,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step3253 : Forces 13 101 6 [1,0,4,0,0,0,0,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step8528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8529⟩, True.intro⟩, step8530⟩, step8531⟩, step8532⟩, step8533⟩, step8534⟩, step8535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3254 : Forces 13 101 6 [1,0,0,4,0,0,0,0,0,3,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d34472905962882),(1,p 0x3262d46534d13c62904922082),(1,p 0x3262d44d344f34529038e1882)] ?_
  decide +kernel

theorem step18513 : Forces 13 101 8 [1,5,0,4,0,0,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step18514 : Forces 13 101 8 [1,5,7,4,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0xc98b51965755320a41051862883142),(104,p 0xc98b5196575531ca40e51862883142),(48,p 0xc98b5196575511ca40e51862883142),(19,p 0xc98b5196574511ca40e51852882942),(200,p 0xc98b51965745118a40c51852882942),(200,p 0xc98b51965545118a40c51852882942),(19,p 0xc98b5195d545118a40c51852882942),(19,p 0xc98b5195d144f18a40a51852882942),(57,p 0x3262d46574513c52902946),(38,p 0x3262d46554513c52902946),(19,p 0x3262d45554513452902946),(915,p 0x64c5a8aa289e314a)] ?_
  decide +kernel

theorem step41074 : Forces 13 101 9 [1,5,0,4,7,0,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step41075 : Forces 13 101 9 [1,5,8,4,7,0,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step41076 : Forces 13 101 9 [1,5,0,4,7,8,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8cb2a90730839441c834618830c2),(834,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step85202 : Forces 13 101 10 [1,5,0,4,7,0,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step85203 : Forces 13 101 10 [1,5,9,4,7,0,8,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step85204 : Forces 13 101 10 [1,5,0,4,7,9,8,0,0,3,0,2] [] Required := by
  refine priced 9998 [(287,p 0x3262d46592907128308414420834518828c2),(633,p 0x3262d46552507108308414420834518828c2),(114,p 0xc98b51954941c420c2c418820c2),(805,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step85205 : Forces 13 101 10 [1,5,0,4,7,0,8,9,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85206 : Forces 13 101 10 [1,5,0,4,7,0,8,0,9,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step85207 : Forces 13 101 10 [1,5,0,4,7,0,8,0,0,3,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step41077 : Forces 13 101 9 [1,5,0,4,7,0,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85203⟩, True.intro⟩, True.intro⟩, step85204⟩, True.intro⟩, step85205⟩, step85206⟩, True.intro⟩, step85207⟩, True.intro⟩
  decide +kernel

theorem step41078 : Forces 13 101 9 [1,5,0,4,7,0,0,8,0,3,0,2] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c989415448314418834618830c2),(667,p 0x64c5a8c98941544831439882c518828c2),(500,p 0x19316a1e318c)] ?_
  decide +kernel

theorem step41079 : Forces 13 101 9 [1,5,0,4,7,0,0,0,8,3,0,2] [] Required := by
  refine collision 3 5 8 10 11 ?_
  decide +kernel

theorem step41080 : Forces 13 101 9 [1,5,0,4,7,0,0,0,0,3,8,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step18515 : Forces 13 101 8 [1,5,0,4,7,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41075⟩, True.intro⟩, True.intro⟩, step41076⟩, step41077⟩, step41078⟩, step41079⟩, True.intro⟩, step41080⟩, True.intro⟩
  decide +kernel

theorem step41081 : Forces 13 101 9 [1,5,0,4,0,7,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step41082 : Forces 13 101 9 [1,5,8,4,0,7,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step41083 : Forces 13 101 9 [1,5,0,4,8,7,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8cb2a90730839441c834618830c2),(834,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step85208 : Forces 13 101 10 [1,5,0,4,0,7,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85209 : Forces 13 101 10 [1,5,9,4,0,7,8,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step85210 : Forces 13 101 10 [1,5,0,4,9,7,8,0,0,3,0,2] [] Required := by
  refine priced 10003 [(455,p 0x3262d4659290714830841442083c618830c2),(454,p 0xc98b51954841c420c2c418820c2),(909,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step146477 : Forces 13 101 11 [1,5,0,4,0,7,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146478 : Forces 13 101 11 [1,5,10,4,0,7,8,9,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step146479 : Forces 13 101 11 [1,5,0,4,10,7,8,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step146480 : Forces 13 101 11 [1,5,0,4,0,7,8,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146481 : Forces 13 101 11 [1,5,0,4,0,7,8,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step85211 : Forces 13 101 10 [1,5,0,4,0,7,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146478⟩, True.intro⟩, step146479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146480⟩, True.intro⟩, step146481⟩, True.intro⟩
  decide +kernel

theorem step85212 : Forces 13 101 10 [1,5,0,4,0,7,8,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step146482 : Forces 13 101 11 [1,5,0,4,0,7,8,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step146483 : Forces 13 101 11 [1,5,10,4,0,7,8,0,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146484 : Forces 13 101 11 [1,5,0,4,10,7,8,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step387324 : Forces 13 101 14 [1,5,0,4,0,7,8,10,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387325 : Forces 13 101 14 [1,5,13,4,0,7,8,10,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step448199 : Forces 13 101 17 [1,5,0,4,13,7,8,10,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448200 : Forces 13 101 17 [1,5,16,4,13,7,8,10,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step448201 : Forces 13 101 17 [1,5,0,4,13,7,8,10,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step441165 : Forces 13 101 16 [1,5,0,4,13,7,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step448199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424038 : Forces 13 101 15 [1,5,0,4,13,7,8,10,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step441165
  decide +kernel

theorem step387326 : Forces 13 101 14 [1,5,0,4,13,7,8,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424038
  decide +kernel

theorem step387327 : Forces 13 101 14 [1,5,0,4,0,7,8,10,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step318281 : Forces 13 101 13 [1,5,0,4,0,7,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step387324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387325⟩, True.intro⟩, step387326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225006 : Forces 13 101 12 [1,5,0,4,0,7,8,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318281
  decide +kernel

theorem step146485 : Forces 13 101 11 [1,5,0,4,0,7,8,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225006
  decide +kernel

theorem step146486 : Forces 13 101 11 [1,5,0,4,0,7,8,0,10,3,9,2] [] Required := by
  refine priced 10002 [(1250,p 0x2a520e21061e314824418820c2),(417,p 0x1321071e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step85213 : Forces 13 101 10 [1,5,0,4,0,7,8,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step146482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146483⟩, True.intro⟩, step146484⟩, True.intro⟩, True.intro⟩, step146485⟩, step146486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41084 : Forces 13 101 9 [1,5,0,4,0,7,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85209⟩, True.intro⟩, step85210⟩, True.intro⟩, True.intro⟩, step85211⟩, step85212⟩, True.intro⟩, step85213⟩, True.intro⟩
  decide +kernel

theorem step85214 : Forces 13 101 10 [1,5,0,4,0,7,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85215 : Forces 13 101 10 [1,5,9,4,0,7,0,8,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step85216 : Forces 13 101 10 [1,5,0,4,9,7,0,8,0,3,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step146487 : Forces 13 101 11 [1,5,0,4,0,7,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146488 : Forces 13 101 11 [1,5,10,4,0,7,9,8,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step146489 : Forces 13 101 11 [1,5,0,4,10,7,9,8,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step146490 : Forces 13 101 11 [1,5,0,4,0,7,9,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step225007 : Forces 13 101 12 [1,5,0,4,0,7,9,8,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step225008 : Forces 13 101 12 [1,5,11,4,0,7,9,8,0,3,10,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step225009 : Forces 13 101 12 [1,5,0,4,11,7,9,8,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step225010 : Forces 13 101 12 [1,5,0,4,0,7,9,8,11,3,10,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step146491 : Forces 13 101 11 [1,5,0,4,0,7,9,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step225007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225008⟩, True.intro⟩, step225009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85217 : Forces 13 101 10 [1,5,0,4,0,7,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146488⟩, True.intro⟩, step146489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146490⟩, True.intro⟩, step146491⟩, True.intro⟩
  decide +kernel

theorem step85218 : Forces 13 101 10 [1,5,0,4,0,7,0,8,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146492 : Forces 13 101 11 [1,5,0,4,0,7,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146493 : Forces 13 101 11 [1,5,10,4,0,7,0,8,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146494 : Forces 13 101 11 [1,5,0,4,10,7,0,8,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step387328 : Forces 13 101 14 [1,5,0,4,0,7,10,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387329 : Forces 13 101 14 [1,5,13,4,0,7,10,8,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step387330 : Forces 13 101 14 [1,5,0,4,13,7,10,8,0,3,9,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step387331 : Forces 13 101 14 [1,5,0,4,0,7,10,8,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step318282 : Forces 13 101 13 [1,5,0,4,0,7,10,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step387328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387329⟩, True.intro⟩, step387330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225011 : Forces 13 101 12 [1,5,0,4,0,7,10,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318282
  decide +kernel

theorem step146495 : Forces 13 101 11 [1,5,0,4,0,7,10,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225011
  decide +kernel

theorem step146496 : Forces 13 101 11 [1,5,0,4,0,7,0,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85219 : Forces 13 101 10 [1,5,0,4,0,7,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step146492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146493⟩, True.intro⟩, step146494⟩, True.intro⟩, step146495⟩, True.intro⟩, step146496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41085 : Forces 13 101 9 [1,5,0,4,0,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85215⟩, True.intro⟩, step85216⟩, True.intro⟩, step85217⟩, True.intro⟩, step85218⟩, True.intro⟩, step85219⟩, True.intro⟩
  decide +kernel

theorem step41086 : Forces 13 101 9 [1,5,0,4,0,7,0,0,8,3,0,2] [] Required := by
  refine priced 10001 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d255120e61e314824418820c2),(312,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step85220 : Forces 13 101 10 [1,5,0,4,0,7,0,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85221 : Forces 13 101 10 [1,5,9,4,0,7,0,0,0,3,8,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step85222 : Forces 13 101 10 [1,5,0,4,9,7,0,0,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step318283 : Forces 13 101 13 [1,5,0,4,0,7,9,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step318284 : Forces 13 101 13 [1,5,12,4,0,7,9,0,0,3,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step318285 : Forces 13 101 13 [1,5,0,4,12,7,9,0,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step424039 : Forces 13 101 15 [1,5,0,4,0,7,9,12,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424040 : Forces 13 101 15 [1,5,14,4,0,7,9,12,0,3,8,2] [] Required := by
  refine priced 5 [(1,p 0x1925281e3148)] ?_
  decide +kernel

theorem step424041 : Forces 13 101 15 [1,5,0,4,14,7,9,12,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step441166 : Forces 13 101 16 [1,5,0,4,0,7,9,12,14,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441167 : Forces 13 101 16 [1,5,15,4,0,7,9,12,14,3,8,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step441168 : Forces 13 101 16 [1,5,0,4,15,7,9,12,14,3,8,2] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step424042 : Forces 13 101 15 [1,5,0,4,0,7,9,12,14,3,8,2] [] Required := by
  refine splitGap ?_ step441166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441167⟩, True.intro⟩, step441168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387332 : Forces 13 101 14 [1,5,0,4,0,7,9,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step424039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424040⟩, True.intro⟩, step424041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318286 : Forces 13 101 13 [1,5,0,4,0,7,9,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387332
  decide +kernel

theorem step318287 : Forces 13 101 13 [1,5,0,4,0,7,9,0,12,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step225012 : Forces 13 101 12 [1,5,0,4,0,7,9,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318284⟩, True.intro⟩, step318285⟩, True.intro⟩, True.intro⟩, step318286⟩, step318287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146497 : Forces 13 101 11 [1,5,0,4,0,7,9,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225012
  decide +kernel

theorem step85223 : Forces 13 101 10 [1,5,0,4,0,7,9,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146497
  decide +kernel

theorem step318288 : Forces 13 101 13 [1,5,0,4,0,7,0,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318289 : Forces 13 101 13 [1,5,12,4,0,7,0,9,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step424043 : Forces 13 101 15 [1,5,0,4,12,7,0,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424044 : Forces 13 101 15 [1,5,14,4,12,7,0,9,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step424045 : Forces 13 101 15 [1,5,0,4,12,7,14,9,0,3,8,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step424046 : Forces 13 101 15 [1,5,0,4,12,7,0,9,14,3,8,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step387333 : Forces 13 101 14 [1,5,0,4,12,7,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step424043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424045⟩, True.intro⟩, step424046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318290 : Forces 13 101 13 [1,5,0,4,12,7,0,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387333
  decide +kernel

theorem step424047 : Forces 13 101 15 [1,5,0,4,0,7,12,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424048 : Forces 13 101 15 [1,5,14,4,0,7,12,9,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step424049 : Forces 13 101 15 [1,5,0,4,14,7,12,9,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424050 : Forces 13 101 15 [1,5,0,4,0,7,12,9,14,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step387334 : Forces 13 101 14 [1,5,0,4,0,7,12,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step424047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424048⟩, True.intro⟩, step424049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318291 : Forces 13 101 13 [1,5,0,4,0,7,12,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387334
  decide +kernel

theorem step318292 : Forces 13 101 13 [1,5,0,4,0,7,0,9,12,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step225013 : Forces 13 101 12 [1,5,0,4,0,7,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318289⟩, True.intro⟩, step318290⟩, True.intro⟩, step318291⟩, True.intro⟩, step318292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146498 : Forces 13 101 11 [1,5,0,4,0,7,0,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225013
  decide +kernel

theorem step85224 : Forces 13 101 10 [1,5,0,4,0,7,0,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146498
  decide +kernel

theorem step85225 : Forces 13 101 10 [1,5,0,4,0,7,0,0,9,3,8,2] [] Required := by
  refine priced 25 [(1,p 0x65524e61e39482c418820c2),(3,p 0x5531ce61e314824418820c2),(1,p 0x739c294a),(2,p 0x294a)] ?_
  decide +kernel

theorem step41087 : Forces 13 101 9 [1,5,0,4,0,7,0,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85221⟩, True.intro⟩, step85222⟩, True.intro⟩, step85223⟩, step85224⟩, step85225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18516 : Forces 13 101 8 [1,5,0,4,0,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41082⟩, True.intro⟩, step41083⟩, True.intro⟩, step41084⟩, step41085⟩, step41086⟩, True.intro⟩, step41087⟩, True.intro⟩
  decide +kernel

end Pure13L101
