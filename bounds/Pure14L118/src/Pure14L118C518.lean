import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32981 : Forces 14 118 11 [1,3,0,9,0,0,0,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step32982 : Forces 14 118 11 [1,3,10,9,0,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step62832 : Forces 14 118 12 [1,3,0,9,10,0,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step62833 : Forces 14 118 12 [1,3,11,9,10,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109043 : Forces 14 118 13 [1,3,0,9,10,11,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step109044 : Forces 14 118 13 [1,3,12,9,10,11,0,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step148167 : Forces 14 118 14 [1,3,0,9,10,11,12,8,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148168 : Forces 14 118 14 [1,3,13,9,10,11,12,8,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step148169 : Forces 14 118 14 [1,3,0,9,10,11,12,8,6,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step148170 : Forces 14 118 14 [1,3,0,9,10,11,12,8,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step109045 : Forces 14 118 13 [1,3,0,9,10,11,12,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148169⟩, step148170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109046 : Forces 14 118 13 [1,3,0,9,10,11,0,8,6,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step109047 : Forces 14 118 13 [1,3,0,9,10,11,0,8,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62834 : Forces 14 118 12 [1,3,0,9,10,11,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109045⟩, True.intro⟩, True.intro⟩, step109046⟩, step109047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62835 : Forces 14 118 12 [1,3,0,9,10,0,11,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step62836 : Forces 14 118 12 [1,3,0,9,10,0,0,8,6,11,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step109048 : Forces 14 118 13 [1,3,0,9,10,0,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step109049 : Forces 14 118 13 [1,3,12,9,10,0,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148171 : Forces 14 118 14 [1,3,0,9,10,12,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148172 : Forces 14 118 14 [1,3,13,9,10,12,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step177093 : Forces 14 118 16 [1,3,0,9,10,12,13,8,6,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177094 : Forces 14 118 16 [1,3,15,9,10,12,13,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step177095 : Forces 14 118 16 [1,3,0,9,10,12,13,8,6,15,11,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step167075 : Forces 14 118 15 [1,3,0,9,10,12,13,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step177093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148173 : Forces 14 118 14 [1,3,0,9,10,12,13,8,6,0,11,5,2] [] Required := by
  refine advance 7 9 ?_ step167075
  decide +kernel

theorem step148174 : Forces 14 118 14 [1,3,0,9,10,12,0,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step109050 : Forces 14 118 13 [1,3,0,9,10,12,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148173⟩, True.intro⟩, True.intro⟩, step148174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148175 : Forces 14 118 14 [1,3,0,9,10,0,12,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148176 : Forces 14 118 14 [1,3,13,9,10,0,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step177096 : Forces 14 118 16 [1,3,0,9,10,13,12,8,6,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177097 : Forces 14 118 16 [1,3,15,9,10,13,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step177098 : Forces 14 118 16 [1,3,0,9,10,13,12,8,6,15,11,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step167076 : Forces 14 118 15 [1,3,0,9,10,13,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step177096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148177 : Forces 14 118 14 [1,3,0,9,10,13,12,8,6,0,11,5,2] [] Required := by
  refine advance 7 9 ?_ step167076
  decide +kernel

theorem step148178 : Forces 14 118 14 [1,3,0,9,10,0,12,8,6,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step109051 : Forces 14 118 13 [1,3,0,9,10,0,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148176⟩, True.intro⟩, True.intro⟩, step148177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109052 : Forces 14 118 13 [1,3,0,9,10,0,0,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62837 : Forces 14 118 12 [1,3,0,9,10,0,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step109048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109049⟩, True.intro⟩, True.intro⟩, step109050⟩, step109051⟩, True.intro⟩, True.intro⟩, step109052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32983 : Forces 14 118 11 [1,3,0,9,10,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62833⟩, True.intro⟩, True.intro⟩, step62834⟩, step62835⟩, True.intro⟩, True.intro⟩, step62836⟩, step62837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62838 : Forces 14 118 12 [1,3,0,9,0,10,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step62839 : Forces 14 118 12 [1,3,11,9,0,10,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109053 : Forces 14 118 13 [1,3,0,9,11,10,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step109054 : Forces 14 118 13 [1,3,12,9,11,10,0,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step109055 : Forces 14 118 13 [1,3,0,9,11,10,12,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109056 : Forces 14 118 13 [1,3,0,9,11,10,0,8,6,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step148179 : Forces 14 118 14 [1,3,0,9,11,10,0,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148180 : Forces 14 118 14 [1,3,13,9,11,10,0,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step148181 : Forces 14 118 14 [1,3,0,9,11,10,13,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148182 : Forces 14 118 14 [1,3,0,9,11,10,0,8,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step109057 : Forces 14 118 13 [1,3,0,9,11,10,0,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step148179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148181⟩, True.intro⟩, True.intro⟩, step148182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62840 : Forces 14 118 12 [1,3,0,9,11,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109055⟩, True.intro⟩, True.intro⟩, step109056⟩, step109057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109058 : Forces 14 118 13 [1,3,0,9,0,10,11,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step109059 : Forces 14 118 13 [1,3,12,9,0,10,11,8,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step109060 : Forces 14 118 13 [1,3,0,9,12,10,11,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step148183 : Forces 14 118 14 [1,3,0,9,0,10,11,8,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148184 : Forces 14 118 14 [1,3,13,9,0,10,11,8,6,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step148185 : Forces 14 118 14 [1,3,0,9,13,10,11,8,6,12,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step148186 : Forces 14 118 14 [1,3,0,9,0,10,11,8,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109061 : Forces 14 118 13 [1,3,0,9,0,10,11,8,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step148183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148184⟩, True.intro⟩, step148185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109062 : Forces 14 118 13 [1,3,0,9,0,10,11,8,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62841 : Forces 14 118 12 [1,3,0,9,0,10,11,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109059⟩, True.intro⟩, step109060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109061⟩, step109062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109063 : Forces 14 118 13 [1,3,0,9,0,10,0,8,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109064 : Forces 14 118 13 [1,3,12,9,0,10,0,8,6,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step109065 : Forces 14 118 13 [1,3,0,9,12,10,0,8,6,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step148187 : Forces 14 118 14 [1,3,0,9,0,10,12,8,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148188 : Forces 14 118 14 [1,3,13,9,0,10,12,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148189 : Forces 14 118 14 [1,3,0,9,13,10,12,8,6,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step148190 : Forces 14 118 14 [1,3,0,9,0,10,12,8,6,11,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step109066 : Forces 14 118 13 [1,3,0,9,0,10,12,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step148187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148188⟩, True.intro⟩, step148189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109067 : Forces 14 118 13 [1,3,0,9,0,10,0,8,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62842 : Forces 14 118 12 [1,3,0,9,0,10,0,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step109063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109064⟩, True.intro⟩, step109065⟩, True.intro⟩, step109066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109068 : Forces 14 118 13 [1,3,0,9,0,10,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step109069 : Forces 14 118 13 [1,3,12,9,0,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148191 : Forces 14 118 14 [1,3,0,9,12,10,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148192 : Forces 14 118 14 [1,3,13,9,12,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148193 : Forces 14 118 14 [1,3,0,9,12,10,13,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148194 : Forces 14 118 14 [1,3,0,9,12,10,0,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step109070 : Forces 14 118 13 [1,3,0,9,12,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148193⟩, True.intro⟩, True.intro⟩, step148194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148195 : Forces 14 118 14 [1,3,0,9,0,10,12,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148196 : Forces 14 118 14 [1,3,13,9,0,10,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148197 : Forces 14 118 14 [1,3,0,9,13,10,12,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step148198 : Forces 14 118 14 [1,3,0,9,0,10,12,8,6,13,11,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step109071 : Forces 14 118 13 [1,3,0,9,0,10,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148196⟩, True.intro⟩, step148197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109072 : Forces 14 118 13 [1,3,0,9,0,10,0,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62843 : Forces 14 118 12 [1,3,0,9,0,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step109068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109069⟩, True.intro⟩, step109070⟩, True.intro⟩, step109071⟩, True.intro⟩, True.intro⟩, step109072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32984 : Forces 14 118 11 [1,3,0,9,0,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62839⟩, True.intro⟩, step62840⟩, True.intro⟩, step62841⟩, True.intro⟩, True.intro⟩, step62842⟩, step62843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62844 : Forces 14 118 12 [1,3,0,9,0,0,10,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step62845 : Forces 14 118 12 [1,3,11,9,0,0,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109073 : Forces 14 118 13 [1,3,0,9,11,0,10,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step109074 : Forces 14 118 13 [1,3,12,9,11,0,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step148199 : Forces 14 118 14 [1,3,0,9,11,12,10,8,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148200 : Forces 14 118 14 [1,3,13,9,11,12,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step148201 : Forces 14 118 14 [1,3,0,9,11,12,10,8,6,13,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step148202 : Forces 14 118 14 [1,3,0,9,11,12,10,8,6,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step109075 : Forces 14 118 13 [1,3,0,9,11,12,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148201⟩, step148202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109076 : Forces 14 118 13 [1,3,0,9,11,0,10,8,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step148203 : Forces 14 118 14 [1,3,0,9,11,0,10,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148204 : Forces 14 118 14 [1,3,13,9,11,0,10,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step148205 : Forces 14 118 14 [1,3,0,9,11,13,10,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step148206 : Forces 14 118 14 [1,3,0,9,11,0,10,8,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step109077 : Forces 14 118 13 [1,3,0,9,11,0,10,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step148203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148204⟩, True.intro⟩, True.intro⟩, step148205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62846 : Forces 14 118 12 [1,3,0,9,11,0,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109074⟩, True.intro⟩, True.intro⟩, step109075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109076⟩, step109077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109078 : Forces 14 118 13 [1,3,0,9,0,11,10,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step109079 : Forces 14 118 13 [1,3,12,9,0,11,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step109080 : Forces 14 118 13 [1,3,0,9,12,11,10,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step109081 : Forces 14 118 13 [1,3,0,9,0,11,10,8,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step148207 : Forces 14 118 14 [1,3,0,9,0,11,10,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148208 : Forces 14 118 14 [1,3,13,9,0,11,10,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step148209 : Forces 14 118 14 [1,3,0,9,13,11,10,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step148210 : Forces 14 118 14 [1,3,0,9,0,11,10,8,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step109082 : Forces 14 118 13 [1,3,0,9,0,11,10,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step148207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148208⟩, True.intro⟩, step148209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62847 : Forces 14 118 12 [1,3,0,9,0,11,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109079⟩, True.intro⟩, step109080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109081⟩, step109082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109083 : Forces 14 118 13 [1,3,0,9,0,0,10,8,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step109084 : Forces 14 118 13 [1,3,12,9,0,0,10,8,6,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step109085 : Forces 14 118 13 [1,3,0,9,12,0,10,8,6,11,0,5,2] [] Required := by
  refine priced 5001 [(95,p 0xd9ab50d5a46ad0549314418834618830c2),(286,p 0xd9ab50d5a45ad04c831439882c518828c2),(143,p 0x6cd5a85ad24c731431882c518828c2)] ?_
  decide +kernel

theorem step148211 : Forces 14 118 14 [1,3,0,9,0,12,10,8,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148212 : Forces 14 118 14 [1,3,13,9,0,12,10,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148213 : Forces 14 118 14 [1,3,0,9,13,12,10,8,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step148214 : Forces 14 118 14 [1,3,0,9,0,12,10,8,6,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step109086 : Forces 14 118 13 [1,3,0,9,0,12,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step148211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148212⟩, True.intro⟩, step148213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109087 : Forces 14 118 13 [1,3,0,9,0,0,10,8,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62848 : Forces 14 118 12 [1,3,0,9,0,0,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step109083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109084⟩, True.intro⟩, step109085⟩, step109086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62849 : Forces 14 118 12 [1,3,0,9,0,0,10,8,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32985 : Forces 14 118 11 [1,3,0,9,0,0,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62845⟩, True.intro⟩, step62846⟩, step62847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62848⟩, step62849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62850 : Forces 14 118 12 [1,3,0,9,0,0,0,8,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step62851 : Forces 14 118 12 [1,3,11,9,0,0,0,8,6,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 24 ?_
  decide +kernel

theorem step62852 : Forces 14 118 12 [1,3,0,9,11,0,0,8,6,10,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step109088 : Forces 14 118 13 [1,3,0,9,0,11,0,8,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109089 : Forces 14 118 13 [1,3,12,9,0,11,0,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109090 : Forces 14 118 13 [1,3,0,9,12,11,0,8,6,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step148215 : Forces 14 118 14 [1,3,0,9,0,11,12,8,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148216 : Forces 14 118 14 [1,3,13,9,0,11,12,8,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148217 : Forces 14 118 14 [1,3,0,9,13,11,12,8,6,10,0,5,2] [] Required := by
  refine collision 4 6 7 10 24 ?_
  decide +kernel

theorem step148218 : Forces 14 118 14 [1,3,0,9,0,11,12,8,6,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step109091 : Forces 14 118 13 [1,3,0,9,0,11,12,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step148215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148216⟩, True.intro⟩, step148217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109092 : Forces 14 118 13 [1,3,0,9,0,11,0,8,6,10,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62853 : Forces 14 118 12 [1,3,0,9,0,11,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step109088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109089⟩, True.intro⟩, step109090⟩, True.intro⟩, step109091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109093 : Forces 14 118 13 [1,3,0,9,0,0,11,8,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step109094 : Forces 14 118 13 [1,3,12,9,0,0,11,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109095 : Forces 14 118 13 [1,3,0,9,12,0,11,8,6,10,0,5,2] [] Required := by
  refine priced 5001 [(95,p 0xd9ab50d5a46ad0549314418834618830c2),(286,p 0xd9ab50d5a45ad04c831439882c518828c2),(143,p 0x6cd5a85ad24c731431882c518828c2)] ?_
  decide +kernel

theorem step109096 : Forces 14 118 13 [1,3,0,9,0,12,11,8,6,10,0,5,2] [] Required := by
  refine priced 84 [(1,p 0x6cd5a86ad2356826414834618830c2),(6,p 0x6cd5a86ad22d682239482c518828c2),(3,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step109097 : Forces 14 118 13 [1,3,0,9,0,0,11,8,6,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62854 : Forces 14 118 12 [1,3,0,9,0,0,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step109093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109094⟩, True.intro⟩, step109095⟩, step109096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62855 : Forces 14 118 12 [1,3,0,9,0,0,0,8,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32986 : Forces 14 118 11 [1,3,0,9,0,0,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62851⟩, True.intro⟩, step62852⟩, step62853⟩, step62854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62856 : Forces 14 118 12 [1,3,0,9,0,0,0,8,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step62857 : Forces 14 118 12 [1,3,11,9,0,0,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step109098 : Forces 14 118 13 [1,3,0,9,11,0,0,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step109099 : Forces 14 118 13 [1,3,12,9,11,0,0,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step148219 : Forces 14 118 14 [1,3,0,9,11,12,0,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148220 : Forces 14 118 14 [1,3,13,9,11,12,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182859 : Forces 14 118 17 [1,3,0,9,11,12,13,8,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182860 : Forces 14 118 17 [1,3,16,9,11,12,13,8,6,0,10,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step182861 : Forces 14 118 17 [1,3,0,9,11,12,13,8,6,16,10,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step177099 : Forces 14 118 16 [1,3,0,9,11,12,13,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step182859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167077 : Forces 14 118 15 [1,3,0,9,11,12,13,8,6,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step177099
  decide +kernel

theorem step148221 : Forces 14 118 14 [1,3,0,9,11,12,13,8,6,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step167077
  decide +kernel

theorem step148222 : Forces 14 118 14 [1,3,0,9,11,12,0,8,6,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step109100 : Forces 14 118 13 [1,3,0,9,11,12,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148221⟩, True.intro⟩, True.intro⟩, step148222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109101 : Forces 14 118 13 [1,3,0,9,11,0,12,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109102 : Forces 14 118 13 [1,3,0,9,11,0,0,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step62858 : Forces 14 118 12 [1,3,0,9,11,0,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step109098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109099⟩, True.intro⟩, True.intro⟩, step109100⟩, step109101⟩, True.intro⟩, True.intro⟩, step109102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109103 : Forces 14 118 13 [1,3,0,9,0,11,0,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step109104 : Forces 14 118 13 [1,3,12,9,0,11,0,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step148223 : Forces 14 118 14 [1,3,0,9,12,11,0,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148224 : Forces 14 118 14 [1,3,13,9,12,11,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step148225 : Forces 14 118 14 [1,3,0,9,12,11,13,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148226 : Forces 14 118 14 [1,3,0,9,12,11,0,8,6,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step109105 : Forces 14 118 13 [1,3,0,9,12,11,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148225⟩, True.intro⟩, True.intro⟩, step148226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148227 : Forces 14 118 14 [1,3,0,9,0,11,12,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148228 : Forces 14 118 14 [1,3,13,9,0,11,12,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182862 : Forces 14 118 17 [1,3,0,9,13,11,12,8,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182863 : Forces 14 118 17 [1,3,16,9,13,11,12,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182864 : Forces 14 118 17 [1,3,0,9,13,11,12,8,6,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step177100 : Forces 14 118 16 [1,3,0,9,13,11,12,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step182862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167078 : Forces 14 118 15 [1,3,0,9,13,11,12,8,6,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step177100
  decide +kernel

theorem step148229 : Forces 14 118 14 [1,3,0,9,13,11,12,8,6,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step167078
  decide +kernel

theorem step148230 : Forces 14 118 14 [1,3,0,9,0,11,12,8,6,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step109106 : Forces 14 118 13 [1,3,0,9,0,11,12,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148228⟩, True.intro⟩, step148229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109107 : Forces 14 118 13 [1,3,0,9,0,11,0,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62859 : Forces 14 118 12 [1,3,0,9,0,11,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step109103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109104⟩, True.intro⟩, step109105⟩, True.intro⟩, step109106⟩, True.intro⟩, True.intro⟩, step109107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109108 : Forces 14 118 13 [1,3,0,9,0,0,11,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step109109 : Forces 14 118 13 [1,3,12,9,0,0,11,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step148231 : Forces 14 118 14 [1,3,0,9,12,0,11,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148232 : Forces 14 118 14 [1,3,13,9,12,0,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step148233 : Forces 14 118 14 [1,3,0,9,12,13,11,8,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step148234 : Forces 14 118 14 [1,3,0,9,12,0,11,8,6,13,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step109110 : Forces 14 118 13 [1,3,0,9,12,0,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148232⟩, True.intro⟩, True.intro⟩, step148233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148235 : Forces 14 118 14 [1,3,0,9,0,12,11,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148236 : Forces 14 118 14 [1,3,13,9,0,12,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step148237 : Forces 14 118 14 [1,3,0,9,13,12,11,8,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step148238 : Forces 14 118 14 [1,3,0,9,0,12,11,8,6,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step109111 : Forces 14 118 13 [1,3,0,9,0,12,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148236⟩, True.intro⟩, step148237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109112 : Forces 14 118 13 [1,3,0,9,0,0,11,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step62860 : Forces 14 118 12 [1,3,0,9,0,0,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step109108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109109⟩, True.intro⟩, step109110⟩, step109111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62861 : Forces 14 118 12 [1,3,0,9,0,0,0,8,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step32987 : Forces 14 118 11 [1,3,0,9,0,0,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step62856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62857⟩, True.intro⟩, step62858⟩, step62859⟩, step62860⟩, True.intro⟩, True.intro⟩, step62861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17570 : Forces 14 118 10 [1,3,0,9,0,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32982⟩, True.intro⟩, step32983⟩, step32984⟩, step32985⟩, True.intro⟩, True.intro⟩, step32986⟩, step32987⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
