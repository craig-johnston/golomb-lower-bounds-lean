import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8204 : Forces 14 118 9 [1,3,0,0,0,6,0,0,0,0,5,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step8205 : Forces 14 118 9 [1,3,8,0,0,6,0,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step31017 : Forces 14 118 11 [1,3,0,8,0,6,0,0,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step31018 : Forces 14 118 11 [1,3,10,8,0,6,0,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step31019 : Forces 14 118 11 [1,3,0,8,10,6,0,0,0,0,5,7,2] [] Required := by
  refine priced 9997 [(833,p 0x36dae992730839441c834618830c2),(1667,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step31020 : Forces 14 118 11 [1,3,0,8,0,6,10,0,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step57263 : Forces 14 118 12 [1,3,0,8,0,6,0,10,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step57264 : Forces 14 118 12 [1,3,11,8,0,6,0,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57265 : Forces 14 118 12 [1,3,0,8,11,6,0,10,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xdae4a5044839839ca24418820c2),(1666,p 0x94a439ce),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step57266 : Forces 14 118 12 [1,3,0,8,0,6,11,10,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xdae4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step139245 : Forces 14 118 14 [1,3,0,8,0,6,0,10,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139246 : Forces 14 118 14 [1,3,13,8,0,6,0,10,11,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step139247 : Forces 14 118 14 [1,3,0,8,13,6,0,10,11,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139248 : Forces 14 118 14 [1,3,0,8,0,6,13,10,11,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step139249 : Forces 14 118 14 [1,3,0,8,0,6,0,10,11,13,5,7,2] [] Required := by
  refine priced 10002 [(31,p 0x1528e622394834518828c2),(550,p 0x1524e622394834518828c2),(31,p 0x1524e62231482c418820c2),(137,p 0x1320e61e31482c418820c2),(352,p 0x1320e61e314824418820c2),(107,p 0x1120e61e294824318818c2),(31,p 0x3c7398294a1c318818c2),(351,p 0xe738529418c6),(31,p 0x18c6)] ?_
  decide +kernel

theorem step98257 : Forces 14 118 13 [1,3,0,8,0,6,0,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139246⟩, True.intro⟩, step139247⟩, True.intro⟩, step139248⟩, True.intro⟩, True.intro⟩, step139249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57267 : Forces 14 118 12 [1,3,0,8,0,6,0,10,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98257
  decide +kernel

theorem step57268 : Forces 14 118 12 [1,3,0,8,0,6,0,10,0,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step31021 : Forces 14 118 11 [1,3,0,8,0,6,0,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57264⟩, True.intro⟩, step57265⟩, True.intro⟩, step57266⟩, True.intro⟩, step57267⟩, step57268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57269 : Forces 14 118 12 [1,3,0,8,0,6,0,0,10,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step57270 : Forces 14 118 12 [1,3,11,8,0,6,0,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57271 : Forces 14 118 12 [1,3,0,8,11,6,0,0,10,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step57272 : Forces 14 118 12 [1,3,0,8,0,6,11,0,10,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step139250 : Forces 14 118 14 [1,3,0,8,0,6,0,11,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139251 : Forces 14 118 14 [1,3,13,8,0,6,0,11,10,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step139252 : Forces 14 118 14 [1,3,0,8,13,6,0,11,10,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139253 : Forces 14 118 14 [1,3,0,8,0,6,13,11,10,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step139254 : Forces 14 118 14 [1,3,0,8,0,6,0,11,10,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step98258 : Forces 14 118 13 [1,3,0,8,0,6,0,11,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139251⟩, True.intro⟩, step139252⟩, True.intro⟩, step139253⟩, True.intro⟩, True.intro⟩, step139254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57273 : Forces 14 118 12 [1,3,0,8,0,6,0,11,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98258
  decide +kernel

theorem step57274 : Forces 14 118 12 [1,3,0,8,0,6,0,0,10,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step31022 : Forces 14 118 11 [1,3,0,8,0,6,0,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step57269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57270⟩, True.intro⟩, step57271⟩, True.intro⟩, step57272⟩, step57273⟩, True.intro⟩, step57274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31023 : Forces 14 118 11 [1,3,0,8,0,6,0,0,0,10,5,7,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step16881 : Forces 14 118 10 [1,3,0,8,0,6,0,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step31017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31018⟩, True.intro⟩, step31019⟩, True.intro⟩, step31020⟩, step31021⟩, step31022⟩, step31023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8206 : Forces 14 118 9 [1,3,0,8,0,6,0,0,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16881
  decide +kernel

theorem step8207 : Forces 14 118 9 [1,3,0,0,8,6,0,0,0,0,5,7,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step8208 : Forces 14 118 9 [1,3,0,0,0,6,8,0,0,0,5,7,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step31024 : Forces 14 118 11 [1,3,0,0,0,6,0,8,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step31025 : Forces 14 118 11 [1,3,10,0,0,6,0,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57275 : Forces 14 118 12 [1,3,0,10,0,6,0,8,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step57276 : Forces 14 118 12 [1,3,11,10,0,6,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139255 : Forces 14 118 14 [1,3,0,10,11,6,0,8,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step139256 : Forces 14 118 14 [1,3,13,10,11,6,0,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step139257 : Forces 14 118 14 [1,3,0,10,11,6,13,8,0,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step139258 : Forces 14 118 14 [1,3,0,10,11,6,0,8,13,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139259 : Forces 14 118 14 [1,3,0,10,11,6,0,8,0,13,5,7,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step98259 : Forces 14 118 13 [1,3,0,10,11,6,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139257⟩, True.intro⟩, step139258⟩, step139259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57277 : Forces 14 118 12 [1,3,0,10,11,6,0,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98259
  decide +kernel

theorem step57278 : Forces 14 118 12 [1,3,0,10,0,6,11,8,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xdae4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step139260 : Forces 14 118 14 [1,3,0,10,0,6,0,8,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139261 : Forces 14 118 14 [1,3,13,10,0,6,0,8,11,0,5,7,2] [] Required := by
  refine priced 11 [(2,p 0xd94a49120e61a3148),(1,p 0x5294447398314a),(1,p 0x294a)] ?_
  decide +kernel

theorem step139262 : Forces 14 118 14 [1,3,0,10,13,6,0,8,11,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step139263 : Forces 14 118 14 [1,3,0,10,0,6,13,8,11,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139264 : Forces 14 118 14 [1,3,0,10,0,6,0,8,11,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step98260 : Forces 14 118 13 [1,3,0,10,0,6,0,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139261⟩, True.intro⟩, step139262⟩, True.intro⟩, step139263⟩, True.intro⟩, True.intro⟩, step139264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57279 : Forces 14 118 12 [1,3,0,10,0,6,0,8,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98260
  decide +kernel

theorem step57280 : Forces 14 118 12 [1,3,0,10,0,6,0,8,0,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step31026 : Forces 14 118 11 [1,3,0,10,0,6,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57276⟩, True.intro⟩, step57277⟩, True.intro⟩, step57278⟩, True.intro⟩, step57279⟩, step57280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57281 : Forces 14 118 12 [1,3,0,0,10,6,0,8,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step57282 : Forces 14 118 12 [1,3,11,0,10,6,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139265 : Forces 14 118 14 [1,3,0,11,10,6,0,8,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step139266 : Forces 14 118 14 [1,3,13,11,10,6,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step139267 : Forces 14 118 14 [1,3,0,11,10,6,13,8,0,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step139268 : Forces 14 118 14 [1,3,0,11,10,6,0,8,13,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139269 : Forces 14 118 14 [1,3,0,11,10,6,0,8,0,13,5,7,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step98261 : Forces 14 118 13 [1,3,0,11,10,6,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139267⟩, True.intro⟩, step139268⟩, step139269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57283 : Forces 14 118 12 [1,3,0,11,10,6,0,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98261
  decide +kernel

theorem step57284 : Forces 14 118 12 [1,3,0,0,10,6,11,8,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(1667,p 0x174c94a02908)] ?_
  decide +kernel

theorem step139270 : Forces 14 118 14 [1,3,0,0,10,6,0,8,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139271 : Forces 14 118 14 [1,3,13,0,10,6,0,8,11,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step175379 : Forces 14 118 16 [1,3,0,13,10,6,0,8,11,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175380 : Forces 14 118 16 [1,3,15,13,10,6,0,8,11,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step175381 : Forces 14 118 16 [1,3,0,13,10,6,15,8,11,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step175382 : Forces 14 118 16 [1,3,0,13,10,6,0,8,11,15,5,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step164738 : Forces 14 118 15 [1,3,0,13,10,6,0,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step175379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175381⟩, True.intro⟩, True.intro⟩, step175382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139272 : Forces 14 118 14 [1,3,0,13,10,6,0,8,11,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164738
  decide +kernel

theorem step139273 : Forces 14 118 14 [1,3,0,0,10,6,13,8,11,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139274 : Forces 14 118 14 [1,3,0,0,10,6,0,8,11,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step98262 : Forces 14 118 13 [1,3,0,0,10,6,0,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139271⟩, step139272⟩, True.intro⟩, True.intro⟩, step139273⟩, True.intro⟩, True.intro⟩, step139274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57285 : Forces 14 118 12 [1,3,0,0,10,6,0,8,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98262
  decide +kernel

theorem step57286 : Forces 14 118 12 [1,3,0,0,10,6,0,8,0,11,5,7,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step31027 : Forces 14 118 11 [1,3,0,0,10,6,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57282⟩, step57283⟩, True.intro⟩, True.intro⟩, step57284⟩, True.intro⟩, step57285⟩, step57286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31028 : Forces 14 118 11 [1,3,0,0,0,6,10,8,0,0,5,7,2] [] Required := by
  refine priced 10000 [(769,p 0x36b94940949c4a4c3cd24418820c2),(1539,p 0xba64a5034b1c318818c2),(769,p 0x174c94a069218c6)] ?_
  decide +kernel

theorem step57287 : Forces 14 118 12 [1,3,0,0,0,6,0,8,10,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step57288 : Forces 14 118 12 [1,3,11,0,0,6,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139275 : Forces 14 118 14 [1,3,0,11,0,6,0,8,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139276 : Forces 14 118 14 [1,3,13,11,0,6,0,8,10,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d4914a41320e61a3148),(1,p 0x5294447398314a),(2,p 0x14a50739c314a)] ?_
  decide +kernel

theorem step175383 : Forces 14 118 16 [1,3,0,11,13,6,0,8,10,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175384 : Forces 14 118 16 [1,3,15,11,13,6,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step181819 : Forces 14 118 17 [1,3,0,11,13,6,15,8,10,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181820 : Forces 14 118 17 [1,3,16,11,13,6,15,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step181821 : Forces 14 118 17 [1,3,0,11,13,6,15,8,10,16,5,7,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step175385 : Forces 14 118 16 [1,3,0,11,13,6,15,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step181819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175386 : Forces 14 118 16 [1,3,0,11,13,6,0,8,10,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step164739 : Forces 14 118 15 [1,3,0,11,13,6,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step175383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175385⟩, True.intro⟩, True.intro⟩, step175386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139277 : Forces 14 118 14 [1,3,0,11,13,6,0,8,10,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164739
  decide +kernel

theorem step175387 : Forces 14 118 16 [1,3,0,11,0,6,13,8,10,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175388 : Forces 14 118 16 [1,3,15,11,0,6,13,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step175389 : Forces 14 118 16 [1,3,0,11,15,6,13,8,10,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step175390 : Forces 14 118 16 [1,3,0,11,0,6,13,8,10,15,5,7,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step164740 : Forces 14 118 15 [1,3,0,11,0,6,13,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step175387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175388⟩, True.intro⟩, step175389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139278 : Forces 14 118 14 [1,3,0,11,0,6,13,8,10,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164740
  decide +kernel

theorem step139279 : Forces 14 118 14 [1,3,0,11,0,6,0,8,10,13,5,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step98263 : Forces 14 118 13 [1,3,0,11,0,6,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139276⟩, True.intro⟩, step139277⟩, True.intro⟩, step139278⟩, True.intro⟩, True.intro⟩, step139279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57289 : Forces 14 118 12 [1,3,0,11,0,6,0,8,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98263
  decide +kernel

theorem step139280 : Forces 14 118 14 [1,3,0,0,11,6,0,8,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139281 : Forces 14 118 14 [1,3,13,0,11,6,0,8,10,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step175391 : Forces 14 118 16 [1,3,0,13,11,6,0,8,10,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175392 : Forces 14 118 16 [1,3,15,13,11,6,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step181822 : Forces 14 118 17 [1,3,0,13,11,6,15,8,10,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181823 : Forces 14 118 17 [1,3,16,13,11,6,15,8,10,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step181824 : Forces 14 118 17 [1,3,0,13,11,6,15,8,10,16,5,7,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step175393 : Forces 14 118 16 [1,3,0,13,11,6,15,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step181822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175394 : Forces 14 118 16 [1,3,0,13,11,6,0,8,10,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step164741 : Forces 14 118 15 [1,3,0,13,11,6,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step175391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175393⟩, True.intro⟩, True.intro⟩, step175394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139282 : Forces 14 118 14 [1,3,0,13,11,6,0,8,10,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164741
  decide +kernel

theorem step139283 : Forces 14 118 14 [1,3,0,0,11,6,13,8,10,0,5,7,2] [] Required := by
  refine priced 5002 [(278,p 0x1b354916a40d24418820c2),(1111,p 0x16a5091c318818c2),(2222,p 0x2108)] ?_
  decide +kernel

theorem step139284 : Forces 14 118 14 [1,3,0,0,11,6,0,8,10,13,5,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step98264 : Forces 14 118 13 [1,3,0,0,11,6,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139281⟩, step139282⟩, True.intro⟩, True.intro⟩, step139283⟩, True.intro⟩, True.intro⟩, step139284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57290 : Forces 14 118 12 [1,3,0,0,11,6,0,8,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98264
  decide +kernel

theorem step57291 : Forces 14 118 12 [1,3,0,0,0,6,11,8,10,0,5,7,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5245a9044f24418820c2),(1667,p 0x52943491c318818c2),(833,p 0x162108)] ?_
  decide +kernel

theorem step57292 : Forces 14 118 12 [1,3,0,0,0,6,0,8,10,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step31029 : Forces 14 118 11 [1,3,0,0,0,6,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step57287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57288⟩, step57289⟩, step57290⟩, True.intro⟩, step57291⟩, True.intro⟩, True.intro⟩, step57292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31030 : Forces 14 118 11 [1,3,0,0,0,6,0,8,0,10,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step16882 : Forces 14 118 10 [1,3,0,0,0,6,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step31024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31025⟩, step31026⟩, step31027⟩, True.intro⟩, step31028⟩, True.intro⟩, step31029⟩, step31030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8209 : Forces 14 118 9 [1,3,0,0,0,6,0,8,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16882
  decide +kernel

theorem step31031 : Forces 14 118 11 [1,3,0,0,0,6,0,0,8,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step31032 : Forces 14 118 11 [1,3,10,0,0,6,0,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57293 : Forces 14 118 12 [1,3,0,10,0,6,0,0,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step57294 : Forces 14 118 12 [1,3,11,10,0,6,0,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139285 : Forces 14 118 14 [1,3,0,10,11,6,0,0,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step139286 : Forces 14 118 14 [1,3,13,10,11,6,0,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step175395 : Forces 14 118 16 [1,3,0,10,11,6,13,0,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175396 : Forces 14 118 16 [1,3,15,10,11,6,13,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step181825 : Forces 14 118 17 [1,3,0,10,11,6,13,15,8,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181826 : Forces 14 118 17 [1,3,16,10,11,6,13,15,8,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step181827 : Forces 14 118 17 [1,3,0,10,11,6,13,15,8,16,5,7,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step175397 : Forces 14 118 16 [1,3,0,10,11,6,13,15,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step181825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175398 : Forces 14 118 16 [1,3,0,10,11,6,13,0,8,15,5,7,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step164742 : Forces 14 118 15 [1,3,0,10,11,6,13,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175397⟩, True.intro⟩, step175398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139287 : Forces 14 118 14 [1,3,0,10,11,6,13,0,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164742
  decide +kernel

theorem step139288 : Forces 14 118 14 [1,3,0,10,11,6,0,13,8,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139289 : Forces 14 118 14 [1,3,0,10,11,6,0,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step98265 : Forces 14 118 13 [1,3,0,10,11,6,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139287⟩, step139288⟩, True.intro⟩, step139289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57295 : Forces 14 118 12 [1,3,0,10,11,6,0,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98265
  decide +kernel

theorem step57296 : Forces 14 118 12 [1,3,0,10,0,6,11,0,8,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step139290 : Forces 14 118 14 [1,3,0,10,0,6,0,11,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139291 : Forces 14 118 14 [1,3,13,10,0,6,0,11,8,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step139292 : Forces 14 118 14 [1,3,0,10,13,6,0,11,8,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step139293 : Forces 14 118 14 [1,3,0,10,0,6,13,11,8,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139294 : Forces 14 118 14 [1,3,0,10,0,6,0,11,8,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step98266 : Forces 14 118 13 [1,3,0,10,0,6,0,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139291⟩, True.intro⟩, step139292⟩, True.intro⟩, step139293⟩, True.intro⟩, True.intro⟩, step139294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57297 : Forces 14 118 12 [1,3,0,10,0,6,0,11,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98266
  decide +kernel

theorem step57298 : Forces 14 118 12 [1,3,0,10,0,6,0,0,8,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step31033 : Forces 14 118 11 [1,3,0,10,0,6,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step57293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57294⟩, True.intro⟩, step57295⟩, True.intro⟩, step57296⟩, step57297⟩, True.intro⟩, step57298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57299 : Forces 14 118 12 [1,3,0,0,10,6,0,0,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step57300 : Forces 14 118 12 [1,3,11,0,10,6,0,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139295 : Forces 14 118 14 [1,3,0,11,10,6,0,0,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step139296 : Forces 14 118 14 [1,3,13,11,10,6,0,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step175399 : Forces 14 118 16 [1,3,0,11,10,6,13,0,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175400 : Forces 14 118 16 [1,3,15,11,10,6,13,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step185364 : Forces 14 118 18 [1,3,0,11,10,6,13,15,8,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185365 : Forces 14 118 18 [1,3,17,11,10,6,13,15,8,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 28 ?_
  decide +kernel

theorem step185366 : Forces 14 118 18 [1,3,0,11,10,6,13,15,8,17,5,7,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step181828 : Forces 14 118 17 [1,3,0,11,10,6,13,15,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step185364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175401 : Forces 14 118 16 [1,3,0,11,10,6,13,15,8,0,5,7,2] [] Required := by
  refine advance 4 6 ?_ step181828
  decide +kernel

theorem step175402 : Forces 14 118 16 [1,3,0,11,10,6,13,0,8,15,5,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step164743 : Forces 14 118 15 [1,3,0,11,10,6,13,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175401⟩, True.intro⟩, step175402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139297 : Forces 14 118 14 [1,3,0,11,10,6,13,0,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164743
  decide +kernel

theorem step139298 : Forces 14 118 14 [1,3,0,11,10,6,0,13,8,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139299 : Forces 14 118 14 [1,3,0,11,10,6,0,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step98267 : Forces 14 118 13 [1,3,0,11,10,6,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139297⟩, step139298⟩, True.intro⟩, step139299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57301 : Forces 14 118 12 [1,3,0,11,10,6,0,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98267
  decide +kernel

theorem step57302 : Forces 14 118 12 [1,3,0,0,10,6,11,0,8,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step139300 : Forces 14 118 14 [1,3,0,0,10,6,0,11,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139301 : Forces 14 118 14 [1,3,13,0,10,6,0,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step175403 : Forces 14 118 16 [1,3,0,13,10,6,0,11,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175404 : Forces 14 118 16 [1,3,15,13,10,6,0,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step185367 : Forces 14 118 18 [1,3,0,13,10,6,15,11,8,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185368 : Forces 14 118 18 [1,3,17,13,10,6,15,11,8,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 34 ?_
  decide +kernel

theorem step185369 : Forces 14 118 18 [1,3,0,13,10,6,15,11,8,17,5,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step181829 : Forces 14 118 17 [1,3,0,13,10,6,15,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step185367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175405 : Forces 14 118 16 [1,3,0,13,10,6,15,11,8,0,5,7,2] [] Required := by
  refine advance 4 6 ?_ step181829
  decide +kernel

theorem step175406 : Forces 14 118 16 [1,3,0,13,10,6,0,11,8,15,5,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step164744 : Forces 14 118 15 [1,3,0,13,10,6,0,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175405⟩, True.intro⟩, True.intro⟩, step175406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139302 : Forces 14 118 14 [1,3,0,13,10,6,0,11,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164744
  decide +kernel

theorem step139303 : Forces 14 118 14 [1,3,0,0,10,6,13,11,8,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139304 : Forces 14 118 14 [1,3,0,0,10,6,0,11,8,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step98268 : Forces 14 118 13 [1,3,0,0,10,6,0,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139301⟩, step139302⟩, True.intro⟩, True.intro⟩, step139303⟩, True.intro⟩, True.intro⟩, step139304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57303 : Forces 14 118 12 [1,3,0,0,10,6,0,11,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98268
  decide +kernel

theorem step57304 : Forces 14 118 12 [1,3,0,0,10,6,0,0,8,11,5,7,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step31034 : Forces 14 118 11 [1,3,0,0,10,6,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step57299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57300⟩, step57301⟩, True.intro⟩, True.intro⟩, step57302⟩, step57303⟩, True.intro⟩, step57304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57305 : Forces 14 118 12 [1,3,0,0,0,6,10,0,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step57306 : Forces 14 118 12 [1,3,11,0,0,6,10,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57307 : Forces 14 118 12 [1,3,0,11,0,6,10,0,8,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step57308 : Forces 14 118 12 [1,3,0,0,11,6,10,0,8,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step57309 : Forces 14 118 12 [1,3,0,0,0,6,10,11,8,0,5,7,2] [] Required := by
  refine priced 5002 [(278,p 0x6cd5245a9044f24418820c2),(1111,p 0x5a943491c318818c2),(833,p 0x162108)] ?_
  decide +kernel

theorem step57310 : Forces 14 118 12 [1,3,0,0,0,6,10,0,8,11,5,7,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step31035 : Forces 14 118 11 [1,3,0,0,0,6,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step57305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57306⟩, step57307⟩, step57308⟩, True.intro⟩, True.intro⟩, step57309⟩, True.intro⟩, step57310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57311 : Forces 14 118 12 [1,3,0,0,0,6,0,10,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step57312 : Forces 14 118 12 [1,3,11,0,0,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139305 : Forces 14 118 14 [1,3,0,11,0,6,0,10,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139306 : Forces 14 118 14 [1,3,13,11,0,6,0,10,8,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d4914a41320e61a3148),(1,p 0x5294447398314a),(2,p 0x14a50739c314a)] ?_
  decide +kernel

theorem step175407 : Forces 14 118 16 [1,3,0,11,13,6,0,10,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175408 : Forces 14 118 16 [1,3,15,11,13,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step181830 : Forces 14 118 17 [1,3,0,11,13,6,15,10,8,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181831 : Forces 14 118 17 [1,3,16,11,13,6,15,10,8,0,5,7,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step181832 : Forces 14 118 17 [1,3,0,11,13,6,15,10,8,16,5,7,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step175409 : Forces 14 118 16 [1,3,0,11,13,6,15,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step181830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175410 : Forces 14 118 16 [1,3,0,11,13,6,0,10,8,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step164745 : Forces 14 118 15 [1,3,0,11,13,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175409⟩, True.intro⟩, True.intro⟩, step175410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139307 : Forces 14 118 14 [1,3,0,11,13,6,0,10,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164745
  decide +kernel

theorem step175411 : Forces 14 118 16 [1,3,0,11,0,6,13,10,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175412 : Forces 14 118 16 [1,3,15,11,0,6,13,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step181833 : Forces 14 118 17 [1,3,0,11,15,6,13,10,8,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181834 : Forces 14 118 17 [1,3,16,11,15,6,13,10,8,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step181835 : Forces 14 118 17 [1,3,0,11,15,6,13,10,8,16,5,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step175413 : Forces 14 118 16 [1,3,0,11,15,6,13,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step181833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175414 : Forces 14 118 16 [1,3,0,11,0,6,13,10,8,15,5,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step164746 : Forces 14 118 15 [1,3,0,11,0,6,13,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175412⟩, True.intro⟩, step175413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139308 : Forces 14 118 14 [1,3,0,11,0,6,13,10,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164746
  decide +kernel

theorem step139309 : Forces 14 118 14 [1,3,0,11,0,6,0,10,8,13,5,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step98269 : Forces 14 118 13 [1,3,0,11,0,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139306⟩, True.intro⟩, step139307⟩, True.intro⟩, step139308⟩, True.intro⟩, True.intro⟩, step139309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57313 : Forces 14 118 12 [1,3,0,11,0,6,0,10,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98269
  decide +kernel

theorem step139310 : Forces 14 118 14 [1,3,0,0,11,6,0,10,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139311 : Forces 14 118 14 [1,3,13,0,11,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step175415 : Forces 14 118 16 [1,3,0,13,11,6,0,10,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175416 : Forces 14 118 16 [1,3,15,13,11,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step181836 : Forces 14 118 17 [1,3,0,13,11,6,15,10,8,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181837 : Forces 14 118 17 [1,3,16,13,11,6,15,10,8,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step181838 : Forces 14 118 17 [1,3,0,13,11,6,15,10,8,16,5,7,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step175417 : Forces 14 118 16 [1,3,0,13,11,6,15,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step181836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175418 : Forces 14 118 16 [1,3,0,13,11,6,0,10,8,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step164747 : Forces 14 118 15 [1,3,0,13,11,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175417⟩, True.intro⟩, True.intro⟩, step175418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139312 : Forces 14 118 14 [1,3,0,13,11,6,0,10,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164747
  decide +kernel

theorem step139313 : Forces 14 118 14 [1,3,0,0,11,6,13,10,8,0,5,7,2] [] Required := by
  refine priced 5002 [(278,p 0x1b354916a40d24418820c2),(1111,p 0x16a5091c318818c2),(2222,p 0x2108)] ?_
  decide +kernel

theorem step139314 : Forces 14 118 14 [1,3,0,0,11,6,0,10,8,13,5,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step98270 : Forces 14 118 13 [1,3,0,0,11,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139311⟩, step139312⟩, True.intro⟩, True.intro⟩, step139313⟩, True.intro⟩, True.intro⟩, step139314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57314 : Forces 14 118 12 [1,3,0,0,11,6,0,10,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98270
  decide +kernel

theorem step57315 : Forces 14 118 12 [1,3,0,0,0,6,11,10,8,0,5,7,2] [] Required := by
  refine priced 5002 [(278,p 0x6cd5245a9044f24418820c2),(1111,p 0x5a943491c318818c2),(833,p 0x162108)] ?_
  decide +kernel

theorem step57316 : Forces 14 118 12 [1,3,0,0,0,6,0,10,8,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step31036 : Forces 14 118 11 [1,3,0,0,0,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step57311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57312⟩, step57313⟩, step57314⟩, True.intro⟩, step57315⟩, True.intro⟩, True.intro⟩, step57316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31037 : Forces 14 118 11 [1,3,0,0,0,6,0,0,8,10,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step16883 : Forces 14 118 10 [1,3,0,0,0,6,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step31031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31032⟩, step31033⟩, step31034⟩, True.intro⟩, step31035⟩, step31036⟩, True.intro⟩, step31037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8210 : Forces 14 118 9 [1,3,0,0,0,6,0,0,8,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16883
  decide +kernel

theorem step8211 : Forces 14 118 9 [1,3,0,0,0,6,0,0,0,8,5,7,2] [] Required := by
  refine priced 10002 [(238,p 0x36aa241cc44d24418820c2),(238,p 0x2eaa241cc44d24418820c2),(953,p 0x2eaa241cc3cd24418820c2),(476,p 0x2eaa241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step3434 : Forces 14 118 8 [1,3,0,0,0,6,0,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step8204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8205⟩, step8206⟩, step8207⟩, True.intro⟩, step8208⟩, step8209⟩, step8210⟩, step8211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3435 : Forces 14 118 8 [1,3,0,0,0,0,6,0,0,0,5,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb6b94839344f34518828c2),(2,p 0x6cd62cdaaa9283913cd24418820c2),(2,p 0x6cd62caa6990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3436 : Forces 14 118 8 [1,3,7,0,0,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(424,p 0x366b166db5ca41c9a278c41852082902),(593,p 0x366b166d74c941c89e58a41842082102),(254,p 0x366b165d54c941c89e58841842082102),(509,p 0x366b165d34c841c79a2108)] ?_
  decide +kernel

end Pure14L118
