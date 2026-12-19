import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18910 : Forces 14 118 10 [1,4,0,0,0,0,7,3,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step18911 : Forces 14 118 10 [1,4,9,0,0,0,7,3,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x175494a46962108)] ?_
  decide +kernel

theorem step67821 : Forces 14 118 12 [1,4,0,9,0,0,7,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step67822 : Forces 14 118 12 [1,4,11,9,0,0,7,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x6db5ca4a0524e4d118a40a51852882942),(588,p 0xdb6a94940949c89e3148),(589,p 0xdaea92940949c8962948)] ?_
  decide +kernel

theorem step114268 : Forces 14 118 13 [1,4,0,9,11,0,7,3,0,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114269 : Forces 14 118 13 [1,4,12,9,11,0,7,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step114270 : Forces 14 118 13 [1,4,0,9,11,12,7,3,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xdb6b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step114271 : Forces 14 118 13 [1,4,0,9,11,0,7,3,12,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x36d96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step114272 : Forces 14 118 13 [1,4,0,9,11,0,7,3,0,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step114273 : Forces 14 118 13 [1,4,0,9,11,0,7,3,0,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step67823 : Forces 14 118 12 [1,4,0,9,11,0,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step114268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114269⟩, True.intro⟩, True.intro⟩, step114270⟩, True.intro⟩, True.intro⟩, step114271⟩, step114272⟩, step114273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67824 : Forces 14 118 12 [1,4,0,9,0,11,7,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step114274 : Forces 14 118 13 [1,4,0,9,0,0,7,3,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step114275 : Forces 14 118 13 [1,4,12,9,0,0,7,3,11,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step114276 : Forces 14 118 13 [1,4,0,9,12,0,7,3,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step114277 : Forces 14 118 13 [1,4,0,9,0,12,7,3,11,0,0,6,2] [] Required := by
  refine priced 10002 [(1364,p 0x1b6ca5245290294722314824418820c2),(454,p 0x1b294a1a294824318818c2),(455,p 0xb5ac294a)] ?_
  decide +kernel

theorem step114278 : Forces 14 118 13 [1,4,0,9,0,0,7,3,11,12,0,6,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad4356916b40b59caa241482c518828c2),(257,p 0x366ad4356916b40b59c9a239482c518828c2),(256,p 0xd9ab50b5a49a239482c518828c2),(513,p 0x6cc5a889e294824418820c2)] ?_
  decide +kernel

theorem step114279 : Forces 14 118 13 [1,4,0,9,0,0,7,3,11,0,12,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c9a641482c518828c2),(1,p 0xa528896294824318818c2),(1,p 0xa52879629481c318818c2)] ?_
  decide +kernel

theorem step67825 : Forces 14 118 12 [1,4,0,9,0,0,7,3,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step114274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114275⟩, True.intro⟩, step114276⟩, step114277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114278⟩, step114279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114280 : Forces 14 118 13 [1,4,0,9,0,0,7,3,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step114281 : Forces 14 118 13 [1,4,12,9,0,0,7,3,0,11,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x366ad454a4a0524e4d11ca40a51852882942),(476,p 0xd9ab51529281493913c62902946),(238,p 0xd9ab51529281493913452902946),(477,p 0x6cd5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step150967 : Forces 14 118 14 [1,4,0,9,12,0,7,3,0,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step150968 : Forces 14 118 14 [1,4,13,9,12,0,7,3,0,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad454a4a04a4e4473143188),(1,p 0x1b2d6a2a5250252722318a)] ?_
  decide +kernel

theorem step150969 : Forces 14 118 14 [1,4,0,9,12,13,7,3,0,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step150970 : Forces 14 118 14 [1,4,0,9,12,0,7,3,13,11,0,6,2] [] Required := by
  refine priced 8 [(1,p 0xd9ab50b5a45ad04c831431882c518820c2)] ?_
  decide +kernel

theorem step150971 : Forces 14 118 14 [1,4,0,9,12,0,7,3,0,11,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step114282 : Forces 14 118 13 [1,4,0,9,12,0,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step150967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150968⟩, True.intro⟩, True.intro⟩, step150969⟩, True.intro⟩, True.intro⟩, step150970⟩, True.intro⟩, step150971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114283 : Forces 14 118 13 [1,4,0,9,0,12,7,3,0,11,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e252622314824418820c2),(834,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step114284 : Forces 14 118 13 [1,4,0,9,0,0,7,3,12,11,0,6,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad4356916b40b59caa241482c518828c2),(257,p 0x366ad4356916b40b59c9a239482c518828c2),(256,p 0xd9ab50b5a49a239482c518828c2),(513,p 0x6cc5a889e294824418820c2)] ?_
  decide +kernel

theorem step150972 : Forces 14 118 14 [1,4,0,9,0,0,7,3,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step150973 : Forces 14 118 14 [1,4,13,9,0,0,7,3,0,11,12,6,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step168521 : Forces 14 118 15 [1,4,0,9,13,0,7,3,0,11,12,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168522 : Forces 14 118 15 [1,4,14,9,13,0,7,3,0,11,12,6,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step177799 : Forces 14 118 16 [1,4,0,9,13,14,7,3,0,11,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step177800 : Forces 14 118 16 [1,4,15,9,13,14,7,3,0,11,12,6,2] [] Required := by
  refine collision 0 3 10 13 20 ?_
  decide +kernel

theorem step177801 : Forces 14 118 16 [1,4,0,9,13,14,7,3,15,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step168523 : Forces 14 118 15 [1,4,0,9,13,14,7,3,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step177799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168524 : Forces 14 118 15 [1,4,0,9,13,0,7,3,14,11,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150974 : Forces 14 118 14 [1,4,0,9,13,0,7,3,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step168521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168522⟩, True.intro⟩, True.intro⟩, step168523⟩, True.intro⟩, True.intro⟩, step168524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150975 : Forces 14 118 14 [1,4,0,9,0,13,7,3,0,11,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step150976 : Forces 14 118 14 [1,4,0,9,0,0,7,3,13,11,12,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step114285 : Forces 14 118 13 [1,4,0,9,0,0,7,3,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step150972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150973⟩, True.intro⟩, step150974⟩, step150975⟩, True.intro⟩, True.intro⟩, step150976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67826 : Forces 14 118 12 [1,4,0,9,0,0,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step114280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114281⟩, True.intro⟩, step114282⟩, step114283⟩, True.intro⟩, True.intro⟩, step114284⟩, True.intro⟩, step114285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114286 : Forces 14 118 13 [1,4,0,9,0,0,7,3,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step114287 : Forces 14 118 13 [1,4,12,9,0,0,7,3,0,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step150977 : Forces 14 118 14 [1,4,0,9,12,0,7,3,0,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step150978 : Forces 14 118 14 [1,4,13,9,12,0,7,3,0,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168525 : Forces 14 118 15 [1,4,0,9,12,13,7,3,0,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step168526 : Forces 14 118 15 [1,4,14,9,12,13,7,3,0,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168527 : Forces 14 118 15 [1,4,0,9,12,13,7,3,14,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step168528 : Forces 14 118 15 [1,4,0,9,12,13,7,3,0,14,11,6,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step150979 : Forces 14 118 14 [1,4,0,9,12,13,7,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step168525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168527⟩, step168528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168529 : Forces 14 118 15 [1,4,0,9,12,0,7,3,13,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168530 : Forces 14 118 15 [1,4,14,9,12,0,7,3,13,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168531 : Forces 14 118 15 [1,4,0,9,12,14,7,3,13,0,11,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step168532 : Forces 14 118 15 [1,4,0,9,12,0,7,3,13,14,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150980 : Forces 14 118 14 [1,4,0,9,12,0,7,3,13,0,11,6,2] [] Required := by
  refine splitGap ?_ step168529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168530⟩, True.intro⟩, True.intro⟩, step168531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168533 : Forces 14 118 15 [1,4,0,9,12,0,7,3,0,13,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168534 : Forces 14 118 15 [1,4,14,9,12,0,7,3,0,13,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168535 : Forces 14 118 15 [1,4,0,9,12,14,7,3,0,13,11,6,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step168536 : Forces 14 118 15 [1,4,0,9,12,0,7,3,14,13,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step150981 : Forces 14 118 14 [1,4,0,9,12,0,7,3,0,13,11,6,2] [] Required := by
  refine splitGap ?_ step168533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168534⟩, True.intro⟩, True.intro⟩, step168535⟩, True.intro⟩, True.intro⟩, step168536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114288 : Forces 14 118 13 [1,4,0,9,12,0,7,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step150977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150978⟩, True.intro⟩, True.intro⟩, step150979⟩, True.intro⟩, True.intro⟩, step150980⟩, step150981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114289 : Forces 14 118 13 [1,4,0,9,0,12,7,3,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step150982 : Forces 14 118 14 [1,4,0,9,0,0,7,3,12,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step150983 : Forces 14 118 14 [1,4,13,9,0,0,7,3,12,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150984 : Forces 14 118 14 [1,4,0,9,13,0,7,3,12,0,11,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step150985 : Forces 14 118 14 [1,4,0,9,0,13,7,3,12,0,11,6,2] [] Required := by
  refine priced 5003 [(278,p 0xd9aa48d5205a8e29462641482c518828c2),(833,p 0x294a1629481c318818c2)] ?_
  decide +kernel

theorem step150986 : Forces 14 118 14 [1,4,0,9,0,0,7,3,12,13,11,6,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step114290 : Forces 14 118 13 [1,4,0,9,0,0,7,3,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step150982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150983⟩, True.intro⟩, step150984⟩, step150985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150987 : Forces 14 118 14 [1,4,0,9,0,0,7,3,0,12,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step150988 : Forces 14 118 14 [1,4,13,9,0,0,7,3,0,12,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168537 : Forces 14 118 15 [1,4,0,9,13,0,7,3,0,12,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168538 : Forces 14 118 15 [1,4,14,9,13,0,7,3,0,12,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step177802 : Forces 14 118 16 [1,4,0,9,13,14,7,3,0,12,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step177803 : Forces 14 118 16 [1,4,15,9,13,14,7,3,0,12,11,6,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step177804 : Forces 14 118 16 [1,4,0,9,13,14,7,3,15,12,11,6,2] [] Required := by
  refine collision 3 8 8 13 46 ?_
  decide +kernel

theorem step168539 : Forces 14 118 15 [1,4,0,9,13,14,7,3,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step177802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168540 : Forces 14 118 15 [1,4,0,9,13,0,7,3,14,12,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step150989 : Forces 14 118 14 [1,4,0,9,13,0,7,3,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step168537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168538⟩, True.intro⟩, True.intro⟩, step168539⟩, True.intro⟩, True.intro⟩, step168540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150990 : Forces 14 118 14 [1,4,0,9,0,13,7,3,0,12,11,6,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step150991 : Forces 14 118 14 [1,4,0,9,0,0,7,3,13,12,11,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step114291 : Forces 14 118 13 [1,4,0,9,0,0,7,3,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step150987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150988⟩, True.intro⟩, step150989⟩, step150990⟩, True.intro⟩, True.intro⟩, step150991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67827 : Forces 14 118 12 [1,4,0,9,0,0,7,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step114286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114287⟩, True.intro⟩, step114288⟩, step114289⟩, True.intro⟩, True.intro⟩, step114290⟩, step114291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35706 : Forces 14 118 11 [1,4,0,9,0,0,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67822⟩, True.intro⟩, step67823⟩, step67824⟩, True.intro⟩, True.intro⟩, step67825⟩, step67826⟩, step67827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18912 : Forces 14 118 10 [1,4,0,9,0,0,7,3,0,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step35706
  decide +kernel

theorem step67828 : Forces 14 118 12 [1,4,0,0,9,0,7,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step67829 : Forces 14 118 12 [1,4,11,0,9,0,7,3,0,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6db5ca4a0524e4c831468a41852082902),(1,p 0x6db54a4a0524e44831458a41842082102),(1,p 0xdaa99294073182108)] ?_
  decide +kernel

theorem step114292 : Forces 14 118 13 [1,4,0,11,9,0,7,3,0,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114293 : Forces 14 118 13 [1,4,12,11,9,0,7,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step114294 : Forces 14 118 13 [1,4,0,11,9,12,7,3,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xdb6b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step114295 : Forces 14 118 13 [1,4,0,11,9,0,7,3,12,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x36d96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step114296 : Forces 14 118 13 [1,4,0,11,9,0,7,3,0,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step114297 : Forces 14 118 13 [1,4,0,11,9,0,7,3,0,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step67830 : Forces 14 118 12 [1,4,0,11,9,0,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step114292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114293⟩, True.intro⟩, True.intro⟩, step114294⟩, True.intro⟩, True.intro⟩, step114295⟩, step114296⟩, step114297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67831 : Forces 14 118 12 [1,4,0,0,9,11,7,3,0,0,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x36daa5250292712930d2c418820c2)] ?_
  decide +kernel

theorem step114298 : Forces 14 118 13 [1,4,0,0,9,0,7,3,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step114299 : Forces 14 118 13 [1,4,12,0,9,0,7,3,11,0,0,6,2] [] Required := by
  refine priced 9999 [(145,p 0x36d98a48a520528e4c831468a41852082902),(580,p 0x36d96a48a520528e4c831468a41852082902),(145,p 0x36d96a48a520528e4c831458a41852082902),(289,p 0x36d96a48a520528e4c831458a41842082102),(580,p 0xd94a5073182108)] ?_
  decide +kernel

theorem step114300 : Forces 14 118 13 [1,4,0,12,9,0,7,3,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step114301 : Forces 14 118 13 [1,4,0,0,9,12,7,3,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step114302 : Forces 14 118 13 [1,4,0,0,9,0,7,3,11,12,0,6,2] [] Required := by
  refine priced 10001 [(152,p 0x366ad4356916b40b59c992628f2c518828c2),(151,p 0x1b356a1ab48b5a0992628f2c518828c2),(152,p 0x1b356a1ab48b5a0990628f2c518828c2),(303,p 0xd9ab50b5a4990628d2c518828c2),(454,p 0xd9ab50b5a4990628b2c418820c2)] ?_
  decide +kernel

theorem step114303 : Forces 14 118 13 [1,4,0,0,9,0,7,3,11,0,12,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c992629134518828c2),(1,p 0xa52878c628b1c318818c2),(1,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step67832 : Forces 14 118 12 [1,4,0,0,9,0,7,3,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step114298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114299⟩, step114300⟩, True.intro⟩, step114301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114302⟩, step114303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114304 : Forces 14 118 13 [1,4,0,0,9,0,7,3,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114305 : Forces 14 118 13 [1,4,12,0,9,0,7,3,0,11,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c831468a41852082902),(1,p 0x366ad45ca4a0524e44831458a41842082102),(1,p 0x366ad454a4a04a4e44831458841842082102)] ?_
  decide +kernel

theorem step150992 : Forces 14 118 14 [1,4,0,12,9,0,7,3,0,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step150993 : Forces 14 118 14 [1,4,13,12,9,0,7,3,0,11,0,6,2] [] Required := by
  refine priced 9999 [(435,p 0x366ad45cb4a0524e4c83143988),(435,p 0x366ad45cb4a0524e4483143188),(434,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step150994 : Forces 14 118 14 [1,4,0,12,9,13,7,3,0,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step150995 : Forces 14 118 14 [1,4,0,12,9,0,7,3,13,11,0,6,2] [] Required := by
  refine priced 8 [(1,p 0xd9ab50b5a45ad04c831431882c518820c2)] ?_
  decide +kernel

theorem step150996 : Forces 14 118 14 [1,4,0,12,9,0,7,3,0,11,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step114306 : Forces 14 118 13 [1,4,0,12,9,0,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step150992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150993⟩, True.intro⟩, True.intro⟩, step150994⟩, True.intro⟩, True.intro⟩, step150995⟩, True.intro⟩, step150996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114307 : Forces 14 118 13 [1,4,0,0,9,12,7,3,0,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a2e5250292712930d2c418820c2),(1,p 0xd9ab515292812938d24418820c2)] ?_
  decide +kernel

theorem step114308 : Forces 14 118 13 [1,4,0,0,9,0,7,3,12,11,0,6,2] [] Required := by
  refine priced 10001 [(152,p 0x366ad4356916b40b59c992628f2c518828c2),(151,p 0x1b356a1ab48b5a0992628f2c518828c2),(152,p 0x1b356a1ab48b5a0990628f2c518828c2),(303,p 0xd9ab50b5a4990628d2c518828c2),(454,p 0xd9ab50b5a4990628b2c418820c2)] ?_
  decide +kernel

theorem step150997 : Forces 14 118 14 [1,4,0,0,9,0,7,3,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150998 : Forces 14 118 14 [1,4,13,0,9,0,7,3,0,11,12,6,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step168541 : Forces 14 118 15 [1,4,0,13,9,0,7,3,0,11,12,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168542 : Forces 14 118 15 [1,4,14,13,9,0,7,3,0,11,12,6,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step168543 : Forces 14 118 15 [1,4,0,13,9,14,7,3,0,11,12,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step168544 : Forces 14 118 15 [1,4,0,13,9,0,7,3,14,11,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150999 : Forces 14 118 14 [1,4,0,13,9,0,7,3,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step168541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168542⟩, True.intro⟩, True.intro⟩, step168543⟩, True.intro⟩, True.intro⟩, step168544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151000 : Forces 14 118 14 [1,4,0,0,9,13,7,3,0,11,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step151001 : Forces 14 118 14 [1,4,0,0,9,0,7,3,13,11,12,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step114309 : Forces 14 118 13 [1,4,0,0,9,0,7,3,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step150997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150998⟩, step150999⟩, True.intro⟩, step151000⟩, True.intro⟩, True.intro⟩, step151001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67833 : Forces 14 118 12 [1,4,0,0,9,0,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step114304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114305⟩, step114306⟩, True.intro⟩, step114307⟩, True.intro⟩, True.intro⟩, step114308⟩, True.intro⟩, step114309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114310 : Forces 14 118 13 [1,4,0,0,9,0,7,3,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114311 : Forces 14 118 13 [1,4,12,0,9,0,7,3,0,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step151002 : Forces 14 118 14 [1,4,0,12,9,0,7,3,0,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step151003 : Forces 14 118 14 [1,4,13,12,9,0,7,3,0,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168545 : Forces 14 118 15 [1,4,0,12,9,13,7,3,0,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step168546 : Forces 14 118 15 [1,4,14,12,9,13,7,3,0,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168547 : Forces 14 118 15 [1,4,0,12,9,13,7,3,14,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step168548 : Forces 14 118 15 [1,4,0,12,9,13,7,3,0,14,11,6,2] [] Required := by
  refine priced 10000 [(217,p 0x1b352816938a4984a4a34518828c2),(1305,p 0x54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step151004 : Forces 14 118 14 [1,4,0,12,9,13,7,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step168545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168547⟩, step168548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168549 : Forces 14 118 15 [1,4,0,12,9,0,7,3,13,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168550 : Forces 14 118 15 [1,4,14,12,9,0,7,3,13,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168551 : Forces 14 118 15 [1,4,0,12,9,14,7,3,13,0,11,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step168552 : Forces 14 118 15 [1,4,0,12,9,0,7,3,13,14,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step151005 : Forces 14 118 14 [1,4,0,12,9,0,7,3,13,0,11,6,2] [] Required := by
  refine splitGap ?_ step168549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168550⟩, True.intro⟩, True.intro⟩, step168551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168553 : Forces 14 118 15 [1,4,0,12,9,0,7,3,0,13,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168554 : Forces 14 118 15 [1,4,14,12,9,0,7,3,0,13,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168555 : Forces 14 118 15 [1,4,0,12,9,14,7,3,0,13,11,6,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step168556 : Forces 14 118 15 [1,4,0,12,9,0,7,3,14,13,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step151006 : Forces 14 118 14 [1,4,0,12,9,0,7,3,0,13,11,6,2] [] Required := by
  refine splitGap ?_ step168553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168554⟩, True.intro⟩, True.intro⟩, step168555⟩, True.intro⟩, True.intro⟩, step168556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114312 : Forces 14 118 13 [1,4,0,12,9,0,7,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step151002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151003⟩, True.intro⟩, True.intro⟩, step151004⟩, True.intro⟩, True.intro⟩, step151005⟩, step151006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114313 : Forces 14 118 13 [1,4,0,0,9,12,7,3,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step114314 : Forces 14 118 13 [1,4,0,0,9,0,7,3,12,0,11,6,2] [] Required := by
  refine priced 33 [(2,p 0x1b35491aa40b51c99262912c518828c2),(2,p 0xa52888c628b1c318818c2),(3,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step151007 : Forces 14 118 14 [1,4,0,0,9,0,7,3,0,12,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step151008 : Forces 14 118 14 [1,4,13,0,9,0,7,3,0,12,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168557 : Forces 14 118 15 [1,4,0,13,9,0,7,3,0,12,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168558 : Forces 14 118 15 [1,4,14,13,9,0,7,3,0,12,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168559 : Forces 14 118 15 [1,4,0,13,9,14,7,3,0,12,11,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step168560 : Forces 14 118 15 [1,4,0,13,9,0,7,3,14,12,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step151009 : Forces 14 118 14 [1,4,0,13,9,0,7,3,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step168557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168558⟩, True.intro⟩, True.intro⟩, step168559⟩, True.intro⟩, True.intro⟩, step168560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151010 : Forces 14 118 14 [1,4,0,0,9,13,7,3,0,12,11,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step151011 : Forces 14 118 14 [1,4,0,0,9,0,7,3,13,12,11,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step114315 : Forces 14 118 13 [1,4,0,0,9,0,7,3,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step151007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151008⟩, step151009⟩, True.intro⟩, step151010⟩, True.intro⟩, True.intro⟩, step151011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67834 : Forces 14 118 12 [1,4,0,0,9,0,7,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step114310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114311⟩, step114312⟩, True.intro⟩, step114313⟩, True.intro⟩, True.intro⟩, step114314⟩, step114315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35707 : Forces 14 118 11 [1,4,0,0,9,0,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67829⟩, step67830⟩, True.intro⟩, step67831⟩, True.intro⟩, True.intro⟩, step67832⟩, step67833⟩, step67834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18913 : Forces 14 118 10 [1,4,0,0,9,0,7,3,0,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step35707
  decide +kernel

theorem step18914 : Forces 14 118 10 [1,4,0,0,0,9,7,3,0,0,0,6,2] [] Required := by
  refine priced 10002 [(444,p 0xdb6a94940a49c4a4c44f24418820c2),(445,p 0xdb6a94940949c4a4c44f24418820c2),(222,p 0xdb6a94940949c4a4c44d24418820c2),(222,p 0xdb6a94940949c4a4c44b24418820c2),(223,p 0x6db54a4a04a4e3cb24418820c2),(222,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step18915 : Forces 14 118 10 [1,4,0,0,0,0,7,3,9,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a3934cf2c518828c2),(1,p 0x36a94a4912cb24318818c2)] ?_
  decide +kernel

theorem step18916 : Forces 14 118 10 [1,4,0,0,0,0,7,3,0,9,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step67835 : Forces 14 118 12 [1,4,0,0,0,0,7,3,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step67836 : Forces 14 118 12 [1,4,11,0,0,0,7,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114316 : Forces 14 118 13 [1,4,0,11,0,0,7,3,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step114317 : Forces 14 118 13 [1,4,12,11,0,0,7,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151012 : Forces 14 118 14 [1,4,0,11,12,0,7,3,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step151013 : Forces 14 118 14 [1,4,13,11,12,0,7,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151014 : Forces 14 118 14 [1,4,0,11,12,13,7,3,0,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step151015 : Forces 14 118 14 [1,4,0,11,12,0,7,3,13,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step168561 : Forces 14 118 15 [1,4,0,11,12,0,7,3,0,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168562 : Forces 14 118 15 [1,4,14,11,12,0,7,3,0,13,9,6,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step183391 : Forces 14 118 17 [1,4,0,11,12,14,7,3,0,13,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step183392 : Forces 14 118 17 [1,4,16,11,12,14,7,3,0,13,9,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step183393 : Forces 14 118 17 [1,4,0,11,12,14,7,3,16,13,9,6,2] [] Required := by
  refine collision 3 7 8 12 44 ?_
  decide +kernel

theorem step177805 : Forces 14 118 16 [1,4,0,11,12,14,7,3,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step183391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168563 : Forces 14 118 15 [1,4,0,11,12,14,7,3,0,13,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177805
  decide +kernel

theorem step168564 : Forces 14 118 15 [1,4,0,11,12,0,7,3,14,13,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step151016 : Forces 14 118 14 [1,4,0,11,12,0,7,3,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step168561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168562⟩, True.intro⟩, True.intro⟩, step168563⟩, True.intro⟩, True.intro⟩, step168564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114318 : Forces 14 118 13 [1,4,0,11,12,0,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step151012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151013⟩, True.intro⟩, True.intro⟩, step151014⟩, True.intro⟩, True.intro⟩, step151015⟩, step151016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114319 : Forces 14 118 13 [1,4,0,11,0,12,7,3,0,0,9,6,2] [] Required := by
  refine priced 10000 [(417,p 0x1b5ca4a0524e252622314824418820c2),(833,p 0xdaa525025271e314824418820c2),(833,p 0xba64a5025271a29481c318818c2)] ?_
  decide +kernel

theorem step114320 : Forces 14 118 13 [1,4,0,11,0,0,7,3,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114321 : Forces 14 118 13 [1,4,0,11,0,0,7,3,0,12,9,6,2] [] Required := by
  refine priced 10 [(1,p 0xa94940949c89e314824418820c2),(1,p 0xa94940949c89a294824318818c2)] ?_
  decide +kernel

theorem step67837 : Forces 14 118 12 [1,4,0,11,0,0,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step114316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114317⟩, True.intro⟩, step114318⟩, step114319⟩, True.intro⟩, True.intro⟩, step114320⟩, step114321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114322 : Forces 14 118 13 [1,4,0,0,11,0,7,3,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114323 : Forces 14 118 13 [1,4,12,0,11,0,7,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151017 : Forces 14 118 14 [1,4,0,12,11,0,7,3,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step151018 : Forces 14 118 14 [1,4,13,12,11,0,7,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151019 : Forces 14 118 14 [1,4,0,12,11,13,7,3,0,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step151020 : Forces 14 118 14 [1,4,0,12,11,0,7,3,13,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step168565 : Forces 14 118 15 [1,4,0,12,11,0,7,3,0,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168566 : Forces 14 118 15 [1,4,14,12,11,0,7,3,0,13,9,6,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step183394 : Forces 14 118 17 [1,4,0,12,11,14,7,3,0,13,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step183395 : Forces 14 118 17 [1,4,16,12,11,14,7,3,0,13,9,6,2] [] Required := by
  refine collision 2 4 9 12 28 ?_
  decide +kernel

theorem step183396 : Forces 14 118 17 [1,4,0,12,11,14,7,3,16,13,9,6,2] [] Required := by
  refine collision 3 7 8 12 44 ?_
  decide +kernel

theorem step177806 : Forces 14 118 16 [1,4,0,12,11,14,7,3,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step183394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168567 : Forces 14 118 15 [1,4,0,12,11,14,7,3,0,13,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177806
  decide +kernel

theorem step168568 : Forces 14 118 15 [1,4,0,12,11,0,7,3,14,13,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step151021 : Forces 14 118 14 [1,4,0,12,11,0,7,3,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step168565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168566⟩, True.intro⟩, True.intro⟩, step168567⟩, True.intro⟩, True.intro⟩, step168568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114324 : Forces 14 118 13 [1,4,0,12,11,0,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step151017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151018⟩, True.intro⟩, True.intro⟩, step151019⟩, True.intro⟩, True.intro⟩, step151020⟩, step151021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114325 : Forces 14 118 13 [1,4,0,0,11,12,7,3,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x6d5292812938d24418820c2),(1,p 0x5d5252812938b1c318818c2)] ?_
  decide +kernel

theorem step114326 : Forces 14 118 13 [1,4,0,0,11,0,7,3,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114327 : Forces 14 118 13 [1,4,0,0,11,0,7,3,0,12,9,6,2] [] Required := by
  refine priced 4 [(1,p 0xa92940949c88c628b24318818c2)] ?_
  decide +kernel

theorem step67838 : Forces 14 118 12 [1,4,0,0,11,0,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step114322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114323⟩, step114324⟩, True.intro⟩, step114325⟩, True.intro⟩, True.intro⟩, step114326⟩, step114327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67839 : Forces 14 118 12 [1,4,0,0,0,11,7,3,0,0,9,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x1b5494a04a4e3cb24318818c2),(1428,p 0x174c94a04a4e34b1c318818c2)] ?_
  decide +kernel

theorem step67840 : Forces 14 118 12 [1,4,0,0,0,0,7,3,11,0,9,6,2] [] Required := by
  refine priced 9999 [(476,p 0x366a9235481aa3954d12c518828c2),(1905,p 0x14a50f2c91c318818c2),(2381,p 0x162108)] ?_
  decide +kernel

theorem step67841 : Forces 14 118 12 [1,4,0,0,0,0,7,3,0,11,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x15292812939144b24418820c2),(1,p 0x15292812939134b24318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step35708 : Forces 14 118 11 [1,4,0,0,0,0,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step67835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67836⟩, step67837⟩, step67838⟩, step67839⟩, True.intro⟩, True.intro⟩, step67840⟩, step67841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18917 : Forces 14 118 10 [1,4,0,0,0,0,7,3,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step35708
  decide +kernel

theorem step9777 : Forces 14 118 9 [1,4,0,0,0,0,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step18910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18911⟩, step18912⟩, step18913⟩, step18914⟩, True.intro⟩, True.intro⟩, step18915⟩, step18916⟩, step18917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4123 : Forces 14 118 8 [1,4,0,0,0,0,7,3,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9777
  decide +kernel

end Pure14L118
