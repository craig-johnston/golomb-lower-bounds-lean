import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27048 : Forces 14 118 11 [1,3,0,5,0,0,0,7,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step27049 : Forces 14 118 11 [1,3,10,5,0,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8a94941544f18a40a51852882942),(454,p 0x6cd5a8a94941344d14a40a51852882942),(909,p 0x1b316a2a52504d13452902946)] ?_
  decide +kernel

theorem step27050 : Forces 14 118 11 [1,3,0,5,10,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 10003 [(171,p 0x6cd5a8d9a94154c8314418834618830c2),(256,p 0x6cd5a8d9694154c8314418834518828c2),(342,p 0x6cd5a8d96941544831439882c518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(171,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step49954 : Forces 14 118 12 [1,3,0,5,0,10,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49955 : Forces 14 118 12 [1,3,11,5,0,10,0,7,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step49956 : Forces 14 118 12 [1,3,0,5,11,10,0,7,0,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step88285 : Forces 14 118 13 [1,3,0,5,0,10,11,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88286 : Forces 14 118 13 [1,3,12,5,0,10,11,7,0,9,0,6,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step133619 : Forces 14 118 14 [1,3,0,5,12,10,11,7,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133620 : Forces 14 118 14 [1,3,13,5,12,10,11,7,0,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step133621 : Forces 14 118 14 [1,3,0,5,12,10,11,7,13,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step133622 : Forces 14 118 14 [1,3,0,5,12,10,11,7,0,9,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step88287 : Forces 14 118 13 [1,3,0,5,12,10,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step133619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133621⟩, True.intro⟩, step133622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88288 : Forces 14 118 13 [1,3,0,5,0,10,11,7,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step88289 : Forces 14 118 13 [1,3,0,5,0,10,11,7,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step49957 : Forces 14 118 12 [1,3,0,5,0,10,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step88285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88286⟩, True.intro⟩, step88287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88288⟩, True.intro⟩, step88289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88290 : Forces 14 118 13 [1,3,0,5,0,10,0,7,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step88291 : Forces 14 118 13 [1,3,12,5,0,10,0,7,11,9,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step88292 : Forces 14 118 13 [1,3,0,5,12,10,0,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step133623 : Forces 14 118 14 [1,3,0,5,0,10,12,7,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133624 : Forces 14 118 14 [1,3,13,5,0,10,12,7,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step133625 : Forces 14 118 14 [1,3,0,5,13,10,12,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133626 : Forces 14 118 14 [1,3,0,5,0,10,12,7,11,9,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step88293 : Forces 14 118 13 [1,3,0,5,0,10,12,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step133623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133624⟩, True.intro⟩, step133625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88294 : Forces 14 118 13 [1,3,0,5,0,10,0,7,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49958 : Forces 14 118 12 [1,3,0,5,0,10,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step88290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88291⟩, True.intro⟩, step88292⟩, True.intro⟩, step88293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88295 : Forces 14 118 13 [1,3,0,5,0,10,0,7,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step88296 : Forces 14 118 13 [1,3,12,5,0,10,0,7,0,9,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88297 : Forces 14 118 13 [1,3,0,5,12,10,0,7,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88298 : Forces 14 118 13 [1,3,0,5,0,10,12,7,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step88299 : Forces 14 118 13 [1,3,0,5,0,10,0,7,12,9,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step49959 : Forces 14 118 12 [1,3,0,5,0,10,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step88295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88296⟩, True.intro⟩, step88297⟩, True.intro⟩, step88298⟩, True.intro⟩, step88299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27051 : Forces 14 118 11 [1,3,0,5,0,10,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step49954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49955⟩, True.intro⟩, step49956⟩, True.intro⟩, step49957⟩, True.intro⟩, step49958⟩, True.intro⟩, step49959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49960 : Forces 14 118 12 [1,3,0,5,0,0,10,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49961 : Forces 14 118 12 [1,3,11,5,0,0,10,7,0,9,0,6,2] [] Required := by
  refine priced 10001 [(588,p 0x366ad45ca4a0524e4d118a40a51852882942),(588,p 0xd98b51529281293913452902946),(589,p 0xd98b51525281293913452902946)] ?_
  decide +kernel

theorem step88300 : Forces 14 118 13 [1,3,0,5,11,0,10,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step88301 : Forces 14 118 13 [1,3,12,5,11,0,10,7,0,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step88302 : Forces 14 118 13 [1,3,0,5,11,12,10,7,0,9,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(257,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step88303 : Forces 14 118 13 [1,3,0,5,11,0,10,7,12,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step133627 : Forces 14 118 14 [1,3,0,5,11,0,10,7,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step133628 : Forces 14 118 14 [1,3,13,5,11,0,10,7,0,9,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133629 : Forces 14 118 14 [1,3,0,5,11,13,10,7,0,9,12,6,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step133630 : Forces 14 118 14 [1,3,0,5,11,0,10,7,13,9,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step88304 : Forces 14 118 13 [1,3,0,5,11,0,10,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step133627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133628⟩, True.intro⟩, True.intro⟩, step133629⟩, True.intro⟩, True.intro⟩, step133630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49962 : Forces 14 118 12 [1,3,0,5,11,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step88300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88301⟩, True.intro⟩, True.intro⟩, step88302⟩, True.intro⟩, True.intro⟩, step88303⟩, True.intro⟩, step88304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88305 : Forces 14 118 13 [1,3,0,5,0,11,10,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88306 : Forces 14 118 13 [1,3,12,5,0,11,10,7,0,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step88307 : Forces 14 118 13 [1,3,0,5,12,11,10,7,0,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step88308 : Forces 14 118 13 [1,3,0,5,0,11,10,7,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step88309 : Forces 14 118 13 [1,3,0,5,0,11,10,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step49963 : Forces 14 118 12 [1,3,0,5,0,11,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step88305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88306⟩, True.intro⟩, step88307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88308⟩, True.intro⟩, step88309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88310 : Forces 14 118 13 [1,3,0,5,0,0,10,7,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step88311 : Forces 14 118 13 [1,3,12,5,0,0,10,7,11,9,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step88312 : Forces 14 118 13 [1,3,0,5,12,0,10,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step133631 : Forces 14 118 14 [1,3,0,5,0,12,10,7,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133632 : Forces 14 118 14 [1,3,13,5,0,12,10,7,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step133633 : Forces 14 118 14 [1,3,0,5,13,12,10,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133634 : Forces 14 118 14 [1,3,0,5,0,12,10,7,11,9,13,6,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step88313 : Forces 14 118 13 [1,3,0,5,0,12,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step133631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133632⟩, True.intro⟩, step133633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88314 : Forces 14 118 13 [1,3,0,5,0,0,10,7,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49964 : Forces 14 118 12 [1,3,0,5,0,0,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step88310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88311⟩, True.intro⟩, step88312⟩, step88313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49965 : Forces 14 118 12 [1,3,0,5,0,0,10,7,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step27052 : Forces 14 118 11 [1,3,0,5,0,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step49960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49961⟩, True.intro⟩, step49962⟩, step49963⟩, True.intro⟩, True.intro⟩, step49964⟩, True.intro⟩, step49965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49966 : Forces 14 118 12 [1,3,0,5,0,0,0,7,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step49967 : Forces 14 118 12 [1,3,11,5,0,0,0,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 8 10 19 ?_
  decide +kernel

theorem step49968 : Forces 14 118 12 [1,3,0,5,11,0,0,7,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step88315 : Forces 14 118 13 [1,3,0,5,0,11,0,7,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step88316 : Forces 14 118 13 [1,3,12,5,0,11,0,7,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step88317 : Forces 14 118 13 [1,3,0,5,12,11,0,7,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step88318 : Forces 14 118 13 [1,3,0,5,0,11,12,7,10,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step88319 : Forces 14 118 13 [1,3,0,5,0,11,0,7,10,9,12,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49969 : Forces 14 118 12 [1,3,0,5,0,11,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step88315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88316⟩, True.intro⟩, step88317⟩, True.intro⟩, step88318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88320 : Forces 14 118 13 [1,3,0,5,0,0,11,7,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step88321 : Forces 14 118 13 [1,3,12,5,0,0,11,7,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step88322 : Forces 14 118 13 [1,3,0,5,12,0,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step133635 : Forces 14 118 14 [1,3,0,5,0,12,11,7,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133636 : Forces 14 118 14 [1,3,13,5,0,12,11,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step133637 : Forces 14 118 14 [1,3,0,5,13,12,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step133638 : Forces 14 118 14 [1,3,0,5,0,12,11,7,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step88323 : Forces 14 118 13 [1,3,0,5,0,12,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step133635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133636⟩, True.intro⟩, step133637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88324 : Forces 14 118 13 [1,3,0,5,0,0,11,7,10,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step49970 : Forces 14 118 12 [1,3,0,5,0,0,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step88320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88321⟩, True.intro⟩, step88322⟩, step88323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49971 : Forces 14 118 12 [1,3,0,5,0,0,0,7,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27053 : Forces 14 118 11 [1,3,0,5,0,0,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step49966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49967⟩, True.intro⟩, step49968⟩, step49969⟩, step49970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49972 : Forces 14 118 12 [1,3,0,5,0,0,0,7,0,9,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a9a2394834518828c2),(2,p 0x1529282689e314824418820c2),(2,p 0x4c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step49973 : Forces 14 118 12 [1,3,11,5,0,0,0,7,0,9,10,6,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step49974 : Forces 14 118 12 [1,3,0,5,11,0,0,7,0,9,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step88325 : Forces 14 118 13 [1,3,0,5,0,11,0,7,0,9,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step88326 : Forces 14 118 13 [1,3,12,5,0,11,0,7,0,9,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step133639 : Forces 14 118 14 [1,3,0,5,12,11,0,7,0,9,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step133640 : Forces 14 118 14 [1,3,13,5,12,11,0,7,0,9,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step160881 : Forces 14 118 15 [1,3,0,5,12,11,13,7,0,9,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step160882 : Forces 14 118 15 [1,3,14,5,12,11,13,7,0,9,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step160883 : Forces 14 118 15 [1,3,0,5,12,11,13,7,14,9,10,6,2] [] Required := by
  refine collision 3 7 8 13 41 ?_
  decide +kernel

theorem step133641 : Forces 14 118 14 [1,3,0,5,12,11,13,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step160881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133642 : Forces 14 118 14 [1,3,0,5,12,11,0,7,13,9,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step88327 : Forces 14 118 13 [1,3,0,5,12,11,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step133639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133641⟩, True.intro⟩, step133642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88328 : Forces 14 118 13 [1,3,0,5,0,11,12,7,0,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step88329 : Forces 14 118 13 [1,3,0,5,0,11,0,7,12,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step49975 : Forces 14 118 12 [1,3,0,5,0,11,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step88325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88326⟩, True.intro⟩, step88327⟩, True.intro⟩, step88328⟩, True.intro⟩, step88329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49976 : Forces 14 118 12 [1,3,0,5,0,0,11,7,0,9,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step49977 : Forces 14 118 12 [1,3,0,5,0,0,0,7,11,9,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step27054 : Forces 14 118 11 [1,3,0,5,0,0,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step49972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49973⟩, True.intro⟩, step49974⟩, step49975⟩, step49976⟩, True.intro⟩, step49977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14096 : Forces 14 118 10 [1,3,0,5,0,0,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step27048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27049⟩, True.intro⟩, step27050⟩, step27051⟩, step27052⟩, True.intro⟩, step27053⟩, True.intro⟩, step27054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27055 : Forces 14 118 11 [1,3,0,5,0,0,0,7,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step27056 : Forces 14 118 11 [1,3,10,5,0,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step27057 : Forces 14 118 11 [1,3,0,5,10,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step49978 : Forces 14 118 12 [1,3,0,5,0,10,0,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49979 : Forces 14 118 12 [1,3,11,5,0,10,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step88330 : Forces 14 118 13 [1,3,0,5,11,10,0,7,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step88331 : Forces 14 118 13 [1,3,12,5,11,10,0,7,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step133643 : Forces 14 118 14 [1,3,0,5,11,10,12,7,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step133644 : Forces 14 118 14 [1,3,13,5,11,10,12,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step160884 : Forces 14 118 15 [1,3,0,5,11,10,12,7,13,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160885 : Forces 14 118 15 [1,3,14,5,11,10,12,7,13,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step160886 : Forces 14 118 15 [1,3,0,5,11,10,12,7,13,14,9,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step133645 : Forces 14 118 14 [1,3,0,5,11,10,12,7,13,0,9,6,2] [] Required := by
  refine splitGap ?_ step160884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133646 : Forces 14 118 14 [1,3,0,5,11,10,12,7,0,13,9,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step88332 : Forces 14 118 13 [1,3,0,5,11,10,12,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step133643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133645⟩, step133646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133647 : Forces 14 118 14 [1,3,0,5,11,10,0,7,12,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step133648 : Forces 14 118 14 [1,3,13,5,11,10,0,7,12,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step160887 : Forces 14 118 15 [1,3,0,5,11,10,13,7,12,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160888 : Forces 14 118 15 [1,3,14,5,11,10,13,7,12,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step160889 : Forces 14 118 15 [1,3,0,5,11,10,13,7,12,14,9,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step133649 : Forces 14 118 14 [1,3,0,5,11,10,13,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step160887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133650 : Forces 14 118 14 [1,3,0,5,11,10,0,7,12,13,9,6,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step88333 : Forces 14 118 13 [1,3,0,5,11,10,0,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step133647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133649⟩, True.intro⟩, True.intro⟩, step133650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88334 : Forces 14 118 13 [1,3,0,5,11,10,0,7,0,12,9,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step49980 : Forces 14 118 12 [1,3,0,5,11,10,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step88330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88332⟩, True.intro⟩, step88333⟩, step88334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88335 : Forces 14 118 13 [1,3,0,5,0,10,11,7,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88336 : Forces 14 118 13 [1,3,12,5,0,10,11,7,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88337 : Forces 14 118 13 [1,3,0,5,12,10,11,7,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133651 : Forces 14 118 14 [1,3,0,5,0,10,11,7,12,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133652 : Forces 14 118 14 [1,3,13,5,0,10,11,7,12,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133653 : Forces 14 118 14 [1,3,0,5,13,10,11,7,12,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step133654 : Forces 14 118 14 [1,3,0,5,0,10,11,7,12,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step88338 : Forces 14 118 13 [1,3,0,5,0,10,11,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step133651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133652⟩, True.intro⟩, step133653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88339 : Forces 14 118 13 [1,3,0,5,0,10,11,7,0,12,9,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step49981 : Forces 14 118 12 [1,3,0,5,0,10,11,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step88335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88336⟩, True.intro⟩, step88337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88338⟩, step88339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88340 : Forces 14 118 13 [1,3,0,5,0,10,0,7,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88341 : Forces 14 118 13 [1,3,12,5,0,10,0,7,11,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88342 : Forces 14 118 13 [1,3,0,5,12,10,0,7,11,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133655 : Forces 14 118 14 [1,3,0,5,0,10,12,7,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133656 : Forces 14 118 14 [1,3,13,5,0,10,12,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133657 : Forces 14 118 14 [1,3,0,5,13,10,12,7,11,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133658 : Forces 14 118 14 [1,3,0,5,0,10,12,7,11,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step88343 : Forces 14 118 13 [1,3,0,5,0,10,12,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step133655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133656⟩, True.intro⟩, step133657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88344 : Forces 14 118 13 [1,3,0,5,0,10,0,7,11,12,9,6,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step49982 : Forces 14 118 12 [1,3,0,5,0,10,0,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step88340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88341⟩, True.intro⟩, step88342⟩, True.intro⟩, step88343⟩, True.intro⟩, True.intro⟩, step88344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88345 : Forces 14 118 13 [1,3,0,5,0,10,0,7,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step88346 : Forces 14 118 13 [1,3,12,5,0,10,0,7,0,11,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88347 : Forces 14 118 13 [1,3,0,5,12,10,0,7,0,11,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133659 : Forces 14 118 14 [1,3,0,5,0,10,12,7,0,11,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step133660 : Forces 14 118 14 [1,3,13,5,0,10,12,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133661 : Forces 14 118 14 [1,3,0,5,13,10,12,7,0,11,9,6,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step133662 : Forces 14 118 14 [1,3,0,5,0,10,12,7,13,11,9,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step88348 : Forces 14 118 13 [1,3,0,5,0,10,12,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step133659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133660⟩, True.intro⟩, step133661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88349 : Forces 14 118 13 [1,3,0,5,0,10,0,7,12,11,9,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49983 : Forces 14 118 12 [1,3,0,5,0,10,0,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step88345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88346⟩, True.intro⟩, step88347⟩, True.intro⟩, step88348⟩, True.intro⟩, step88349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27058 : Forces 14 118 11 [1,3,0,5,0,10,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step49978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49979⟩, True.intro⟩, step49980⟩, True.intro⟩, step49981⟩, True.intro⟩, step49982⟩, step49983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27059 : Forces 14 118 11 [1,3,0,5,0,0,10,7,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step27060 : Forces 14 118 11 [1,3,0,5,0,0,0,7,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step49984 : Forces 14 118 12 [1,3,0,5,0,0,0,7,0,10,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a9a2394834518828c2),(2,p 0x1529282689e314824418820c2),(2,p 0x4c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step49985 : Forces 14 118 12 [1,3,11,5,0,0,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step88350 : Forces 14 118 13 [1,3,0,5,11,0,0,7,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step88351 : Forces 14 118 13 [1,3,12,5,11,0,0,7,0,10,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step133663 : Forces 14 118 14 [1,3,0,5,11,12,0,7,0,10,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step133664 : Forces 14 118 14 [1,3,13,5,11,12,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133665 : Forces 14 118 14 [1,3,0,5,11,12,13,7,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step133666 : Forces 14 118 14 [1,3,0,5,11,12,0,7,13,10,9,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step88352 : Forces 14 118 13 [1,3,0,5,11,12,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step133663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133665⟩, True.intro⟩, step133666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88353 : Forces 14 118 13 [1,3,0,5,11,0,12,7,0,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step88354 : Forces 14 118 13 [1,3,0,5,11,0,0,7,12,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step49986 : Forces 14 118 12 [1,3,0,5,11,0,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step88350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88351⟩, True.intro⟩, True.intro⟩, step88352⟩, step88353⟩, True.intro⟩, step88354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88355 : Forces 14 118 13 [1,3,0,5,0,11,0,7,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step88356 : Forces 14 118 13 [1,3,12,5,0,11,0,7,0,10,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88357 : Forces 14 118 13 [1,3,0,5,12,11,0,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step88358 : Forces 14 118 13 [1,3,0,5,0,11,12,7,0,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step88359 : Forces 14 118 13 [1,3,0,5,0,11,0,7,12,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step49987 : Forces 14 118 12 [1,3,0,5,0,11,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step88355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88356⟩, True.intro⟩, step88357⟩, True.intro⟩, step88358⟩, True.intro⟩, step88359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88360 : Forces 14 118 13 [1,3,0,5,0,0,11,7,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step88361 : Forces 14 118 13 [1,3,12,5,0,0,11,7,0,10,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88362 : Forces 14 118 13 [1,3,0,5,12,0,11,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step88363 : Forces 14 118 13 [1,3,0,5,0,12,11,7,0,10,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step88364 : Forces 14 118 13 [1,3,0,5,0,0,11,7,12,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step49988 : Forces 14 118 12 [1,3,0,5,0,0,11,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step88360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88361⟩, True.intro⟩, step88362⟩, step88363⟩, True.intro⟩, True.intro⟩, step88364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49989 : Forces 14 118 12 [1,3,0,5,0,0,0,7,11,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step27061 : Forces 14 118 11 [1,3,0,5,0,0,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step49984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49985⟩, True.intro⟩, step49986⟩, step49987⟩, step49988⟩, True.intro⟩, step49989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14097 : Forces 14 118 10 [1,3,0,5,0,0,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step27055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27056⟩, True.intro⟩, step27057⟩, step27058⟩, step27059⟩, True.intro⟩, step27060⟩, step27061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14098 : Forces 14 118 10 [1,3,0,5,0,0,0,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step14099 : Forces 14 118 10 [1,3,9,5,0,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a925d54d11ca40c51852882942),(1,p 0x1b54a5249a27962948)] ?_
  decide +kernel

theorem step27062 : Forces 14 118 11 [1,3,0,5,9,0,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step27063 : Forces 14 118 11 [1,3,10,5,9,0,0,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step27064 : Forces 14 118 11 [1,3,0,5,9,10,0,0,7,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step27065 : Forces 14 118 11 [1,3,0,5,9,0,10,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(167,p 0x6db35492e520e4c9314418834618830c2),(500,p 0x6db35492e520e4c8314398834518828c2),(166,p 0x6db35492a4a0e4c831439882c518828c2),(167,p 0x6db2d492a4a0e44731439882c518828c2),(667,p 0xb5ac4210)] ?_
  decide +kernel

theorem step49990 : Forces 14 118 12 [1,3,0,5,9,0,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step49991 : Forces 14 118 12 [1,3,11,5,9,0,0,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step49992 : Forces 14 118 12 [1,3,0,5,9,11,0,10,7,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step88365 : Forces 14 118 13 [1,3,0,5,9,0,11,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step88366 : Forces 14 118 13 [1,3,12,5,9,0,11,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step88367 : Forces 14 118 13 [1,3,0,5,9,12,11,10,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step88368 : Forces 14 118 13 [1,3,0,5,9,0,11,10,7,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step133667 : Forces 14 118 14 [1,3,0,5,9,0,11,10,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133668 : Forces 14 118 14 [1,3,13,5,9,0,11,10,7,0,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133669 : Forces 14 118 14 [1,3,0,5,9,13,11,10,7,0,12,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520528e34618830c2)] ?_
  decide +kernel

theorem step133670 : Forces 14 118 14 [1,3,0,5,9,0,11,10,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step88369 : Forces 14 118 13 [1,3,0,5,9,0,11,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step133667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133668⟩, True.intro⟩, True.intro⟩, step133669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49993 : Forces 14 118 12 [1,3,0,5,9,0,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step88365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88366⟩, True.intro⟩, True.intro⟩, step88367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88368⟩, step88369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49994 : Forces 14 118 12 [1,3,0,5,9,0,0,10,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step49995 : Forces 14 118 12 [1,3,0,5,9,0,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27066 : Forces 14 118 11 [1,3,0,5,9,0,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step49990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49991⟩, True.intro⟩, True.intro⟩, step49992⟩, step49993⟩, True.intro⟩, True.intro⟩, step49994⟩, step49995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27067 : Forces 14 118 11 [1,3,0,5,9,0,0,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step49996 : Forces 14 118 12 [1,3,0,5,9,0,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step49997 : Forces 14 118 12 [1,3,11,5,9,0,0,0,7,0,10,6,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step49998 : Forces 14 118 12 [1,3,0,5,9,11,0,0,7,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step49999 : Forces 14 118 12 [1,3,0,5,9,0,11,0,7,0,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step50000 : Forces 14 118 12 [1,3,0,5,9,0,0,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step50001 : Forces 14 118 12 [1,3,0,5,9,0,0,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step27068 : Forces 14 118 11 [1,3,0,5,9,0,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step49996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49997⟩, True.intro⟩, True.intro⟩, step49998⟩, step49999⟩, step50000⟩, True.intro⟩, step50001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14100 : Forces 14 118 10 [1,3,0,5,9,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step27062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27063⟩, True.intro⟩, True.intro⟩, step27064⟩, step27065⟩, step27066⟩, True.intro⟩, step27067⟩, step27068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27069 : Forces 14 118 11 [1,3,0,5,0,9,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step27070 : Forces 14 118 11 [1,3,10,5,0,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(741,p 0x6db35492aa92730f18a40c51852882942),(370,p 0xdaa52925531ce61a2948),(741,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step27071 : Forces 14 118 11 [1,3,0,5,10,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step50002 : Forces 14 118 12 [1,3,0,5,0,9,10,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step50003 : Forces 14 118 12 [1,3,11,5,0,9,10,0,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step50004 : Forces 14 118 12 [1,3,0,5,11,9,10,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step88370 : Forces 14 118 13 [1,3,0,5,0,9,10,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88371 : Forces 14 118 13 [1,3,12,5,0,9,10,11,7,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step88372 : Forces 14 118 13 [1,3,0,5,12,9,10,11,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step88373 : Forces 14 118 13 [1,3,0,5,0,9,10,11,7,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step88374 : Forces 14 118 13 [1,3,0,5,0,9,10,11,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step50005 : Forces 14 118 12 [1,3,0,5,0,9,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step88370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88371⟩, True.intro⟩, step88372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88373⟩, step88374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50006 : Forces 14 118 12 [1,3,0,5,0,9,10,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step50007 : Forces 14 118 12 [1,3,0,5,0,9,10,0,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27072 : Forces 14 118 11 [1,3,0,5,0,9,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step50002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50003⟩, True.intro⟩, step50004⟩, True.intro⟩, True.intro⟩, step50005⟩, True.intro⟩, step50006⟩, step50007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50008 : Forces 14 118 12 [1,3,0,5,0,9,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step50009 : Forces 14 118 12 [1,3,11,5,0,9,0,10,7,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x36d9aa48d520a9273131ca40c51862883142),(119,p 0x36d9aa48d520a92731118a40c51852882942),(1191,p 0x6d5294914a4131ce61a2948),(238,p 0xd94a50739c294a)] ?_
  decide +kernel

theorem step50010 : Forces 14 118 12 [1,3,0,5,11,9,0,10,7,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step88375 : Forces 14 118 13 [1,3,0,5,0,9,11,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88376 : Forces 14 118 13 [1,3,12,5,0,9,11,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step88377 : Forces 14 118 13 [1,3,0,5,12,9,11,10,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step133671 : Forces 14 118 14 [1,3,0,5,0,9,11,10,7,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133672 : Forces 14 118 14 [1,3,13,5,0,9,11,10,7,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step133673 : Forces 14 118 14 [1,3,0,5,13,9,11,10,7,12,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad034518828c2),(2,p 0x6cd5a862d22c518828c2)] ?_
  decide +kernel

theorem step133674 : Forces 14 118 14 [1,3,0,5,0,9,11,10,7,12,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step88378 : Forces 14 118 13 [1,3,0,5,0,9,11,10,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step133671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133672⟩, True.intro⟩, step133673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88379 : Forces 14 118 13 [1,3,0,5,0,9,11,10,7,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step50011 : Forces 14 118 12 [1,3,0,5,0,9,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step88375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88376⟩, True.intro⟩, step88377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88378⟩, step88379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88380 : Forces 14 118 13 [1,3,0,5,0,9,0,10,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step88381 : Forces 14 118 13 [1,3,12,5,0,9,0,10,7,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step88382 : Forces 14 118 13 [1,3,0,5,12,9,0,10,7,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step133675 : Forces 14 118 14 [1,3,0,5,0,9,12,10,7,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133676 : Forces 14 118 14 [1,3,13,5,0,9,12,10,7,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step133677 : Forces 14 118 14 [1,3,0,5,13,9,12,10,7,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step133678 : Forces 14 118 14 [1,3,0,5,0,9,12,10,7,11,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step88383 : Forces 14 118 13 [1,3,0,5,0,9,12,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step133675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133676⟩, True.intro⟩, step133677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88384 : Forces 14 118 13 [1,3,0,5,0,9,0,10,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step50012 : Forces 14 118 12 [1,3,0,5,0,9,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step88380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88381⟩, True.intro⟩, step88382⟩, True.intro⟩, step88383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50013 : Forces 14 118 12 [1,3,0,5,0,9,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27073 : Forces 14 118 11 [1,3,0,5,0,9,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step50008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50009⟩, True.intro⟩, step50010⟩, True.intro⟩, step50011⟩, True.intro⟩, True.intro⟩, step50012⟩, step50013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27074 : Forces 14 118 11 [1,3,0,5,0,9,0,0,7,10,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d524e61e394834518828c2),(527,p 0x6cd5a86ad255524e61e39482c518828c2),(526,p 0x2239ce)] ?_
  decide +kernel

theorem step50014 : Forces 14 118 12 [1,3,0,5,0,9,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step50015 : Forces 14 118 12 [1,3,11,5,0,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step50016 : Forces 14 118 12 [1,3,0,5,11,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step88385 : Forces 14 118 13 [1,3,0,5,0,9,11,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88386 : Forces 14 118 13 [1,3,12,5,0,9,11,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step133679 : Forces 14 118 14 [1,3,0,5,12,9,11,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step133680 : Forces 14 118 14 [1,3,13,5,12,9,11,0,7,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step133681 : Forces 14 118 14 [1,3,0,5,12,9,11,13,7,0,10,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step133682 : Forces 14 118 14 [1,3,0,5,12,9,11,0,7,13,10,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step88387 : Forces 14 118 13 [1,3,0,5,12,9,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step133679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133681⟩, True.intro⟩, step133682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133683 : Forces 14 118 14 [1,3,0,5,0,9,11,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133684 : Forces 14 118 14 [1,3,13,5,0,9,11,12,7,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step133685 : Forces 14 118 14 [1,3,0,5,13,9,11,12,7,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step133686 : Forces 14 118 14 [1,3,0,5,0,9,11,12,7,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step88388 : Forces 14 118 13 [1,3,0,5,0,9,11,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step133683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133684⟩, True.intro⟩, step133685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88389 : Forces 14 118 13 [1,3,0,5,0,9,11,0,7,12,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step50017 : Forces 14 118 12 [1,3,0,5,0,9,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step88385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88386⟩, True.intro⟩, step88387⟩, True.intro⟩, True.intro⟩, step88388⟩, True.intro⟩, step88389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50018 : Forces 14 118 12 [1,3,0,5,0,9,0,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step50019 : Forces 14 118 12 [1,3,0,5,0,9,0,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step27075 : Forces 14 118 11 [1,3,0,5,0,9,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step50014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50015⟩, True.intro⟩, step50016⟩, True.intro⟩, step50017⟩, step50018⟩, True.intro⟩, step50019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14101 : Forces 14 118 10 [1,3,0,5,0,9,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step27069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27070⟩, True.intro⟩, step27071⟩, True.intro⟩, step27072⟩, step27073⟩, True.intro⟩, step27074⟩, step27075⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
