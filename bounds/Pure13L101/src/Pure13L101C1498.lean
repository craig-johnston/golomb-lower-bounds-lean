import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8553 : Forces 13 101 7 [1,0,0,4,0,0,0,5,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step41134 : Forces 13 101 9 [1,6,0,4,0,0,0,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step41135 : Forces 13 101 9 [1,6,8,4,0,0,0,5,0,3,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94941344d18a40a51852882942),(257,p 0xc98b51529282689a2948),(769,p 0xc98b51529282289a2948),(513,p 0xc98b51325282279a2948),(256,p 0x1e318c)] ?_
  decide +kernel

theorem step41136 : Forces 13 101 9 [1,6,0,4,8,0,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c989415448314418834618830c2),(667,p 0x64c5a8c98941544831439882c518828c2),(500,p 0x19316a1e318c)] ?_
  decide +kernel

theorem step85336 : Forces 13 101 10 [1,6,0,4,0,8,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85337 : Forces 13 101 10 [1,6,9,4,0,8,0,5,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step85338 : Forces 13 101 10 [1,6,0,4,9,8,0,5,0,3,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step146628 : Forces 13 101 11 [1,6,0,4,0,8,9,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146629 : Forces 13 101 11 [1,6,10,4,0,8,9,5,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step146630 : Forces 13 101 11 [1,6,0,4,10,8,9,5,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step146631 : Forces 13 101 11 [1,6,0,4,0,8,9,5,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step225045 : Forces 13 101 12 [1,6,0,4,0,8,9,5,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step225046 : Forces 13 101 12 [1,6,11,4,0,8,9,5,0,3,10,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step225047 : Forces 13 101 12 [1,6,0,4,11,8,9,5,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step225048 : Forces 13 101 12 [1,6,0,4,0,8,9,5,11,3,10,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step146632 : Forces 13 101 11 [1,6,0,4,0,8,9,5,0,3,10,2] [] Required := by
  refine splitGap ?_ step225045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225046⟩, True.intro⟩, step225047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85339 : Forces 13 101 10 [1,6,0,4,0,8,9,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146629⟩, True.intro⟩, step146630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146631⟩, True.intro⟩, step146632⟩, True.intro⟩
  decide +kernel

theorem step85340 : Forces 13 101 10 [1,6,0,4,0,8,0,5,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146633 : Forces 13 101 11 [1,6,0,4,0,8,0,5,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146634 : Forces 13 101 11 [1,6,10,4,0,8,0,5,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146635 : Forces 13 101 11 [1,6,0,4,10,8,0,5,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step387383 : Forces 13 101 14 [1,6,0,4,0,8,10,5,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387384 : Forces 13 101 14 [1,6,13,4,0,8,10,5,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step448227 : Forces 13 101 17 [1,6,0,4,13,8,10,5,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448228 : Forces 13 101 17 [1,6,16,4,13,8,10,5,0,3,9,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step448229 : Forces 13 101 17 [1,6,0,4,13,8,10,5,16,3,9,2] [] Required := by
  refine collision 3 7 7 12 35 ?_
  decide +kernel

theorem step441222 : Forces 13 101 16 [1,6,0,4,13,8,10,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step448227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424103 : Forces 13 101 15 [1,6,0,4,13,8,10,5,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step441222
  decide +kernel

theorem step387385 : Forces 13 101 14 [1,6,0,4,13,8,10,5,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424103
  decide +kernel

theorem step387386 : Forces 13 101 14 [1,6,0,4,0,8,10,5,13,3,9,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step318340 : Forces 13 101 13 [1,6,0,4,0,8,10,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step387383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387384⟩, True.intro⟩, step387385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225049 : Forces 13 101 12 [1,6,0,4,0,8,10,5,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318340
  decide +kernel

theorem step146636 : Forces 13 101 11 [1,6,0,4,0,8,10,5,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225049
  decide +kernel

theorem step146637 : Forces 13 101 11 [1,6,0,4,0,8,0,5,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85341 : Forces 13 101 10 [1,6,0,4,0,8,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step146633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146634⟩, True.intro⟩, step146635⟩, True.intro⟩, step146636⟩, True.intro⟩, step146637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41137 : Forces 13 101 9 [1,6,0,4,0,8,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85337⟩, True.intro⟩, step85338⟩, True.intro⟩, step85339⟩, True.intro⟩, step85340⟩, True.intro⟩, step85341⟩, True.intro⟩
  decide +kernel

theorem step85342 : Forces 13 101 10 [1,6,0,4,0,0,8,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85343 : Forces 13 101 10 [1,6,9,4,0,0,8,5,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step85344 : Forces 13 101 10 [1,6,0,4,9,0,8,5,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step146638 : Forces 13 101 11 [1,6,0,4,0,9,8,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146639 : Forces 13 101 11 [1,6,10,4,0,9,8,5,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step146640 : Forces 13 101 11 [1,6,0,4,10,9,8,5,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x3262d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step146641 : Forces 13 101 11 [1,6,0,4,0,9,8,5,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146642 : Forces 13 101 11 [1,6,0,4,0,9,8,5,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step85345 : Forces 13 101 10 [1,6,0,4,0,9,8,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146639⟩, True.intro⟩, step146640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146641⟩, True.intro⟩, step146642⟩, True.intro⟩
  decide +kernel

theorem step85346 : Forces 13 101 10 [1,6,0,4,0,0,8,5,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step146643 : Forces 13 101 11 [1,6,0,4,0,0,8,5,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step146644 : Forces 13 101 11 [1,6,10,4,0,0,8,5,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146645 : Forces 13 101 11 [1,6,0,4,10,0,8,5,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step441223 : Forces 13 101 16 [1,6,0,4,0,10,8,5,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step448230 : Forces 13 101 17 [1,6,15,4,0,10,8,5,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step448231 : Forces 13 101 17 [1,6,15,4,16,10,8,5,0,3,9,2] [] Required := by
  refine collision 0 4 4 6 26 ?_
  decide +kernel

theorem step448232 : Forces 13 101 17 [1,6,15,4,0,10,8,5,16,3,9,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step441224 : Forces 13 101 16 [1,6,15,4,0,10,8,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step448230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448233 : Forces 13 101 17 [1,6,0,4,15,10,8,5,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448234 : Forces 13 101 17 [1,6,16,4,15,10,8,5,0,3,9,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step448235 : Forces 13 101 17 [1,6,0,4,15,10,8,5,16,3,9,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step441225 : Forces 13 101 16 [1,6,0,4,15,10,8,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step448233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441226 : Forces 13 101 16 [1,6,0,4,0,10,8,5,15,3,9,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step424104 : Forces 13 101 15 [1,6,0,4,0,10,8,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step441223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441224⟩, True.intro⟩, step441225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387387 : Forces 13 101 14 [1,6,0,4,0,10,8,5,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424104
  decide +kernel

theorem step318341 : Forces 13 101 13 [1,6,0,4,0,10,8,5,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step387387
  decide +kernel

theorem step225050 : Forces 13 101 12 [1,6,0,4,0,10,8,5,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318341
  decide +kernel

theorem step146646 : Forces 13 101 11 [1,6,0,4,0,10,8,5,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225050
  decide +kernel

theorem step146647 : Forces 13 101 11 [1,6,0,4,0,0,8,5,10,3,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step85347 : Forces 13 101 10 [1,6,0,4,0,0,8,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step146643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146644⟩, True.intro⟩, step146645⟩, step146646⟩, True.intro⟩, True.intro⟩, step146647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41138 : Forces 13 101 9 [1,6,0,4,0,0,8,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85343⟩, True.intro⟩, step85344⟩, step85345⟩, True.intro⟩, True.intro⟩, step85346⟩, True.intro⟩, step85347⟩, True.intro⟩
  decide +kernel

theorem step41139 : Forces 13 101 9 [1,6,0,4,0,0,0,5,8,3,0,2] [] Required := by
  refine priced 10000 [(111,p 0x64c5a862d2316832aa641482c518828c2),(556,p 0x64c5a862d23168269a239482c518828c2),(222,p 0x64c5a862d231682689e314824418820c2),(222,p 0x3262d431692689e314824418820c2),(222,p 0x3262d431692279a314824418820c2)] ?_
  decide +kernel

theorem step85348 : Forces 13 101 10 [1,6,0,4,0,0,0,5,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step85349 : Forces 13 101 10 [1,6,9,4,0,0,0,5,0,3,8,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step85350 : Forces 13 101 10 [1,6,0,4,9,0,0,5,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step318342 : Forces 13 101 13 [1,6,0,4,0,9,0,5,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318343 : Forces 13 101 13 [1,6,12,4,0,9,0,5,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step424105 : Forces 13 101 15 [1,6,0,4,12,9,0,5,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424106 : Forces 13 101 15 [1,6,14,4,12,9,0,5,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step441227 : Forces 13 101 16 [1,6,0,4,12,9,14,5,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441228 : Forces 13 101 16 [1,6,15,4,12,9,14,5,0,3,8,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441229 : Forces 13 101 16 [1,6,0,4,12,9,14,5,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step424107 : Forces 13 101 15 [1,6,0,4,12,9,14,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step441227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424108 : Forces 13 101 15 [1,6,0,4,12,9,0,5,14,3,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step387388 : Forces 13 101 14 [1,6,0,4,12,9,0,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step424105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424107⟩, True.intro⟩, step424108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318344 : Forces 13 101 13 [1,6,0,4,12,9,0,5,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387388
  decide +kernel

theorem step424109 : Forces 13 101 15 [1,6,0,4,0,9,12,5,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424110 : Forces 13 101 15 [1,6,14,4,0,9,12,5,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step441230 : Forces 13 101 16 [1,6,0,4,14,9,12,5,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441231 : Forces 13 101 16 [1,6,15,4,14,9,12,5,0,3,8,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step441232 : Forces 13 101 16 [1,6,0,4,14,9,12,5,15,3,8,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step424111 : Forces 13 101 15 [1,6,0,4,14,9,12,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step441230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424112 : Forces 13 101 15 [1,6,0,4,0,9,12,5,14,3,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step387389 : Forces 13 101 14 [1,6,0,4,0,9,12,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step424109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424110⟩, True.intro⟩, step424111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318345 : Forces 13 101 13 [1,6,0,4,0,9,12,5,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387389
  decide +kernel

theorem step318346 : Forces 13 101 13 [1,6,0,4,0,9,0,5,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step225051 : Forces 13 101 12 [1,6,0,4,0,9,0,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step318342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318343⟩, True.intro⟩, step318344⟩, True.intro⟩, step318345⟩, True.intro⟩, step318346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146648 : Forces 13 101 11 [1,6,0,4,0,9,0,5,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225051
  decide +kernel

theorem step85351 : Forces 13 101 10 [1,6,0,4,0,9,0,5,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146648
  decide +kernel

theorem step318347 : Forces 13 101 13 [1,6,0,4,0,0,9,5,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step318348 : Forces 13 101 13 [1,6,12,4,0,0,9,5,0,3,8,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a089a2948)] ?_
  decide +kernel

theorem step318349 : Forces 13 101 13 [1,6,0,4,12,0,9,5,0,3,8,2] [] Required := by
  refine priced 20 [(2,p 0x64c4a0524e44831439882c518828c2),(1,p 0x631820c6),(3,p 0x318c)] ?_
  decide +kernel

theorem step441233 : Forces 13 101 16 [1,6,0,4,0,12,9,5,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441234 : Forces 13 101 16 [1,6,15,4,0,12,9,5,0,3,8,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step448236 : Forces 13 101 17 [1,6,0,4,15,12,9,5,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448237 : Forces 13 101 17 [1,6,16,4,15,12,9,5,0,3,8,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step448238 : Forces 13 101 17 [1,6,0,4,15,12,9,5,16,3,8,2] [] Required := by
  refine collision 4 6 8 11 27 ?_
  decide +kernel

theorem step441235 : Forces 13 101 16 [1,6,0,4,15,12,9,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step448236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441236 : Forces 13 101 16 [1,6,0,4,0,12,9,5,15,3,8,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step424113 : Forces 13 101 15 [1,6,0,4,0,12,9,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step441233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441234⟩, True.intro⟩, step441235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387390 : Forces 13 101 14 [1,6,0,4,0,12,9,5,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step424113
  decide +kernel

theorem step318350 : Forces 13 101 13 [1,6,0,4,0,12,9,5,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387390
  decide +kernel

theorem step318351 : Forces 13 101 13 [1,6,0,4,0,0,9,5,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step225052 : Forces 13 101 12 [1,6,0,4,0,0,9,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step318347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318348⟩, True.intro⟩, step318349⟩, step318350⟩, True.intro⟩, True.intro⟩, step318351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146649 : Forces 13 101 11 [1,6,0,4,0,0,9,5,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225052
  decide +kernel

theorem step85352 : Forces 13 101 10 [1,6,0,4,0,0,9,5,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146649
  decide +kernel

theorem step85353 : Forces 13 101 10 [1,6,0,4,0,0,0,5,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step41140 : Forces 13 101 9 [1,6,0,4,0,0,0,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step85348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85349⟩, True.intro⟩, step85350⟩, step85351⟩, step85352⟩, True.intro⟩, step85353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18558 : Forces 13 101 8 [1,6,0,4,0,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41135⟩, True.intro⟩, step41136⟩, step41137⟩, step41138⟩, True.intro⟩, step41139⟩, True.intro⟩, step41140⟩, True.intro⟩
  decide +kernel

theorem step8554 : Forces 13 101 7 [1,6,0,4,0,0,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18558
  decide +kernel

theorem step8555 : Forces 13 101 7 [1,0,6,4,0,0,0,5,0,3,0,2] [] Required := by
  refine priced 10003 [(413,p 0xc98b51931282eaa2394818a3162882),(46,p 0xc98b5193128268a2314818a3162882),(963,p 0xc98b51529282289a314814a3122082),(92,p 0x64c5a8a94941144b14a4122082)] ?_
  decide +kernel

theorem step8556 : Forces 13 101 7 [1,0,0,4,6,0,0,5,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step18559 : Forces 13 101 8 [1,0,0,4,0,6,0,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step85354 : Forces 13 101 10 [1,7,0,4,0,6,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85355 : Forces 13 101 10 [1,7,9,4,0,6,0,5,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step85356 : Forces 13 101 10 [1,7,0,4,9,6,0,5,0,3,0,2] [] Required := by
  refine priced 10001 [(455,p 0x3262d464c4a0a94730839441c83c618830c2),(454,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step146650 : Forces 13 101 11 [1,7,0,4,0,6,9,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146651 : Forces 13 101 11 [1,7,10,4,0,6,9,5,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step146652 : Forces 13 101 11 [1,7,0,4,10,6,9,5,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step146653 : Forces 13 101 11 [1,7,0,4,0,6,9,5,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step146654 : Forces 13 101 11 [1,7,0,4,0,6,9,5,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step85357 : Forces 13 101 10 [1,7,0,4,0,6,9,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146651⟩, True.intro⟩, step146652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146653⟩, True.intro⟩, step146654⟩, True.intro⟩
  decide +kernel

theorem step85358 : Forces 13 101 10 [1,7,0,4,0,6,0,5,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146655 : Forces 13 101 11 [1,7,0,4,0,6,0,5,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146656 : Forces 13 101 11 [1,7,10,4,0,6,0,5,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146657 : Forces 13 101 11 [1,7,0,4,10,6,0,5,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step387391 : Forces 13 101 14 [1,7,0,4,0,6,10,5,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387392 : Forces 13 101 14 [1,7,13,4,0,6,10,5,0,3,9,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step450793 : Forces 13 101 19 [1,7,0,4,13,6,10,5,0,3,9,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450794 : Forces 13 101 19 [1,7,18,4,13,6,10,5,0,3,9,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step450795 : Forces 13 101 19 [1,7,0,4,13,6,10,5,18,3,9,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step450258 : Forces 13 101 18 [1,7,0,4,13,6,10,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step450793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448239 : Forces 13 101 17 [1,7,0,4,13,6,10,5,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step450258
  decide +kernel

theorem step441237 : Forces 13 101 16 [1,7,0,4,13,6,10,5,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step448239
  decide +kernel

theorem step424114 : Forces 13 101 15 [1,7,0,4,13,6,10,5,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step441237
  decide +kernel

theorem step387393 : Forces 13 101 14 [1,7,0,4,13,6,10,5,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424114
  decide +kernel

theorem step387394 : Forces 13 101 14 [1,7,0,4,0,6,10,5,13,3,9,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step318352 : Forces 13 101 13 [1,7,0,4,0,6,10,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step387391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387392⟩, True.intro⟩, step387393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225053 : Forces 13 101 12 [1,7,0,4,0,6,10,5,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318352
  decide +kernel

theorem step146658 : Forces 13 101 11 [1,7,0,4,0,6,10,5,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225053
  decide +kernel

theorem step146659 : Forces 13 101 11 [1,7,0,4,0,6,0,5,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85359 : Forces 13 101 10 [1,7,0,4,0,6,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step146655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146656⟩, True.intro⟩, step146657⟩, True.intro⟩, step146658⟩, True.intro⟩, step146659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41141 : Forces 13 101 9 [1,7,0,4,0,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85355⟩, True.intro⟩, step85356⟩, True.intro⟩, step85357⟩, True.intro⟩, step85358⟩, True.intro⟩, step85359⟩, True.intro⟩
  decide +kernel

theorem step18560 : Forces 13 101 8 [1,7,0,4,0,6,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41141
  decide +kernel

theorem step18561 : Forces 13 101 8 [1,0,7,4,0,6,0,5,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step18562 : Forces 13 101 8 [1,0,0,4,7,6,0,5,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18563 : Forces 13 101 8 [1,0,0,4,0,6,7,5,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18564 : Forces 13 101 8 [1,0,0,4,0,6,0,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step41142 : Forces 13 101 9 [1,0,0,4,0,6,0,5,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step41143 : Forces 13 101 9 [1,8,0,4,0,6,0,5,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41144 : Forces 13 101 9 [1,0,8,4,0,6,0,5,0,3,7,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step41145 : Forces 13 101 9 [1,0,0,4,8,6,0,5,0,3,7,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step41146 : Forces 13 101 9 [1,0,0,4,0,6,8,5,0,3,7,2] [] Required := by
  refine priced 9998 [(769,p 0xc98940c49c4a4c4482906962882),(385,p 0x2c529048a1082),(1538,p 0x38a1082)] ?_
  decide +kernel

theorem step41147 : Forces 13 101 9 [1,0,0,4,0,6,0,5,8,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step18565 : Forces 13 101 8 [1,0,0,4,0,6,0,5,0,3,7,2] [] Required := by
  refine splitGap ?_ step41142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41143⟩, step41144⟩, True.intro⟩, step41145⟩, True.intro⟩, step41146⟩, True.intro⟩, step41147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8557 : Forces 13 101 7 [1,0,0,4,0,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18560⟩, step18561⟩, True.intro⟩, step18562⟩, True.intro⟩, step18563⟩, True.intro⟩, step18564⟩, True.intro⟩, step18565⟩, True.intro⟩
  decide +kernel

theorem step18566 : Forces 13 101 8 [1,0,0,4,0,0,6,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step85360 : Forces 13 101 10 [1,7,0,4,0,0,6,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85361 : Forces 13 101 10 [1,7,9,4,0,0,6,5,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step85362 : Forces 13 101 10 [1,7,0,4,9,0,6,5,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step146660 : Forces 13 101 11 [1,7,0,4,0,9,6,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146661 : Forces 13 101 11 [1,7,10,4,0,9,6,5,0,3,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a326250292714931120a40e51862883142),(1389,p 0xc98b51529281a2948),(555,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step146662 : Forces 13 101 11 [1,7,0,4,10,9,6,5,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x3262d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step146663 : Forces 13 101 11 [1,7,0,4,0,9,6,5,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step146664 : Forces 13 101 11 [1,7,0,4,0,9,6,5,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step85363 : Forces 13 101 10 [1,7,0,4,0,9,6,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146661⟩, True.intro⟩, step146662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146663⟩, True.intro⟩, step146664⟩, True.intro⟩
  decide +kernel

theorem step85364 : Forces 13 101 10 [1,7,0,4,0,0,6,5,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step85365 : Forces 13 101 10 [1,7,0,4,0,0,6,5,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41148 : Forces 13 101 9 [1,7,0,4,0,0,6,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85361⟩, True.intro⟩, step85362⟩, step85363⟩, True.intro⟩, True.intro⟩, step85364⟩, True.intro⟩, step85365⟩, True.intro⟩
  decide +kernel

theorem step18567 : Forces 13 101 8 [1,7,0,4,0,0,6,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41148
  decide +kernel

theorem step18568 : Forces 13 101 8 [1,0,7,4,0,0,6,5,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step18569 : Forces 13 101 8 [1,0,0,4,7,0,6,5,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step18570 : Forces 13 101 8 [1,0,0,4,0,7,6,5,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18571 : Forces 13 101 8 [1,0,0,4,0,0,6,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step18572 : Forces 13 101 8 [1,0,0,4,0,0,6,5,0,3,7,2] [] Required := by
  refine priced 9998 [(417,p 0x1931281893914472906962882),(416,p 0x1931281893914472905962882),(417,p 0x3c529448a1082),(833,p 0x3c529438a1082),(417,p 0x631838a1082)] ?_
  decide +kernel

theorem step8558 : Forces 13 101 7 [1,0,0,4,0,0,6,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18567⟩, step18568⟩, True.intro⟩, step18569⟩, step18570⟩, True.intro⟩, True.intro⟩, step18571⟩, True.intro⟩, step18572⟩, True.intro⟩
  decide +kernel

theorem step8559 : Forces 13 101 7 [1,0,0,4,0,0,0,5,6,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step18573 : Forces 13 101 8 [1,0,0,4,0,0,0,5,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step18574 : Forces 13 101 8 [1,7,0,4,0,0,0,5,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18575 : Forces 13 101 8 [1,0,7,4,0,0,0,5,0,3,6,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step18576 : Forces 13 101 8 [1,0,0,4,7,0,0,5,0,3,6,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step146665 : Forces 13 101 11 [1,0,0,4,0,7,0,5,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step146666 : Forces 13 101 11 [1,10,0,4,0,7,0,5,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step146667 : Forces 13 101 11 [1,0,10,4,0,7,0,5,0,3,6,2] [] Required := by
  refine priced 10002 [(385,p 0xc98941524e622414818a3162882),(961,p 0xc94941120e61a314814a3122082),(577,p 0x41ce14a50a1082)] ?_
  decide +kernel

theorem step146668 : Forces 13 101 11 [1,0,0,4,10,7,0,5,0,3,6,2] [] Required := by
  refine priced 10004 [(198,p 0xc98941524e610728839079a3082),(495,p 0xc98941524e61072883906962882),(198,p 0xc98941520e61072883906962882),(50,p 0x3262504483986962882)] ?_
  decide +kernel

theorem step146669 : Forces 13 101 11 [1,0,0,4,0,7,10,5,0,3,6,2] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c524c4482906962882),(1429,p 0x529448a1082)] ?_
  decide +kernel

theorem step146670 : Forces 13 101 11 [1,0,0,4,0,7,0,5,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step85366 : Forces 13 101 10 [1,0,0,4,0,7,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step146665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step146666⟩, step146667⟩, True.intro⟩, step146668⟩, True.intro⟩, step146669⟩, True.intro⟩, step146670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41149 : Forces 13 101 9 [1,0,0,4,0,7,0,5,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step85366
  decide +kernel

theorem step18577 : Forces 13 101 8 [1,0,0,4,0,7,0,5,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41149
  decide +kernel

theorem step18578 : Forces 13 101 8 [1,0,0,4,0,0,7,5,0,3,6,2] [] Required := by
  refine priced 9998 [(417,p 0x1931281893914472906962882),(416,p 0x1931281893914472905962882),(417,p 0x3c529448a1082),(833,p 0x3c529438a1082),(417,p 0x631838a1082)] ?_
  decide +kernel

theorem step18579 : Forces 13 101 8 [1,0,0,4,0,0,0,5,7,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step8560 : Forces 13 101 7 [1,0,0,4,0,0,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step18573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18574⟩, step18575⟩, True.intro⟩, step18576⟩, step18577⟩, step18578⟩, True.intro⟩, step18579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3260 : Forces 13 101 6 [1,0,0,4,0,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step8553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8554⟩, step8555⟩, True.intro⟩, step8556⟩, step8557⟩, step8558⟩, True.intro⟩, step8559⟩, True.intro⟩, step8560⟩, True.intro⟩
  decide +kernel

theorem step3261 : Forces 13 101 6 [1,0,0,4,0,0,0,0,5,3,0,2] [] Required := by
  refine priced 9999 [(81,p 0x19316a18b4995533c72905962882),(488,p 0x19316a18b4995533c72905922082),(732,p 0x19316a18b4954cf3c72905922082),(81,p 0x19316a18b4954cf3462905922082),(81,p 0x19316a18b4953cf34629048a1082),(41,p 0x62d618c60a1082)] ?_
  decide +kernel

end Pure13L101
