import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41433 : Forces 13 101 9 [1,6,0,0,0,4,0,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step85716 : Forces 13 101 10 [1,6,8,0,0,4,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85717 : Forces 13 101 10 [1,6,8,9,0,4,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step146992 : Forces 13 101 11 [1,6,8,0,9,4,0,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146993 : Forces 13 101 11 [1,6,8,10,9,4,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146994 : Forces 13 101 11 [1,6,8,0,9,4,10,5,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step146995 : Forces 13 101 11 [1,6,8,0,9,4,0,5,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step146996 : Forces 13 101 11 [1,6,8,0,9,4,0,5,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step85718 : Forces 13 101 10 [1,6,8,0,9,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146993⟩, True.intro⟩, True.intro⟩, step146994⟩, True.intro⟩, step146995⟩, True.intro⟩, step146996⟩, True.intro⟩
  decide +kernel

theorem step85719 : Forces 13 101 10 [1,6,8,0,0,4,9,5,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step85720 : Forces 13 101 10 [1,6,8,0,0,4,0,5,9,3,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step85721 : Forces 13 101 10 [1,6,8,0,0,4,0,5,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step41434 : Forces 13 101 9 [1,6,8,0,0,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85717⟩, step85718⟩, True.intro⟩, step85719⟩, True.intro⟩, step85720⟩, True.intro⟩, step85721⟩, True.intro⟩
  decide +kernel

theorem step85722 : Forces 13 101 10 [1,6,0,8,0,4,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85723 : Forces 13 101 10 [1,6,9,8,0,4,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step85724 : Forces 13 101 10 [1,6,0,8,9,4,0,5,0,3,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step146997 : Forces 13 101 11 [1,6,0,8,0,4,9,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146998 : Forces 13 101 11 [1,6,10,8,0,4,9,5,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step146999 : Forces 13 101 11 [1,6,0,8,10,4,9,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step147000 : Forces 13 101 11 [1,6,0,8,0,4,9,5,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step147001 : Forces 13 101 11 [1,6,0,8,0,4,9,5,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step85725 : Forces 13 101 10 [1,6,0,8,0,4,9,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146998⟩, True.intro⟩, step146999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147000⟩, True.intro⟩, step147001⟩, True.intro⟩
  decide +kernel

theorem step85726 : Forces 13 101 10 [1,6,0,8,0,4,0,5,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step147002 : Forces 13 101 11 [1,6,0,8,0,4,0,5,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step147003 : Forces 13 101 11 [1,6,10,8,0,4,0,5,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step147004 : Forces 13 101 11 [1,6,0,8,10,4,0,5,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step147005 : Forces 13 101 11 [1,6,0,8,0,4,10,5,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step147006 : Forces 13 101 11 [1,6,0,8,0,4,0,5,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85727 : Forces 13 101 10 [1,6,0,8,0,4,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step147002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147003⟩, True.intro⟩, step147004⟩, True.intro⟩, step147005⟩, True.intro⟩, step147006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41435 : Forces 13 101 9 [1,6,0,8,0,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85723⟩, True.intro⟩, step85724⟩, True.intro⟩, step85725⟩, True.intro⟩, step85726⟩, True.intro⟩, step85727⟩, True.intro⟩
  decide +kernel

theorem step85728 : Forces 13 101 10 [1,6,0,0,8,4,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step147007 : Forces 13 101 11 [1,6,9,0,8,4,0,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147008 : Forces 13 101 11 [1,6,9,10,8,4,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step147009 : Forces 13 101 11 [1,6,9,0,8,4,10,5,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step147010 : Forces 13 101 11 [1,6,9,0,8,4,0,5,10,3,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step147011 : Forces 13 101 11 [1,6,9,0,8,4,0,5,0,3,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step85729 : Forces 13 101 10 [1,6,9,0,8,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step147007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147008⟩, True.intro⟩, True.intro⟩, step147009⟩, True.intro⟩, step147010⟩, True.intro⟩, step147011⟩, True.intro⟩
  decide +kernel

theorem step85730 : Forces 13 101 10 [1,6,0,9,8,4,0,5,0,3,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step85731 : Forces 13 101 10 [1,6,0,0,8,4,9,5,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85732 : Forces 13 101 10 [1,6,0,0,8,4,0,5,9,3,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step85733 : Forces 13 101 10 [1,6,0,0,8,4,0,5,0,3,9,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step41436 : Forces 13 101 9 [1,6,0,0,8,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85729⟩, step85730⟩, True.intro⟩, True.intro⟩, step85731⟩, True.intro⟩, step85732⟩, True.intro⟩, step85733⟩, True.intro⟩
  decide +kernel

theorem step85734 : Forces 13 101 10 [1,6,0,0,0,4,8,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step85735 : Forces 13 101 10 [1,6,9,0,0,4,8,5,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step147012 : Forces 13 101 11 [1,6,0,9,0,4,8,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147013 : Forces 13 101 11 [1,6,10,9,0,4,8,5,0,3,0,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step147014 : Forces 13 101 11 [1,6,0,9,10,4,8,5,0,3,0,2] [] Required := by
  refine priced 9998 [(263,p 0x19316a326250312718930c4944a483c618830c2),(1316,p 0x19316a2a4a5024318818c2),(263,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step147015 : Forces 13 101 11 [1,6,0,9,0,4,8,5,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147016 : Forces 13 101 11 [1,6,0,9,0,4,8,5,0,3,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step85736 : Forces 13 101 10 [1,6,0,9,0,4,8,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step147012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147013⟩, True.intro⟩, step147014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147015⟩, True.intro⟩, step147016⟩, True.intro⟩
  decide +kernel

theorem step85737 : Forces 13 101 10 [1,6,0,0,9,4,8,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step85738 : Forces 13 101 10 [1,6,0,0,0,4,8,5,9,3,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step85739 : Forces 13 101 10 [1,6,0,0,0,4,8,5,0,3,9,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step41437 : Forces 13 101 9 [1,6,0,0,0,4,8,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85735⟩, step85736⟩, step85737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85738⟩, True.intro⟩, step85739⟩, True.intro⟩
  decide +kernel

theorem step41438 : Forces 13 101 9 [1,6,0,0,0,4,0,5,8,3,0,2] [] Required := by
  refine priced 10001 [(455,p 0x64c5a862d231682a51cc44f34518828c2),(681,p 0x64c5a862d231682a41cc3cd2c418820c2),(228,p 0x64c5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step85740 : Forces 13 101 10 [1,6,0,0,0,4,0,5,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step85741 : Forces 13 101 10 [1,6,9,0,0,4,0,5,0,3,8,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a68841842082102),(1667,p 0x2a4a504473986922106),(1667,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step318449 : Forces 13 101 13 [1,6,0,9,0,4,0,5,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318450 : Forces 13 101 13 [1,6,12,9,0,4,0,5,0,3,8,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step424220 : Forces 13 101 15 [1,6,0,9,12,4,0,5,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424221 : Forces 13 101 15 [1,6,14,9,12,4,0,5,0,3,8,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step441295 : Forces 13 101 16 [1,6,0,9,12,4,14,5,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441296 : Forces 13 101 16 [1,6,15,9,12,4,14,5,0,3,8,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step441297 : Forces 13 101 16 [1,6,0,9,12,4,14,5,15,3,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step424222 : Forces 13 101 15 [1,6,0,9,12,4,14,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step441295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424223 : Forces 13 101 15 [1,6,0,9,12,4,0,5,14,3,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step387451 : Forces 13 101 14 [1,6,0,9,12,4,0,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step424220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424222⟩, True.intro⟩, step424223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318451 : Forces 13 101 13 [1,6,0,9,12,4,0,5,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387451
  decide +kernel

theorem step424224 : Forces 13 101 15 [1,6,0,9,0,4,12,5,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424225 : Forces 13 101 15 [1,6,14,9,0,4,12,5,0,3,8,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step441298 : Forces 13 101 16 [1,6,0,9,14,4,12,5,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441299 : Forces 13 101 16 [1,6,15,9,14,4,12,5,0,3,8,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step441300 : Forces 13 101 16 [1,6,0,9,14,4,12,5,15,3,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step424226 : Forces 13 101 15 [1,6,0,9,14,4,12,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step441298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424227 : Forces 13 101 15 [1,6,0,9,0,4,12,5,14,3,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step387452 : Forces 13 101 14 [1,6,0,9,0,4,12,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step424224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424225⟩, True.intro⟩, step424226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318452 : Forces 13 101 13 [1,6,0,9,0,4,12,5,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387452
  decide +kernel

theorem step318453 : Forces 13 101 13 [1,6,0,9,0,4,0,5,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step225218 : Forces 13 101 12 [1,6,0,9,0,4,0,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step318449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318450⟩, True.intro⟩, step318451⟩, True.intro⟩, step318452⟩, True.intro⟩, step318453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147017 : Forces 13 101 11 [1,6,0,9,0,4,0,5,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225218
  decide +kernel

theorem step85742 : Forces 13 101 10 [1,6,0,9,0,4,0,5,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147017
  decide +kernel

theorem step85743 : Forces 13 101 10 [1,6,0,0,9,4,0,5,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step85744 : Forces 13 101 10 [1,6,0,0,0,4,9,5,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step85745 : Forces 13 101 10 [1,6,0,0,0,4,0,5,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step41439 : Forces 13 101 9 [1,6,0,0,0,4,0,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step85740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85741⟩, step85742⟩, step85743⟩, True.intro⟩, step85744⟩, True.intro⟩, step85745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18753 : Forces 13 101 8 [1,6,0,0,0,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41434⟩, step41435⟩, step41436⟩, True.intro⟩, step41437⟩, True.intro⟩, step41438⟩, True.intro⟩, step41439⟩, True.intro⟩
  decide +kernel

theorem step8644 : Forces 13 101 7 [1,6,0,0,0,4,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18753
  decide +kernel

theorem step18754 : Forces 13 101 8 [1,0,6,0,0,4,0,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step85746 : Forces 13 101 10 [1,7,6,0,0,4,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85747 : Forces 13 101 10 [1,7,6,9,0,4,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step85748 : Forces 13 101 10 [1,7,6,0,9,4,0,5,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step85749 : Forces 13 101 10 [1,7,6,0,0,4,9,5,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step85750 : Forces 13 101 10 [1,7,6,0,0,4,0,5,9,3,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step85751 : Forces 13 101 10 [1,7,6,0,0,4,0,5,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41440 : Forces 13 101 9 [1,7,6,0,0,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85747⟩, step85748⟩, True.intro⟩, step85749⟩, True.intro⟩, step85750⟩, True.intro⟩, step85751⟩, True.intro⟩
  decide +kernel

theorem step18755 : Forces 13 101 8 [1,7,6,0,0,4,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41440
  decide +kernel

theorem step18756 : Forces 13 101 8 [1,0,6,7,0,4,0,5,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step41441 : Forces 13 101 9 [1,0,6,0,7,4,0,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step147018 : Forces 13 101 11 [1,8,6,0,7,4,0,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147019 : Forces 13 101 11 [1,8,6,10,7,4,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step147020 : Forces 13 101 11 [1,8,6,0,7,4,10,5,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step147021 : Forces 13 101 11 [1,8,6,0,7,4,0,5,10,3,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step147022 : Forces 13 101 11 [1,8,6,0,7,4,0,5,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step85752 : Forces 13 101 10 [1,8,6,0,7,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step147018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147019⟩, True.intro⟩, True.intro⟩, step147020⟩, True.intro⟩, step147021⟩, True.intro⟩, step147022⟩, True.intro⟩
  decide +kernel

theorem step41442 : Forces 13 101 9 [1,8,6,0,7,4,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85752
  decide +kernel

theorem step41443 : Forces 13 101 9 [1,0,6,8,7,4,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41444 : Forces 13 101 9 [1,0,6,0,7,4,8,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41445 : Forces 13 101 9 [1,0,6,0,7,4,0,5,8,3,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step41446 : Forces 13 101 9 [1,0,6,0,7,4,0,5,0,3,8,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step18757 : Forces 13 101 8 [1,0,6,0,7,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41442⟩, True.intro⟩, step41443⟩, True.intro⟩, True.intro⟩, step41444⟩, True.intro⟩, step41445⟩, True.intro⟩, step41446⟩, True.intro⟩
  decide +kernel

theorem step18758 : Forces 13 101 8 [1,0,6,0,0,4,7,5,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18759 : Forces 13 101 8 [1,0,6,0,0,4,0,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f1483162882),(1,p 0x3262d431692641cc3cd1083122082),(1,p 0x64c5a888e730d14840e1882)] ?_
  decide +kernel

theorem step41447 : Forces 13 101 9 [1,0,6,0,0,4,0,5,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step41448 : Forces 13 101 9 [1,8,6,0,0,4,0,5,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41449 : Forces 13 101 9 [1,0,6,8,0,4,0,5,0,3,7,2] [] Required := by
  refine priced 10000 [(96,p 0xc98941930e622414820a31a3082),(96,p 0xc98941528e622314818a3122082),(1154,p 0xc94941120e61e314814a3122082),(385,p 0x25292241cc18a50e1882)] ?_
  decide +kernel

theorem step41450 : Forces 13 101 9 [1,0,6,0,8,4,0,5,0,3,7,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step41451 : Forces 13 101 9 [1,0,6,0,0,4,8,5,0,3,7,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step41452 : Forces 13 101 9 [1,0,6,0,0,4,0,5,8,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step18760 : Forces 13 101 8 [1,0,6,0,0,4,0,5,0,3,7,2] [] Required := by
  refine splitGap ?_ step41447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41448⟩, True.intro⟩, step41449⟩, step41450⟩, True.intro⟩, step41451⟩, True.intro⟩, step41452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8645 : Forces 13 101 7 [1,0,6,0,0,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18755⟩, True.intro⟩, step18756⟩, step18757⟩, True.intro⟩, step18758⟩, True.intro⟩, step18759⟩, True.intro⟩, step18760⟩, True.intro⟩
  decide +kernel

theorem step18761 : Forces 13 101 8 [1,0,0,6,0,4,0,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step85753 : Forces 13 101 10 [1,7,0,6,0,4,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85754 : Forces 13 101 10 [1,7,9,6,0,4,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step85755 : Forces 13 101 10 [1,7,0,6,9,4,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(278,p 0x3262d45494a039ce),(556,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step147023 : Forces 13 101 11 [1,7,0,6,0,4,9,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147024 : Forces 13 101 11 [1,7,10,6,0,4,9,5,0,3,0,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step147025 : Forces 13 101 11 [1,7,0,6,10,4,9,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step147026 : Forces 13 101 11 [1,7,0,6,0,4,9,5,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step147027 : Forces 13 101 11 [1,7,0,6,0,4,9,5,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step85756 : Forces 13 101 10 [1,7,0,6,0,4,9,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step147023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147024⟩, True.intro⟩, step147025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147026⟩, True.intro⟩, step147027⟩, True.intro⟩
  decide +kernel

theorem step85757 : Forces 13 101 10 [1,7,0,6,0,4,0,5,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step147028 : Forces 13 101 11 [1,7,0,6,0,4,0,5,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step147029 : Forces 13 101 11 [1,7,10,6,0,4,0,5,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step147030 : Forces 13 101 11 [1,7,0,6,10,4,0,5,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step147031 : Forces 13 101 11 [1,7,0,6,0,4,10,5,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step147032 : Forces 13 101 11 [1,7,0,6,0,4,0,5,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85758 : Forces 13 101 10 [1,7,0,6,0,4,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step147028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147029⟩, True.intro⟩, step147030⟩, True.intro⟩, step147031⟩, True.intro⟩, step147032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41453 : Forces 13 101 9 [1,7,0,6,0,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85754⟩, True.intro⟩, step85755⟩, True.intro⟩, step85756⟩, True.intro⟩, step85757⟩, True.intro⟩, step85758⟩, True.intro⟩
  decide +kernel

theorem step18762 : Forces 13 101 8 [1,7,0,6,0,4,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41453
  decide +kernel

theorem step18763 : Forces 13 101 8 [1,0,7,6,0,4,0,5,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step18764 : Forces 13 101 8 [1,0,0,6,7,4,0,5,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18765 : Forces 13 101 8 [1,0,0,6,0,4,7,5,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18766 : Forces 13 101 8 [1,0,0,6,0,4,0,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step41454 : Forces 13 101 9 [1,0,0,6,0,4,0,5,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step41455 : Forces 13 101 9 [1,8,0,6,0,4,0,5,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41456 : Forces 13 101 9 [1,0,8,6,0,4,0,5,0,3,7,2] [] Required := by
  refine priced 100 [(2,p 0xc98941524e622394818a3122082),(13,p 0xc94941120e61e314814a3122082),(4,p 0x2239cc14a50a1082),(1,p 0x111ce60a1082)] ?_
  decide +kernel

theorem step41457 : Forces 13 101 9 [1,0,0,6,8,4,0,5,0,3,7,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step41458 : Forces 13 101 9 [1,0,0,6,0,4,8,5,0,3,7,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step41459 : Forces 13 101 9 [1,0,0,6,0,4,0,5,8,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step18767 : Forces 13 101 8 [1,0,0,6,0,4,0,5,0,3,7,2] [] Required := by
  refine splitGap ?_ step41454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41455⟩, step41456⟩, True.intro⟩, step41457⟩, True.intro⟩, step41458⟩, True.intro⟩, step41459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8646 : Forces 13 101 7 [1,0,0,6,0,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18762⟩, step18763⟩, True.intro⟩, step18764⟩, True.intro⟩, step18765⟩, True.intro⟩, step18766⟩, True.intro⟩, step18767⟩, True.intro⟩
  decide +kernel

theorem step18768 : Forces 13 101 8 [1,0,0,0,6,4,0,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step85759 : Forces 13 101 10 [1,7,0,0,6,4,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step225219 : Forces 13 101 12 [1,7,9,0,6,4,0,5,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step225220 : Forces 13 101 12 [1,7,9,11,6,4,0,5,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step225221 : Forces 13 101 12 [1,7,9,0,6,4,11,5,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step225222 : Forces 13 101 12 [1,7,9,0,6,4,0,5,11,3,0,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step225223 : Forces 13 101 12 [1,7,9,0,6,4,0,5,0,3,11,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step147033 : Forces 13 101 11 [1,7,9,0,6,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step225219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225220⟩, True.intro⟩, True.intro⟩, step225221⟩, True.intro⟩, step225222⟩, True.intro⟩, step225223⟩, True.intro⟩
  decide +kernel

theorem step85760 : Forces 13 101 10 [1,7,9,0,6,4,0,5,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step147033
  decide +kernel

theorem step85761 : Forces 13 101 10 [1,7,0,9,6,4,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(278,p 0x3262d45494a039ce),(556,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step85762 : Forces 13 101 10 [1,7,0,0,6,4,9,5,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85763 : Forces 13 101 10 [1,7,0,0,6,4,0,5,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step387453 : Forces 13 101 14 [1,7,0,0,6,4,0,5,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step441301 : Forces 13 101 16 [1,7,13,0,6,4,0,5,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step441302 : Forces 13 101 16 [1,7,13,15,6,4,0,5,0,3,9,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step441303 : Forces 13 101 16 [1,7,13,0,6,4,15,5,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step441304 : Forces 13 101 16 [1,7,13,0,6,4,0,5,15,3,9,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step424228 : Forces 13 101 15 [1,7,13,0,6,4,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step441301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441302⟩, True.intro⟩, True.intro⟩, step441303⟩, True.intro⟩, step441304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387454 : Forces 13 101 14 [1,7,13,0,6,4,0,5,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424228
  decide +kernel

theorem step441305 : Forces 13 101 16 [1,7,0,13,6,4,0,5,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step441306 : Forces 13 101 16 [1,7,15,13,6,4,0,5,0,3,9,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step441307 : Forces 13 101 16 [1,7,0,13,6,4,15,5,0,3,9,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step441308 : Forces 13 101 16 [1,7,0,13,6,4,0,5,15,3,9,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step424229 : Forces 13 101 15 [1,7,0,13,6,4,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step441305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441307⟩, True.intro⟩, step441308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387455 : Forces 13 101 14 [1,7,0,13,6,4,0,5,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424229
  decide +kernel

theorem step387456 : Forces 13 101 14 [1,7,0,0,6,4,13,5,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94940d24318818c2)] ?_
  decide +kernel

theorem step387457 : Forces 13 101 14 [1,7,0,0,6,4,0,5,13,3,9,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d2c318818c2)] ?_
  decide +kernel

theorem step318454 : Forces 13 101 13 [1,7,0,0,6,4,0,5,0,3,9,2] [] Required := by
  refine splitGap ?_ step387453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387454⟩, step387455⟩, True.intro⟩, True.intro⟩, step387456⟩, True.intro⟩, step387457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225224 : Forces 13 101 12 [1,7,0,0,6,4,0,5,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318454
  decide +kernel

theorem step147034 : Forces 13 101 11 [1,7,0,0,6,4,0,5,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225224
  decide +kernel

theorem step85764 : Forces 13 101 10 [1,7,0,0,6,4,0,5,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step147034
  decide +kernel

theorem step41460 : Forces 13 101 9 [1,7,0,0,6,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85760⟩, step85761⟩, True.intro⟩, True.intro⟩, step85762⟩, True.intro⟩, step85763⟩, True.intro⟩, step85764⟩, True.intro⟩
  decide +kernel

theorem step18769 : Forces 13 101 8 [1,7,0,0,6,4,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41460
  decide +kernel

theorem step41461 : Forces 13 101 9 [1,0,7,0,6,4,0,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step225225 : Forces 13 101 12 [1,8,7,0,6,4,0,5,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step225226 : Forces 13 101 12 [1,8,7,11,6,4,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step225227 : Forces 13 101 12 [1,8,7,0,6,4,11,5,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step225228 : Forces 13 101 12 [1,8,7,0,6,4,0,5,11,3,0,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step225229 : Forces 13 101 12 [1,8,7,0,6,4,0,5,0,3,11,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step147035 : Forces 13 101 11 [1,8,7,0,6,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step225225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225226⟩, True.intro⟩, True.intro⟩, step225227⟩, True.intro⟩, step225228⟩, True.intro⟩, step225229⟩, True.intro⟩
  decide +kernel

theorem step85765 : Forces 13 101 10 [1,8,7,0,6,4,0,5,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step147035
  decide +kernel

theorem step41462 : Forces 13 101 9 [1,8,7,0,6,4,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85765
  decide +kernel

theorem step41463 : Forces 13 101 9 [1,0,7,8,6,4,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41464 : Forces 13 101 9 [1,0,7,0,6,4,8,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41465 : Forces 13 101 9 [1,0,7,0,6,4,0,5,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step41466 : Forces 13 101 9 [1,0,7,0,6,4,0,5,0,3,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step18770 : Forces 13 101 8 [1,0,7,0,6,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41462⟩, True.intro⟩, step41463⟩, True.intro⟩, True.intro⟩, step41464⟩, True.intro⟩, step41465⟩, True.intro⟩, step41466⟩, True.intro⟩
  decide +kernel

theorem step18771 : Forces 13 101 8 [1,0,0,7,6,4,0,5,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18772 : Forces 13 101 8 [1,0,0,0,6,4,7,5,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x64c5a8c98940c49c624c31252a89e3882),(1334,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step18773 : Forces 13 101 8 [1,0,0,0,6,4,0,5,7,3,0,2] [] Required := by
  refine collision 4 6 8 10 10 ?_
  decide +kernel

theorem step18774 : Forces 13 101 8 [1,0,0,0,6,4,0,5,0,3,7,2] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step8647 : Forces 13 101 7 [1,0,0,0,6,4,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18769⟩, step18770⟩, step18771⟩, True.intro⟩, True.intro⟩, step18772⟩, True.intro⟩, step18773⟩, True.intro⟩, step18774⟩, True.intro⟩
  decide +kernel

theorem step8648 : Forces 13 101 7 [1,0,0,0,0,4,6,5,0,3,0,2] [] Required := by
  refine priced 10003 [(380,p 0xc98b519312818938c498aa289e3882),(316,p 0xc98b519292814938a49889a4922082),(380,p 0x64c5a859248e1882),(127,p 0x64c5a859238a1082),(379,p 0x19316a1238a1082)] ?_
  decide +kernel

theorem step8649 : Forces 13 101 7 [1,0,0,0,0,4,0,5,6,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

end Pure13L101
