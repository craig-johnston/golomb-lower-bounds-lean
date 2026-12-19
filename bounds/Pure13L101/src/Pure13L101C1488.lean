import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40922 : Forces 13 101 9 [1,4,0,0,0,0,0,6,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step40923 : Forces 13 101 9 [1,4,8,0,0,0,0,6,0,3,7,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step40924 : Forces 13 101 9 [1,4,0,8,0,0,0,6,0,3,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282279a294824418820c2),(5000,p 0x79a294a)] ?_
  decide +kernel

theorem step224933 : Forces 13 101 12 [1,4,0,0,8,0,0,6,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step224934 : Forces 13 101 12 [1,4,11,0,8,0,0,6,0,3,7,2] [] Required := by
  refine priced 5 [(1,p 0x2a4a5044d18c5162106),(1,p 0x14948f3463142108),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step387270 : Forces 13 101 14 [1,4,0,11,8,0,0,6,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step387271 : Forces 13 101 14 [1,4,13,11,8,0,0,6,0,3,7,2] [] Required := by
  refine priced 10 [(1,p 0xc9894154473143188)] ?_
  decide +kernel

theorem step424008 : Forces 13 101 15 [1,4,0,11,8,13,0,6,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424009 : Forces 13 101 15 [1,4,14,11,8,13,0,6,0,3,7,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step441145 : Forces 13 101 16 [1,4,0,11,8,13,14,6,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441146 : Forces 13 101 16 [1,4,15,11,8,13,14,6,0,3,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441147 : Forces 13 101 16 [1,4,0,11,8,13,14,6,15,3,7,2] [] Required := by
  refine collision 5 7 8 12 27 ?_
  decide +kernel

theorem step424010 : Forces 13 101 15 [1,4,0,11,8,13,14,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step441145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424011 : Forces 13 101 15 [1,4,0,11,8,13,0,6,14,3,7,2] [] Required := by
  refine collision 3 6 7 12 32 ?_
  decide +kernel

theorem step387272 : Forces 13 101 14 [1,4,0,11,8,13,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step424008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424010⟩, True.intro⟩, step424011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387273 : Forces 13 101 14 [1,4,0,11,8,0,13,6,0,3,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step387274 : Forces 13 101 14 [1,4,0,11,8,0,0,6,13,3,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step318211 : Forces 13 101 13 [1,4,0,11,8,0,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step387270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387271⟩, True.intro⟩, True.intro⟩, step387272⟩, step387273⟩, True.intro⟩, step387274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224935 : Forces 13 101 12 [1,4,0,11,8,0,0,6,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318211
  decide +kernel

theorem step387275 : Forces 13 101 14 [1,4,0,0,8,11,0,6,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step387276 : Forces 13 101 14 [1,4,13,0,8,11,0,6,0,3,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step424012 : Forces 13 101 15 [1,4,0,13,8,11,0,6,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424013 : Forces 13 101 15 [1,4,14,13,8,11,0,6,0,3,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step441148 : Forces 13 101 16 [1,4,0,13,8,11,14,6,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441149 : Forces 13 101 16 [1,4,15,13,8,11,14,6,0,3,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441150 : Forces 13 101 16 [1,4,0,13,8,11,14,6,15,3,7,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step424014 : Forces 13 101 15 [1,4,0,13,8,11,14,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step441148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424015 : Forces 13 101 15 [1,4,0,13,8,11,0,6,14,3,7,2] [] Required := by
  refine collision 3 6 7 12 32 ?_
  decide +kernel

theorem step387277 : Forces 13 101 14 [1,4,0,13,8,11,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step424012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424014⟩, True.intro⟩, step424015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387278 : Forces 13 101 14 [1,4,0,0,8,11,13,6,0,3,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step387279 : Forces 13 101 14 [1,4,0,0,8,11,0,6,13,3,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step318212 : Forces 13 101 13 [1,4,0,0,8,11,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step387275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387276⟩, step387277⟩, True.intro⟩, True.intro⟩, step387278⟩, True.intro⟩, step387279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224936 : Forces 13 101 12 [1,4,0,0,8,11,0,6,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318212
  decide +kernel

theorem step387280 : Forces 13 101 14 [1,4,0,0,8,0,11,6,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step387281 : Forces 13 101 14 [1,4,13,0,8,0,11,6,0,3,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step424016 : Forces 13 101 15 [1,4,0,13,8,0,11,6,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step424017 : Forces 13 101 15 [1,4,14,13,8,0,11,6,0,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x5494a0318c)] ?_
  decide +kernel

theorem step441151 : Forces 13 101 16 [1,4,0,13,8,14,11,6,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441152 : Forces 13 101 16 [1,4,15,13,8,14,11,6,0,3,7,2] [] Required := by
  refine collision 0 4 4 7 33 ?_
  decide +kernel

theorem step441153 : Forces 13 101 16 [1,4,0,13,8,14,11,6,15,3,7,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step424018 : Forces 13 101 15 [1,4,0,13,8,14,11,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step441151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424019 : Forces 13 101 15 [1,4,0,13,8,0,11,6,14,3,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step387282 : Forces 13 101 14 [1,4,0,13,8,0,11,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step424016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424017⟩, True.intro⟩, True.intro⟩, step424018⟩, True.intro⟩, True.intro⟩, step424019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424020 : Forces 13 101 15 [1,4,0,0,8,13,11,6,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step424021 : Forces 13 101 15 [1,4,14,0,8,13,11,6,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a02908),(2,p 0x2108)] ?_
  decide +kernel

theorem step441154 : Forces 13 101 16 [1,4,0,14,8,13,11,6,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448191 : Forces 13 101 17 [1,4,15,14,8,13,11,6,0,3,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step448192 : Forces 13 101 17 [1,4,15,14,8,13,11,6,16,3,7,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step441155 : Forces 13 101 16 [1,4,15,14,8,13,11,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step448191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441156 : Forces 13 101 16 [1,4,0,14,8,13,11,6,15,3,7,2] [] Required := by
  refine collision 5 7 7 10 24 ?_
  decide +kernel

theorem step424022 : Forces 13 101 15 [1,4,0,14,8,13,11,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step441154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424023 : Forces 13 101 15 [1,4,0,0,8,13,11,6,14,3,7,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step387283 : Forces 13 101 14 [1,4,0,0,8,13,11,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step424020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424021⟩, step424022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387284 : Forces 13 101 14 [1,4,0,0,8,0,11,6,13,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step318213 : Forces 13 101 13 [1,4,0,0,8,0,11,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step387280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387281⟩, step387282⟩, True.intro⟩, step387283⟩, True.intro⟩, True.intro⟩, step387284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224937 : Forces 13 101 12 [1,4,0,0,8,0,11,6,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318213
  decide +kernel

theorem step224938 : Forces 13 101 12 [1,4,0,0,8,0,0,6,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step146398 : Forces 13 101 11 [1,4,0,0,8,0,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step224933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224934⟩, step224935⟩, True.intro⟩, step224936⟩, step224937⟩, True.intro⟩, step224938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85112 : Forces 13 101 10 [1,4,0,0,8,0,0,6,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146398
  decide +kernel

theorem step40925 : Forces 13 101 9 [1,4,0,0,8,0,0,6,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85112
  decide +kernel

theorem step224939 : Forces 13 101 12 [1,4,0,0,0,8,0,6,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step224940 : Forces 13 101 12 [1,4,11,0,0,8,0,6,0,3,7,2] [] Required := by
  refine priced 10000 [(769,p 0xc98941120e61a68841842082102),(769,p 0xa9294111ce61a2108),(770,p 0x52521ce71a2108),(3846,p 0x1ce7162108)] ?_
  decide +kernel

theorem step387285 : Forces 13 101 14 [1,4,0,11,0,8,0,6,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step387286 : Forces 13 101 14 [1,4,13,11,0,8,0,6,0,3,7,2] [] Required := by
  refine priced 6 [(1,p 0xc94941120e61a3148)] ?_
  decide +kernel

theorem step424024 : Forces 13 101 15 [1,4,0,11,13,8,0,6,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424025 : Forces 13 101 15 [1,4,14,11,13,8,0,6,0,3,7,2] [] Required := by
  refine priced 7 [(1,p 0x192d282241cc)] ?_
  decide +kernel

theorem step441157 : Forces 13 101 16 [1,4,0,11,13,8,14,6,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441158 : Forces 13 101 16 [1,4,15,11,13,8,14,6,0,3,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441159 : Forces 13 101 16 [1,4,0,11,13,8,14,6,15,3,7,2] [] Required := by
  refine collision 3 5 7 10 24 ?_
  decide +kernel

theorem step424026 : Forces 13 101 15 [1,4,0,11,13,8,14,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step441157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424027 : Forces 13 101 15 [1,4,0,11,13,8,0,6,14,3,7,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step387287 : Forces 13 101 14 [1,4,0,11,13,8,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step424024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424026⟩, True.intro⟩, step424027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387288 : Forces 13 101 14 [1,4,0,11,0,8,13,6,0,3,7,2] [] Required := by
  refine priced 9 [(1,p 0x32625025271e314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step387289 : Forces 13 101 14 [1,4,0,11,0,8,0,6,13,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318214 : Forces 13 101 13 [1,4,0,11,0,8,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step387285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387286⟩, True.intro⟩, step387287⟩, True.intro⟩, step387288⟩, True.intro⟩, step387289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224941 : Forces 13 101 12 [1,4,0,11,0,8,0,6,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318214
  decide +kernel

theorem step387290 : Forces 13 101 14 [1,4,0,0,11,8,0,6,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step387291 : Forces 13 101 14 [1,4,13,0,11,8,0,6,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0x14948839c2108)] ?_
  decide +kernel

theorem step424028 : Forces 13 101 15 [1,4,0,13,11,8,0,6,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424029 : Forces 13 101 15 [1,4,14,13,11,8,0,6,0,3,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step441160 : Forces 13 101 16 [1,4,0,13,11,8,14,6,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441161 : Forces 13 101 16 [1,4,15,13,11,8,14,6,0,3,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441162 : Forces 13 101 16 [1,4,0,13,11,8,14,6,15,3,7,2] [] Required := by
  refine collision 4 7 7 12 33 ?_
  decide +kernel

theorem step424030 : Forces 13 101 15 [1,4,0,13,11,8,14,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step441160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424031 : Forces 13 101 15 [1,4,0,13,11,8,0,6,14,3,7,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step387292 : Forces 13 101 14 [1,4,0,13,11,8,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step424028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424030⟩, True.intro⟩, step424031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387293 : Forces 13 101 14 [1,4,0,0,11,8,13,6,0,3,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step387294 : Forces 13 101 14 [1,4,0,0,11,8,0,6,13,3,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step318215 : Forces 13 101 13 [1,4,0,0,11,8,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step387290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387291⟩, step387292⟩, True.intro⟩, True.intro⟩, step387293⟩, True.intro⟩, step387294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224942 : Forces 13 101 12 [1,4,0,0,11,8,0,6,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318215
  decide +kernel

theorem step224943 : Forces 13 101 12 [1,4,0,0,0,8,11,6,0,3,7,2] [] Required := by
  refine priced 5 [(1,p 0x2e525034b24318818c2),(1,p 0x59218c6),(1,p 0x162108)] ?_
  decide +kernel

theorem step224944 : Forces 13 101 12 [1,4,0,0,0,8,0,6,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step146399 : Forces 13 101 11 [1,4,0,0,0,8,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step224939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224940⟩, step224941⟩, step224942⟩, True.intro⟩, step224943⟩, True.intro⟩, step224944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85113 : Forces 13 101 10 [1,4,0,0,0,8,0,6,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146399
  decide +kernel

theorem step40926 : Forces 13 101 9 [1,4,0,0,0,8,0,6,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85113
  decide +kernel

theorem step40927 : Forces 13 101 9 [1,4,0,0,0,0,8,6,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0x29291a59218c6),(1,p 0x1a59218c6)] ?_
  decide +kernel

theorem step40928 : Forces 13 101 9 [1,4,0,0,0,0,0,6,8,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step18409 : Forces 13 101 8 [1,4,0,0,0,0,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step40922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40923⟩, step40924⟩, step40925⟩, step40926⟩, step40927⟩, True.intro⟩, step40928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18410 : Forces 13 101 8 [1,4,0,0,0,0,0,0,6,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a18b4994d344f2c518828c2),(1,p 0x19316a18b4934d13cd24418820c2),(1,p 0xc98b51344f34b1c318818c2)] ?_
  decide +kernel

theorem step18411 : Forces 13 101 8 [1,4,7,0,0,0,0,0,6,3,0,2] [] Required := by
  refine priced 10002 [(357,p 0xc98b50c5a4caaaa678c41862083102),(1072,p 0xc98b50c5a4aa679e58841842082102),(357,p 0xc5ac79a294a)] ?_
  decide +kernel

theorem step18412 : Forces 13 101 8 [1,4,0,7,0,0,0,0,6,3,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a4baa89e39482c418820c2),(1,p 0xc98b50c5a4aa279e314824418820c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step40929 : Forces 13 101 9 [1,4,0,0,7,0,0,0,6,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step40930 : Forces 13 101 9 [1,4,8,0,7,0,0,0,6,3,0,2] [] Required := by
  refine priced 9998 [(238,p 0x64c5a862d265554931478c41862083102),(476,p 0x64c5a862d255544731468a41852082902),(873,p 0x19316a18b49544f1cc5162106),(80,p 0x89e318c),(238,p 0x1e318c)] ?_
  decide +kernel

theorem step40931 : Forces 13 101 9 [1,4,0,8,7,0,0,0,6,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a862d265544731439882c518828c2),(1,p 0x64c5a862d255544731439882c418820c2),(1,p 0x64c5a862d25513c7314318824318818c2)] ?_
  decide +kernel

theorem step146400 : Forces 13 101 11 [1,4,0,0,7,8,0,0,6,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step146401 : Forces 13 101 11 [1,4,10,0,7,8,0,0,6,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step146402 : Forces 13 101 11 [1,4,0,10,7,8,0,0,6,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d4316932a94730839439c834618830c2),(2,p 0x19316a18b49544739839ca24318818c2)] ?_
  decide +kernel

theorem step224945 : Forces 13 101 12 [1,4,0,0,7,8,10,0,6,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step224946 : Forces 13 101 12 [1,4,11,0,7,8,10,0,6,3,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step224947 : Forces 13 101 12 [1,4,0,11,7,8,10,0,6,3,0,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step224948 : Forces 13 101 12 [1,4,0,0,7,8,10,11,6,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step224949 : Forces 13 101 12 [1,4,0,0,7,8,10,0,6,3,11,2] [] Required := by
  refine priced 4 [(1,p 0x992838d24318818c2)] ?_
  decide +kernel

theorem step146403 : Forces 13 101 11 [1,4,0,0,7,8,10,0,6,3,0,2] [] Required := by
  refine splitGap ?_ step224945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224946⟩, step224947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224948⟩, True.intro⟩, True.intro⟩, step224949⟩, True.intro⟩
  decide +kernel

theorem step146404 : Forces 13 101 11 [1,4,0,0,7,8,0,10,6,3,0,2] [] Required := by
  refine priced 5001 [(521,p 0x3262d4316918b41524e60e728d2c518828c2),(104,p 0x3262d4316918b41524e60e728d1c318818c2)] ?_
  decide +kernel

theorem step146405 : Forces 13 101 11 [1,4,0,0,7,8,0,0,6,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step85114 : Forces 13 101 10 [1,4,0,0,7,8,0,0,6,3,0,2] [] Required := by
  refine splitGap ?_ step146400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146401⟩, step146402⟩, True.intro⟩, True.intro⟩, step146403⟩, step146404⟩, True.intro⟩, True.intro⟩, step146405⟩, True.intro⟩
  decide +kernel

theorem step40932 : Forces 13 101 9 [1,4,0,0,7,8,0,0,6,3,0,2] [] Required := by
  refine advance 8 10 ?_ step85114
  decide +kernel

theorem step40933 : Forces 13 101 9 [1,4,0,0,7,0,8,0,6,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c88e628d2c418820c2),(278,p 0x64c5a862d254941c78e628d2c418820c2),(556,p 0x64c5a862d254941c78e628d24318818c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step40934 : Forces 13 101 9 [1,4,0,0,7,0,0,8,6,3,0,2] [] Required := by
  refine priced 10003 [(269,p 0x64c5a862d2316832a94629134618830c2),(215,p 0x64c5a862d231682a990628d34518828c2),(215,p 0x64c5a862d231682a88e628d2c518828c2),(215,p 0x3262d431692278c628d24318818c2),(215,p 0x3262d431692278c628b24318818c2),(323,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step40935 : Forces 13 101 9 [1,4,0,0,7,0,0,0,6,3,8,2] [] Required := by
  refine priced 9999 [(588,p 0xcaa890628f2c518820c2),(588,p 0xaa288e628d24418820c2),(589,p 0x8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step18413 : Forces 13 101 8 [1,4,0,0,7,0,0,0,6,3,0,2] [] Required := by
  refine splitGap ?_ step40929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40930⟩, step40931⟩, True.intro⟩, step40932⟩, step40933⟩, step40934⟩, True.intro⟩, True.intro⟩, step40935⟩, True.intro⟩
  decide +kernel

theorem step40936 : Forces 13 101 9 [1,4,0,0,0,7,0,0,6,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40937 : Forces 13 101 9 [1,4,8,0,0,7,0,0,6,3,0,2] [] Required := by
  refine priced 10000 [(337,p 0x64c5a862d265528e62278c41862083102),(112,p 0x64c5a862d255520e61e68a41842082102),(506,p 0x64c5a862d255320e61e68a41842082102),(112,p 0x64c5a862d255320e61e58841842082102),(731,p 0x3262d44cf1ce61a2108)] ?_
  decide +kernel

theorem step40938 : Forces 13 101 9 [1,4,0,8,0,7,0,0,6,3,0,2] [] Required := by
  refine priced 10001 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d255120e61e314824418820c2),(312,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step146406 : Forces 13 101 11 [1,4,0,0,8,7,0,0,6,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step146407 : Forces 13 101 11 [1,4,10,0,8,7,0,0,6,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step146408 : Forces 13 101 11 [1,4,0,10,8,7,0,0,6,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d4316932a94730839439c834618830c2),(2,p 0x19316a18b49544739839ca24318818c2)] ?_
  decide +kernel

theorem step224950 : Forces 13 101 12 [1,4,0,0,8,7,10,0,6,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step224951 : Forces 13 101 12 [1,4,11,0,8,7,10,0,6,3,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step224952 : Forces 13 101 12 [1,4,0,11,8,7,10,0,6,3,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b50c5a4c94838a418420a34618830c2),(2,p 0x3262d431692a420e24318818c2)] ?_
  decide +kernel

theorem step224953 : Forces 13 101 12 [1,4,0,0,8,7,10,11,6,3,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step224954 : Forces 13 101 12 [1,4,0,0,8,7,10,0,6,3,11,2] [] Required := by
  refine priced 4 [(1,p 0x992838d24318818c2)] ?_
  decide +kernel

theorem step146409 : Forces 13 101 11 [1,4,0,0,8,7,10,0,6,3,0,2] [] Required := by
  refine splitGap ?_ step224950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224951⟩, step224952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224953⟩, True.intro⟩, True.intro⟩, step224954⟩, True.intro⟩
  decide +kernel

theorem step146410 : Forces 13 101 11 [1,4,0,0,8,7,0,10,6,3,0,2] [] Required := by
  refine priced 5001 [(521,p 0x3262d4316918b41524e60e728d2c518828c2),(104,p 0x3262d4316918b41524e60e728d1c318818c2)] ?_
  decide +kernel

theorem step146411 : Forces 13 101 11 [1,4,0,0,8,7,0,0,6,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step85115 : Forces 13 101 10 [1,4,0,0,8,7,0,0,6,3,0,2] [] Required := by
  refine splitGap ?_ step146406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146407⟩, step146408⟩, True.intro⟩, True.intro⟩, step146409⟩, step146410⟩, True.intro⟩, True.intro⟩, step146411⟩, True.intro⟩
  decide +kernel

theorem step40939 : Forces 13 101 9 [1,4,0,0,8,7,0,0,6,3,0,2] [] Required := by
  refine advance 8 10 ?_ step85115
  decide +kernel

theorem step40940 : Forces 13 101 9 [1,4,0,0,0,7,8,0,6,3,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5a862d254941c420c3cd24418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step40941 : Forces 13 101 9 [1,4,0,0,0,7,0,8,6,3,0,2] [] Required := by
  refine priced 10001 [(455,p 0x64c5a862d231682a51cc44f34518828c2),(681,p 0x64c5a862d231682a41cc3cd2c418820c2),(228,p 0x64c5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step40942 : Forces 13 101 9 [1,4,0,0,0,7,0,0,6,3,8,2] [] Required := by
  refine priced 9999 [(588,p 0xcaa41cc44f2c518820c2),(588,p 0xaa241cc3cd24418820c2),(589,p 0x8a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step18414 : Forces 13 101 8 [1,4,0,0,0,7,0,0,6,3,0,2] [] Required := by
  refine splitGap ?_ step40936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40937⟩, step40938⟩, step40939⟩, True.intro⟩, step40940⟩, step40941⟩, True.intro⟩, True.intro⟩, step40942⟩, True.intro⟩
  decide +kernel

theorem step18415 : Forces 13 101 8 [1,4,0,0,0,0,7,0,6,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0xc98b50c5a4a9483913cd24418820c2),(834,p 0xc98b50c5a4a92838f3cd24418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step18416 : Forces 13 101 8 [1,4,0,0,0,0,0,7,6,3,0,2] [] Required := by
  refine priced 9998 [(265,p 0xc98b50c5a462d05d554f34518828c2),(620,p 0xc98b50c5a462d05533cd2c518828c2),(442,p 0x64c5a862d244f34b24318818c2),(266,p 0x1a294a)] ?_
  decide +kernel

theorem step18417 : Forces 13 101 8 [1,4,0,0,0,0,0,0,6,3,7,2] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step8493 : Forces 13 101 7 [1,4,0,0,0,0,0,0,6,3,0,2] [] Required := by
  refine splitGap ?_ step18410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18411⟩, step18412⟩, step18413⟩, step18414⟩, step18415⟩, step18416⟩, True.intro⟩, True.intro⟩, step18417⟩, True.intro⟩
  decide +kernel

theorem step8494 : Forces 13 101 7 [1,4,0,0,0,0,0,0,0,3,6,2] [] Required := by
  refine priced 1 [(1,p 0x9a279a59218c6)] ?_
  decide +kernel

theorem step3245 : Forces 13 101 6 [1,0,4,0,0,0,0,0,0,3,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d344f1483162882),(1,p 0x3262d46534d13cd1083122082),(1,p 0xc98b5134d13cd14840e1882)] ?_
  decide +kernel

end Pure13L101
