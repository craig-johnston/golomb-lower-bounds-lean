import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37557 : Forces 13 101 9 [1,0,0,5,0,3,0,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step139330 : Forces 13 101 11 [1,8,0,5,0,3,0,0,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139331 : Forces 13 101 11 [1,8,10,5,0,3,0,0,0,7,4,2] [] Required := by
  refine priced 10001 [(1429,p 0x194d120e61a3148),(1428,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step139332 : Forces 13 101 11 [1,8,0,5,10,3,0,0,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step139333 : Forces 13 101 11 [1,8,0,5,0,3,10,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step309194 : Forces 13 101 13 [1,8,0,5,0,3,0,10,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309195 : Forces 13 101 13 [1,8,12,5,0,3,0,10,0,7,4,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a3148),(1667,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step420507 : Forces 13 101 15 [1,8,0,5,12,3,0,10,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420508 : Forces 13 101 15 [1,8,14,5,12,3,0,10,0,7,4,2] [] Required := by
  refine priced 5 [(1,p 0x324a5044839839ca)] ?_
  decide +kernel

theorem step420509 : Forces 13 101 15 [1,8,0,5,12,3,14,10,0,7,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step447245 : Forces 13 101 17 [1,8,0,5,12,3,0,10,14,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step447246 : Forces 13 101 17 [1,8,16,5,12,3,0,10,14,7,4,2] [] Required := by
  refine collision 0 3 8 11 25 ?_
  decide +kernel

theorem step447247 : Forces 13 101 17 [1,8,0,5,12,3,16,10,14,7,4,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step439463 : Forces 13 101 16 [1,8,0,5,12,3,0,10,14,7,4,2] [] Required := by
  refine splitGap ?_ step447245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420510 : Forces 13 101 15 [1,8,0,5,12,3,0,10,14,7,4,2] [] Required := by
  refine advance 4 6 ?_ step439463
  decide +kernel

theorem step381061 : Forces 13 101 14 [1,8,0,5,12,3,0,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step420507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420509⟩, True.intro⟩, step420510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309196 : Forces 13 101 13 [1,8,0,5,12,3,0,10,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381061
  decide +kernel

theorem step420511 : Forces 13 101 15 [1,8,0,5,0,3,12,10,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420512 : Forces 13 101 15 [1,8,14,5,0,3,12,10,0,7,4,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step420513 : Forces 13 101 15 [1,8,0,5,14,3,12,10,0,7,4,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step420514 : Forces 13 101 15 [1,8,0,5,0,3,12,10,14,7,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step381062 : Forces 13 101 14 [1,8,0,5,0,3,12,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step420511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420512⟩, True.intro⟩, step420513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309197 : Forces 13 101 13 [1,8,0,5,0,3,12,10,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381062
  decide +kernel

theorem step420515 : Forces 13 101 15 [1,8,0,5,0,3,0,10,12,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step420516 : Forces 13 101 15 [1,8,14,5,0,3,0,10,12,7,4,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step420517 : Forces 13 101 15 [1,8,0,5,14,3,0,10,12,7,4,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step439464 : Forces 13 101 16 [1,8,0,5,0,3,14,10,12,7,4,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step439465 : Forces 13 101 16 [1,8,15,5,0,3,14,10,12,7,4,2] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step439466 : Forces 13 101 16 [1,8,0,5,15,3,14,10,12,7,4,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step420518 : Forces 13 101 15 [1,8,0,5,0,3,14,10,12,7,4,2] [] Required := by
  refine splitGap ?_ step439464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439465⟩, True.intro⟩, step439466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381063 : Forces 13 101 14 [1,8,0,5,0,3,0,10,12,7,4,2] [] Required := by
  refine splitGap ?_ step420515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420516⟩, True.intro⟩, step420517⟩, True.intro⟩, step420518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309198 : Forces 13 101 13 [1,8,0,5,0,3,0,10,12,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381063
  decide +kernel

theorem step216404 : Forces 13 101 12 [1,8,0,5,0,3,0,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step309194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309195⟩, True.intro⟩, step309196⟩, True.intro⟩, step309197⟩, True.intro⟩, step309198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139334 : Forces 13 101 11 [1,8,0,5,0,3,0,10,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step216404
  decide +kernel

theorem step139335 : Forces 13 101 11 [1,8,0,5,0,3,0,0,10,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x4d120e61a314824318818c2)] ?_
  decide +kernel

theorem step79029 : Forces 13 101 10 [1,8,0,5,0,3,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step139330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139331⟩, True.intro⟩, step139332⟩, True.intro⟩, step139333⟩, step139334⟩, step139335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37558 : Forces 13 101 9 [1,8,0,5,0,3,0,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step79029
  decide +kernel

theorem step37559 : Forces 13 101 9 [1,0,8,5,0,3,0,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step37560 : Forces 13 101 9 [1,0,0,5,8,3,0,0,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step37561 : Forces 13 101 9 [1,0,0,5,0,3,8,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step79030 : Forces 13 101 10 [1,0,0,5,0,3,0,8,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step309199 : Forces 13 101 13 [1,9,0,5,0,3,0,8,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309200 : Forces 13 101 13 [1,9,12,5,0,3,0,8,0,7,4,2] [] Required := by
  refine priced 8 [(1,p 0xc92941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step420519 : Forces 13 101 15 [1,9,0,5,12,3,0,8,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420520 : Forces 13 101 15 [1,9,14,5,12,3,0,8,0,7,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x32525044839839ca),(1428,p 0x25291e39cc)] ?_
  decide +kernel

theorem step420521 : Forces 13 101 15 [1,9,0,5,12,3,14,8,0,7,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step447248 : Forces 13 101 17 [1,9,0,5,12,3,0,8,14,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step447249 : Forces 13 101 17 [1,9,16,5,12,3,0,8,14,7,4,2] [] Required := by
  refine collision 1 3 8 11 25 ?_
  decide +kernel

theorem step447250 : Forces 13 101 17 [1,9,0,5,12,3,16,8,14,7,4,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step439467 : Forces 13 101 16 [1,9,0,5,12,3,0,8,14,7,4,2] [] Required := by
  refine splitGap ?_ step447248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420522 : Forces 13 101 15 [1,9,0,5,12,3,0,8,14,7,4,2] [] Required := by
  refine advance 4 6 ?_ step439467
  decide +kernel

theorem step381064 : Forces 13 101 14 [1,9,0,5,12,3,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step420519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420521⟩, True.intro⟩, step420522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309201 : Forces 13 101 13 [1,9,0,5,12,3,0,8,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381064
  decide +kernel

theorem step420523 : Forces 13 101 15 [1,9,0,5,0,3,12,8,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420524 : Forces 13 101 15 [1,9,14,5,0,3,12,8,0,7,4,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step447251 : Forces 13 101 17 [1,9,0,5,14,3,12,8,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450709 : Forces 13 101 19 [1,9,16,5,14,3,12,8,0,7,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450710 : Forces 13 101 19 [1,9,16,5,14,3,12,8,18,7,4,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step450020 : Forces 13 101 18 [1,9,16,5,14,3,12,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step450709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447252 : Forces 13 101 17 [1,9,16,5,14,3,12,8,0,7,4,2] [] Required := by
  refine advance 4 6 ?_ step450020
  decide +kernel

theorem step447253 : Forces 13 101 17 [1,9,0,5,14,3,12,8,16,7,4,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439468 : Forces 13 101 16 [1,9,0,5,14,3,12,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step447251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420525 : Forces 13 101 15 [1,9,0,5,14,3,12,8,0,7,4,2] [] Required := by
  refine advance 5 7 ?_ step439468
  decide +kernel

theorem step420526 : Forces 13 101 15 [1,9,0,5,0,3,12,8,14,7,4,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step381065 : Forces 13 101 14 [1,9,0,5,0,3,12,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step420523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420524⟩, True.intro⟩, step420525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309202 : Forces 13 101 13 [1,9,0,5,0,3,12,8,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381065
  decide +kernel

theorem step309203 : Forces 13 101 13 [1,9,0,5,0,3,0,8,12,7,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step216405 : Forces 13 101 12 [1,9,0,5,0,3,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step309199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309200⟩, True.intro⟩, step309201⟩, True.intro⟩, step309202⟩, True.intro⟩, step309203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139336 : Forces 13 101 11 [1,9,0,5,0,3,0,8,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step216405
  decide +kernel

theorem step79031 : Forces 13 101 10 [1,9,0,5,0,3,0,8,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step139336
  decide +kernel

theorem step139337 : Forces 13 101 11 [1,0,9,5,0,3,0,8,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step139338 : Forces 13 101 11 [1,10,9,5,0,3,0,8,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step139339 : Forces 13 101 11 [1,0,9,5,10,3,0,8,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step139340 : Forces 13 101 11 [1,0,9,5,0,3,10,8,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step139341 : Forces 13 101 11 [1,0,9,5,0,3,0,8,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step79032 : Forces 13 101 10 [1,0,9,5,0,3,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step139337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139338⟩, True.intro⟩, True.intro⟩, step139339⟩, True.intro⟩, step139340⟩, True.intro⟩, step139341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79033 : Forces 13 101 10 [1,0,0,5,9,3,0,8,0,7,4,2] [] Required := by
  refine priced 10001 [(455,p 0xc98941324e61072883906922082),(454,p 0xc98941120e61072873906922082),(455,p 0x12948739c48a1082),(1363,p 0x12948739c38a1082),(455,p 0x739c38a1082)] ?_
  decide +kernel

theorem step139342 : Forces 13 101 11 [1,0,0,5,0,3,9,8,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step139343 : Forces 13 101 11 [1,10,0,5,0,3,9,8,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step139344 : Forces 13 101 11 [1,0,10,5,0,3,9,8,0,7,4,2] [] Required := by
  refine priced 9999 [(952,p 0x64c4a04a4e252622394818a3122082),(477,p 0x12948d14a40a1082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step139345 : Forces 13 101 11 [1,0,0,5,10,3,9,8,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step139346 : Forces 13 101 11 [1,0,0,5,0,3,9,8,10,7,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step79034 : Forces 13 101 10 [1,0,0,5,0,3,9,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step139342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139343⟩, step139344⟩, True.intro⟩, step139345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79035 : Forces 13 101 10 [1,0,0,5,0,3,0,8,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step37562 : Forces 13 101 9 [1,0,0,5,0,3,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step79030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79031⟩, step79032⟩, True.intro⟩, step79033⟩, True.intro⟩, step79034⟩, True.intro⟩, step79035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37563 : Forces 13 101 9 [1,0,0,5,0,3,0,0,8,7,4,2] [] Required := by
  refine priced 10000 [(625,p 0xca649cc3c72904922082),(313,p 0x9a641cc3c62904922082),(312,p 0x9a241cc3c629048e1882),(781,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step16865 : Forces 13 101 8 [1,0,0,5,0,3,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step37557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37558⟩, step37559⟩, True.intro⟩, step37560⟩, True.intro⟩, step37561⟩, step37562⟩, step37563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16866 : Forces 13 101 8 [1,0,0,0,5,3,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc20e51e5962882),(1,p 0xcb29a641cc1ce51a4922082),(1,p 0x6534d11ce61638e1882)] ?_
  decide +kernel

theorem step16867 : Forces 13 101 8 [1,7,0,0,5,3,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step79036 : Forces 13 101 10 [1,0,7,0,5,3,0,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step216406 : Forces 13 101 12 [1,9,7,0,5,3,0,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step216407 : Forces 13 101 12 [1,9,7,11,5,3,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step216408 : Forces 13 101 12 [1,9,7,0,5,3,11,0,0,0,4,2] [] Required := by
  refine priced 9998 [(526,p 0x19659250712830941478e41862083102),(2632,p 0x174c84202108),(1579,p 0x264210)] ?_
  decide +kernel

theorem step309204 : Forces 13 101 13 [1,9,7,0,5,3,0,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step309205 : Forces 13 101 13 [1,9,7,12,5,3,0,11,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step381066 : Forces 13 101 14 [1,9,7,0,5,3,12,11,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step381067 : Forces 13 101 14 [1,9,7,13,5,3,12,11,0,0,4,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step420527 : Forces 13 101 15 [1,9,7,0,5,3,12,11,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420528 : Forces 13 101 15 [1,9,7,14,5,3,12,11,13,0,4,2] [] Required := by
  refine collision 0 5 6 9 36 ?_
  decide +kernel

theorem step420529 : Forces 13 101 15 [1,9,7,0,5,3,12,11,13,14,4,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step381068 : Forces 13 101 14 [1,9,7,0,5,3,12,11,13,0,4,2] [] Required := by
  refine splitGap ?_ step420527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381069 : Forces 13 101 14 [1,9,7,0,5,3,12,11,0,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309206 : Forces 13 101 13 [1,9,7,0,5,3,12,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step381066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381068⟩, step381069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381070 : Forces 13 101 14 [1,9,7,0,5,3,0,11,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381071 : Forces 13 101 14 [1,9,7,13,5,3,0,11,12,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step381072 : Forces 13 101 14 [1,9,7,0,5,3,13,11,12,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step381073 : Forces 13 101 14 [1,9,7,0,5,3,0,11,12,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309207 : Forces 13 101 13 [1,9,7,0,5,3,0,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step381070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381071⟩, True.intro⟩, True.intro⟩, step381072⟩, True.intro⟩, True.intro⟩, step381073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309208 : Forces 13 101 13 [1,9,7,0,5,3,0,11,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216409 : Forces 13 101 12 [1,9,7,0,5,3,0,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step309204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309205⟩, True.intro⟩, True.intro⟩, step309206⟩, True.intro⟩, step309207⟩, step309208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309209 : Forces 13 101 13 [1,9,7,0,5,3,0,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step309210 : Forces 13 101 13 [1,9,7,12,5,3,0,0,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step381074 : Forces 13 101 14 [1,9,7,0,5,3,12,0,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381075 : Forces 13 101 14 [1,9,7,13,5,3,12,0,11,0,4,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step420530 : Forces 13 101 15 [1,9,7,0,5,3,12,13,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420531 : Forces 13 101 15 [1,9,7,14,5,3,12,13,11,0,4,2] [] Required := by
  refine collision 0 5 6 9 36 ?_
  decide +kernel

theorem step420532 : Forces 13 101 15 [1,9,7,0,5,3,12,13,11,14,4,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step381076 : Forces 13 101 14 [1,9,7,0,5,3,12,13,11,0,4,2] [] Required := by
  refine splitGap ?_ step420530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381077 : Forces 13 101 14 [1,9,7,0,5,3,12,0,11,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309211 : Forces 13 101 13 [1,9,7,0,5,3,12,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step381074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381076⟩, True.intro⟩, step381077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381078 : Forces 13 101 14 [1,9,7,0,5,3,0,12,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381079 : Forces 13 101 14 [1,9,7,13,5,3,0,12,11,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step381080 : Forces 13 101 14 [1,9,7,0,5,3,13,12,11,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step381081 : Forces 13 101 14 [1,9,7,0,5,3,0,12,11,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309212 : Forces 13 101 13 [1,9,7,0,5,3,0,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step381078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381079⟩, True.intro⟩, True.intro⟩, step381080⟩, True.intro⟩, True.intro⟩, step381081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309213 : Forces 13 101 13 [1,9,7,0,5,3,0,0,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216410 : Forces 13 101 12 [1,9,7,0,5,3,0,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step309209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309210⟩, True.intro⟩, True.intro⟩, step309211⟩, step309212⟩, True.intro⟩, step309213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216411 : Forces 13 101 12 [1,9,7,0,5,3,0,0,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139347 : Forces 13 101 11 [1,9,7,0,5,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step216406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216407⟩, True.intro⟩, True.intro⟩, step216408⟩, step216409⟩, step216410⟩, step216411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79037 : Forces 13 101 10 [1,9,7,0,5,3,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139347
  decide +kernel

theorem step79038 : Forces 13 101 10 [1,0,7,9,5,3,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step139348 : Forces 13 101 11 [1,0,7,0,5,3,9,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step139349 : Forces 13 101 11 [1,10,7,0,5,3,9,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step139350 : Forces 13 101 11 [1,0,7,10,5,3,9,0,0,0,4,2] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step139351 : Forces 13 101 11 [1,0,7,0,5,3,9,10,0,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x1964c4a0524e25261292911c831a3082),(735,p 0x659252812938d14830e1882),(1030,p 0x32a92940d10830e1882),(735,p 0x25290a1082)] ?_
  decide +kernel

theorem step216412 : Forces 13 101 12 [1,0,7,0,5,3,9,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step216413 : Forces 13 101 12 [1,11,7,0,5,3,9,0,10,0,4,2] [] Required := by
  refine collision 0 2 5 7 12 ?_
  decide +kernel

theorem step216414 : Forces 13 101 12 [1,0,7,11,5,3,9,0,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step216415 : Forces 13 101 12 [1,0,7,0,5,3,9,11,10,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step216416 : Forces 13 101 12 [1,0,7,0,5,3,9,0,10,11,4,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step139352 : Forces 13 101 11 [1,0,7,0,5,3,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step216412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216413⟩, True.intro⟩, step216414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216415⟩, True.intro⟩, step216416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139353 : Forces 13 101 11 [1,0,7,0,5,3,9,0,0,10,4,2] [] Required := by
  refine priced 16 [(2,p 0xca6420e210610828d14830e1882),(1,p 0x32890838b10830e1882),(1,p 0x2a890838b10830e1882),(2,p 0x4210)] ?_
  decide +kernel

theorem step79039 : Forces 13 101 10 [1,0,7,0,5,3,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step139348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139349⟩, True.intro⟩, step139350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139351⟩, step139352⟩, step139353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139354 : Forces 13 101 11 [1,0,7,0,5,3,0,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step309214 : Forces 13 101 13 [1,10,7,0,5,3,0,9,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step309215 : Forces 13 101 13 [1,10,7,12,5,3,0,9,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step381082 : Forces 13 101 14 [1,10,7,0,5,3,12,9,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step381083 : Forces 13 101 14 [1,10,7,13,5,3,12,9,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step420533 : Forces 13 101 15 [1,10,7,0,5,3,12,9,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420534 : Forces 13 101 15 [1,10,7,14,5,3,12,9,13,0,4,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step420535 : Forces 13 101 15 [1,10,7,0,5,3,12,9,13,14,4,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step381084 : Forces 13 101 14 [1,10,7,0,5,3,12,9,13,0,4,2] [] Required := by
  refine splitGap ?_ step420533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381085 : Forces 13 101 14 [1,10,7,0,5,3,12,9,0,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309216 : Forces 13 101 13 [1,10,7,0,5,3,12,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step381082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381084⟩, step381085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381086 : Forces 13 101 14 [1,10,7,0,5,3,0,9,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381087 : Forces 13 101 14 [1,10,7,13,5,3,0,9,12,0,4,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step381088 : Forces 13 101 14 [1,10,7,0,5,3,13,9,12,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step381089 : Forces 13 101 14 [1,10,7,0,5,3,0,9,12,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309217 : Forces 13 101 13 [1,10,7,0,5,3,0,9,12,0,4,2] [] Required := by
  refine splitGap ?_ step381086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381087⟩, True.intro⟩, True.intro⟩, step381088⟩, True.intro⟩, True.intro⟩, step381089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309218 : Forces 13 101 13 [1,10,7,0,5,3,0,9,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216417 : Forces 13 101 12 [1,10,7,0,5,3,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step309214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309215⟩, True.intro⟩, True.intro⟩, step309216⟩, True.intro⟩, step309217⟩, step309218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139355 : Forces 13 101 11 [1,10,7,0,5,3,0,9,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216417
  decide +kernel

theorem step139356 : Forces 13 101 11 [1,0,7,10,5,3,0,9,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step139357 : Forces 13 101 11 [1,0,7,0,5,3,10,9,0,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x1964c4a0524e25261292911c831a3082),(735,p 0x659252812938d14830e1882),(1030,p 0x32a92940d10830e1882),(735,p 0x25290a1082)] ?_
  decide +kernel

theorem step216418 : Forces 13 101 12 [1,0,7,0,5,3,0,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step216419 : Forces 13 101 12 [1,11,7,0,5,3,0,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step216420 : Forces 13 101 12 [1,0,7,11,5,3,0,9,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step216421 : Forces 13 101 12 [1,0,7,0,5,3,11,9,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step216422 : Forces 13 101 12 [1,0,7,0,5,3,0,9,10,11,4,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d1883122082)] ?_
  decide +kernel

theorem step139358 : Forces 13 101 11 [1,0,7,0,5,3,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step216418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216419⟩, True.intro⟩, step216420⟩, True.intro⟩, True.intro⟩, step216421⟩, True.intro⟩, True.intro⟩, step216422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216423 : Forces 13 101 12 [1,0,7,0,5,3,0,9,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step381090 : Forces 13 101 14 [1,11,7,0,5,3,0,9,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step381091 : Forces 13 101 14 [1,11,7,13,5,3,0,9,0,10,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step381092 : Forces 13 101 14 [1,11,7,0,5,3,13,9,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step439469 : Forces 13 101 16 [1,11,7,0,5,3,0,9,13,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439470 : Forces 13 101 16 [1,11,7,15,5,3,0,9,13,10,4,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step439471 : Forces 13 101 16 [1,11,7,0,5,3,15,9,13,10,4,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step420536 : Forces 13 101 15 [1,11,7,0,5,3,0,9,13,10,4,2] [] Required := by
  refine splitGap ?_ step439469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439470⟩, True.intro⟩, True.intro⟩, step439471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381093 : Forces 13 101 14 [1,11,7,0,5,3,0,9,13,10,4,2] [] Required := by
  refine advance 9 11 ?_ step420536
  decide +kernel

theorem step309219 : Forces 13 101 13 [1,11,7,0,5,3,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step381090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381091⟩, True.intro⟩, True.intro⟩, step381092⟩, True.intro⟩, step381093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216424 : Forces 13 101 12 [1,11,7,0,5,3,0,9,0,10,4,2] [] Required := by
  refine advance 0 2 ?_ step309219
  decide +kernel

theorem step216425 : Forces 13 101 12 [1,0,7,11,5,3,0,9,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step216426 : Forces 13 101 12 [1,0,7,0,5,3,11,9,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step216427 : Forces 13 101 12 [1,0,7,0,5,3,0,9,11,10,4,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d1883122082)] ?_
  decide +kernel

theorem step139359 : Forces 13 101 11 [1,0,7,0,5,3,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step216423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216424⟩, True.intro⟩, step216425⟩, True.intro⟩, True.intro⟩, step216426⟩, True.intro⟩, step216427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79040 : Forces 13 101 10 [1,0,7,0,5,3,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step139354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139355⟩, True.intro⟩, step139356⟩, True.intro⟩, True.intro⟩, step139357⟩, True.intro⟩, step139358⟩, step139359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139360 : Forces 13 101 11 [1,0,7,0,5,3,0,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step309220 : Forces 13 101 13 [1,10,7,0,5,3,0,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step309221 : Forces 13 101 13 [1,10,7,12,5,3,0,0,9,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step381094 : Forces 13 101 14 [1,10,7,0,5,3,12,0,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381095 : Forces 13 101 14 [1,10,7,13,5,3,12,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step420537 : Forces 13 101 15 [1,10,7,0,5,3,12,13,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420538 : Forces 13 101 15 [1,10,7,14,5,3,12,13,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step420539 : Forces 13 101 15 [1,10,7,0,5,3,12,13,9,14,4,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step381096 : Forces 13 101 14 [1,10,7,0,5,3,12,13,9,0,4,2] [] Required := by
  refine splitGap ?_ step420537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381097 : Forces 13 101 14 [1,10,7,0,5,3,12,0,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309222 : Forces 13 101 13 [1,10,7,0,5,3,12,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step381094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381096⟩, True.intro⟩, step381097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381098 : Forces 13 101 14 [1,10,7,0,5,3,0,12,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381099 : Forces 13 101 14 [1,10,7,13,5,3,0,12,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step381100 : Forces 13 101 14 [1,10,7,0,5,3,13,12,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step381101 : Forces 13 101 14 [1,10,7,0,5,3,0,12,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309223 : Forces 13 101 13 [1,10,7,0,5,3,0,12,9,0,4,2] [] Required := by
  refine splitGap ?_ step381098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381099⟩, True.intro⟩, True.intro⟩, step381100⟩, True.intro⟩, True.intro⟩, step381101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309224 : Forces 13 101 13 [1,10,7,0,5,3,0,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216428 : Forces 13 101 12 [1,10,7,0,5,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step309220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309221⟩, True.intro⟩, True.intro⟩, step309222⟩, step309223⟩, True.intro⟩, step309224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139361 : Forces 13 101 11 [1,10,7,0,5,3,0,0,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216428
  decide +kernel

theorem step139362 : Forces 13 101 11 [1,0,7,10,5,3,0,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step216429 : Forces 13 101 12 [1,0,7,0,5,3,10,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step216430 : Forces 13 101 12 [1,11,7,0,5,3,10,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step216431 : Forces 13 101 12 [1,0,7,11,5,3,10,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step216432 : Forces 13 101 12 [1,0,7,0,5,3,10,11,9,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step216433 : Forces 13 101 12 [1,0,7,0,5,3,10,0,9,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830d10830e1882)] ?_
  decide +kernel

theorem step139363 : Forces 13 101 11 [1,0,7,0,5,3,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step216429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216430⟩, True.intro⟩, step216431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216432⟩, True.intro⟩, step216433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216434 : Forces 13 101 12 [1,0,7,0,5,3,0,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step216435 : Forces 13 101 12 [1,11,7,0,5,3,0,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step216436 : Forces 13 101 12 [1,0,7,11,5,3,0,10,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step216437 : Forces 13 101 12 [1,0,7,0,5,3,11,10,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step216438 : Forces 13 101 12 [1,0,7,0,5,3,0,10,9,11,4,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d1883122082)] ?_
  decide +kernel

theorem step139364 : Forces 13 101 11 [1,0,7,0,5,3,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step216434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216435⟩, True.intro⟩, step216436⟩, True.intro⟩, True.intro⟩, step216437⟩, True.intro⟩, True.intro⟩, step216438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139365 : Forces 13 101 11 [1,0,7,0,5,3,0,0,9,10,4,2] [] Required := by
  refine priced 10 [(2,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step79041 : Forces 13 101 10 [1,0,7,0,5,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step139360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139361⟩, True.intro⟩, step139362⟩, True.intro⟩, True.intro⟩, step139363⟩, step139364⟩, True.intro⟩, step139365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139366 : Forces 13 101 11 [1,0,7,0,5,3,0,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step139367 : Forces 13 101 11 [1,10,7,0,5,3,0,0,0,9,4,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c2108)] ?_
  decide +kernel

theorem step139368 : Forces 13 101 11 [1,0,7,10,5,3,0,0,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step139369 : Forces 13 101 11 [1,0,7,0,5,3,10,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step216439 : Forces 13 101 12 [1,0,7,0,5,3,0,10,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step420540 : Forces 13 101 15 [1,11,7,0,5,3,0,10,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step420541 : Forces 13 101 15 [1,11,7,14,5,3,0,10,0,9,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step420542 : Forces 13 101 15 [1,11,7,0,5,3,14,10,0,9,4,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step447254 : Forces 13 101 17 [1,11,7,0,5,3,0,10,14,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447255 : Forces 13 101 17 [1,11,7,16,5,3,0,10,14,9,4,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step447256 : Forces 13 101 17 [1,11,7,0,5,3,16,10,14,9,4,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step439472 : Forces 13 101 16 [1,11,7,0,5,3,0,10,14,9,4,2] [] Required := by
  refine splitGap ?_ step447254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447255⟩, True.intro⟩, True.intro⟩, step447256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420543 : Forces 13 101 15 [1,11,7,0,5,3,0,10,14,9,4,2] [] Required := by
  refine advance 9 12 ?_ step439472
  decide +kernel

theorem step381102 : Forces 13 101 14 [1,11,7,0,5,3,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step420540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420541⟩, True.intro⟩, True.intro⟩, step420542⟩, True.intro⟩, step420543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309225 : Forces 13 101 13 [1,11,7,0,5,3,0,10,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step381102
  decide +kernel

theorem step216440 : Forces 13 101 12 [1,11,7,0,5,3,0,10,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step309225
  decide +kernel

theorem step216441 : Forces 13 101 12 [1,0,7,11,5,3,0,10,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step216442 : Forces 13 101 12 [1,0,7,0,5,3,11,10,0,9,4,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step216443 : Forces 13 101 12 [1,0,7,0,5,3,0,10,11,9,4,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d14830e1882)] ?_
  decide +kernel

theorem step139370 : Forces 13 101 11 [1,0,7,0,5,3,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step216439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216440⟩, True.intro⟩, step216441⟩, True.intro⟩, True.intro⟩, step216442⟩, True.intro⟩, step216443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139371 : Forces 13 101 11 [1,0,7,0,5,3,0,0,10,9,4,2] [] Required := by
  refine priced 10 [(2,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step79042 : Forces 13 101 10 [1,0,7,0,5,3,0,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step139366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139367⟩, True.intro⟩, step139368⟩, True.intro⟩, True.intro⟩, step139369⟩, step139370⟩, step139371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37564 : Forces 13 101 9 [1,0,7,0,5,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step79036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79037⟩, True.intro⟩, step79038⟩, True.intro⟩, True.intro⟩, step79039⟩, step79040⟩, step79041⟩, step79042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16868 : Forces 13 101 8 [1,0,7,0,5,3,0,0,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step37564
  decide +kernel

theorem step16869 : Forces 13 101 8 [1,0,0,7,5,3,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(616,p 0x65965524e612728839079a3082),(142,p 0x65965320e610728739069a3082),(285,p 0x32aa278e730739438a1082),(142,p 0x65521080a1082),(284,p 0x65321080a1082)] ?_
  decide +kernel

theorem step16870 : Forces 13 101 8 [1,0,0,0,5,3,7,0,0,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x65964c41c520c25052279e3882),(1029,p 0x6594c941c420c21051e58e1882),(148,p 0x194d321071638e1882),(441,p 0x194d121071638e1882),(147,p 0x55321081238a1082),(735,p 0x94a438a1082)] ?_
  decide +kernel

end Pure13L101
