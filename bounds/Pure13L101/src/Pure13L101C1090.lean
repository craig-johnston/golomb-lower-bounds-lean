import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34984 : Forces 13 101 9 [1,0,0,3,0,4,0,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step134512 : Forces 13 101 11 [1,8,0,3,0,4,0,0,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134513 : Forces 13 101 11 [1,8,10,3,0,4,0,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step134514 : Forces 13 101 11 [1,8,0,3,10,4,0,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step303362 : Forces 13 101 13 [1,8,0,3,0,4,10,0,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step303363 : Forces 13 101 13 [1,8,12,3,0,4,10,0,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0xca6420e21061a3148),(1,p 0xba2420e21061a3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step303364 : Forces 13 101 13 [1,8,0,3,12,4,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a42101c318818c2),(3334,p 0x264210),(3333,p 0x4210)] ?_
  decide +kernel

theorem step438474 : Forces 13 101 16 [1,8,0,3,0,4,10,12,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step438475 : Forces 13 101 16 [1,8,15,3,0,4,10,12,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step438476 : Forces 13 101 16 [1,8,0,3,15,4,10,12,0,6,5,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step438477 : Forces 13 101 16 [1,8,0,3,0,4,10,12,15,6,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step418203 : Forces 13 101 15 [1,8,0,3,0,4,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step438474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438475⟩, True.intro⟩, step438476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376993 : Forces 13 101 14 [1,8,0,3,0,4,10,12,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step418203
  decide +kernel

theorem step303365 : Forces 13 101 13 [1,8,0,3,0,4,10,12,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step376993
  decide +kernel

theorem step303366 : Forces 13 101 13 [1,8,0,3,0,4,10,0,12,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x2a420e21061e394824418820c2)] ?_
  decide +kernel

theorem step210806 : Forces 13 101 12 [1,8,0,3,0,4,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step303362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303363⟩, True.intro⟩, step303364⟩, True.intro⟩, True.intro⟩, step303365⟩, step303366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134515 : Forces 13 101 11 [1,8,0,3,0,4,10,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step210806
  decide +kernel

theorem step303367 : Forces 13 101 13 [1,8,0,3,0,4,0,10,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303368 : Forces 13 101 13 [1,8,12,3,0,4,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1931282641cc3c62903146),(196,p 0xc98941320e61a3148),(196,p 0xc94941120e61a3148),(1765,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step303369 : Forces 13 101 13 [1,8,0,3,12,4,0,10,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x52523c739820c6)] ?_
  decide +kernel

theorem step418204 : Forces 13 101 15 [1,8,0,3,0,4,12,10,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418205 : Forces 13 101 15 [1,8,14,3,0,4,12,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step438478 : Forces 13 101 16 [1,8,0,3,14,4,12,10,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438479 : Forces 13 101 16 [1,8,15,3,14,4,12,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step438480 : Forces 13 101 16 [1,8,0,3,14,4,12,10,15,6,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step418206 : Forces 13 101 15 [1,8,0,3,14,4,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step438478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438481 : Forces 13 101 16 [1,8,0,3,0,4,12,10,14,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step438482 : Forces 13 101 16 [1,8,15,3,0,4,12,10,14,6,5,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step438483 : Forces 13 101 16 [1,8,0,3,15,4,12,10,14,6,5,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step418207 : Forces 13 101 15 [1,8,0,3,0,4,12,10,14,6,5,2] [] Required := by
  refine splitGap ?_ step438481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438482⟩, True.intro⟩, step438483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376994 : Forces 13 101 14 [1,8,0,3,0,4,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step418204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418205⟩, True.intro⟩, step418206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303370 : Forces 13 101 13 [1,8,0,3,0,4,12,10,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step376994
  decide +kernel

theorem step303371 : Forces 13 101 13 [1,8,0,3,0,4,0,10,12,6,5,2] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step210807 : Forces 13 101 12 [1,8,0,3,0,4,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step303367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303368⟩, True.intro⟩, step303369⟩, True.intro⟩, step303370⟩, True.intro⟩, step303371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134516 : Forces 13 101 11 [1,8,0,3,0,4,0,10,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step210807
  decide +kernel

theorem step134517 : Forces 13 101 11 [1,8,0,3,0,4,0,0,10,6,5,2] [] Required := by
  refine priced 9999 [(508,p 0x65320e61e39482c418820c2),(678,p 0x5d320e61e394824418820c2),(339,p 0x4d11ce61e314824418820c2),(170,p 0x89e39cc34629020c6)] ?_
  decide +kernel

theorem step74658 : Forces 13 101 10 [1,8,0,3,0,4,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step134512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134513⟩, True.intro⟩, step134514⟩, True.intro⟩, step134515⟩, step134516⟩, step134517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34985 : Forces 13 101 9 [1,8,0,3,0,4,0,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step74658
  decide +kernel

theorem step34986 : Forces 13 101 9 [1,0,8,3,0,4,0,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step34987 : Forces 13 101 9 [1,0,0,3,8,4,0,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step74659 : Forces 13 101 10 [1,0,0,3,0,4,8,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step74660 : Forces 13 101 10 [1,9,0,3,0,4,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(526,p 0xcaa4a0e21061e39482c418820c2),(527,p 0xcaa4a0e21061e394824418820c2),(526,p 0xca6420e21061e394824418820c2),(1579,p 0x4210)] ?_
  decide +kernel

theorem step74661 : Forces 13 101 10 [1,0,9,3,0,4,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step74662 : Forces 13 101 10 [1,0,0,3,9,4,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step134518 : Forces 13 101 11 [1,0,0,3,0,4,8,9,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step134519 : Forces 13 101 11 [1,10,0,3,0,4,8,9,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step134520 : Forces 13 101 11 [1,0,10,3,0,4,8,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step134521 : Forces 13 101 11 [1,0,0,3,10,4,8,9,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step134522 : Forces 13 101 11 [1,0,0,3,0,4,8,9,10,6,5,2] [] Required := by
  refine collision 5 8 8 11 21 ?_
  decide +kernel

theorem step74663 : Forces 13 101 10 [1,0,0,3,0,4,8,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step134518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step134519⟩, step134520⟩, True.intro⟩, step134521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74664 : Forces 13 101 10 [1,0,0,3,0,4,8,0,9,6,5,2] [] Required := by
  refine priced 10002 [(385,p 0x5c941c4a0c4472905922082),(192,p 0x4c941c420c3c72904922082),(961,p 0x4c941c420c3c62904922082),(193,p 0x4c841c420c3c629048a1082)] ?_
  decide +kernel

theorem step34988 : Forces 13 101 9 [1,0,0,3,0,4,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step74659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74660⟩, step74661⟩, True.intro⟩, step74662⟩, True.intro⟩, True.intro⟩, step74663⟩, step74664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74665 : Forces 13 101 10 [1,0,0,3,0,4,0,8,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step303372 : Forces 13 101 13 [1,9,0,3,0,4,0,8,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303373 : Forces 13 101 13 [1,9,12,3,0,4,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1931282641cc3c62903146),(196,p 0xc98941320e61a3148),(196,p 0xc94941120e61a3148),(1765,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step418208 : Forces 13 101 15 [1,9,0,3,12,4,0,8,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418209 : Forces 13 101 15 [1,9,14,3,12,4,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step418210 : Forces 13 101 15 [1,9,0,3,12,4,14,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step418211 : Forces 13 101 15 [1,9,0,3,12,4,0,8,14,6,5,2] [] Required := by
  refine priced 7 [(1,p 0x990730739439c82c418820c2)] ?_
  decide +kernel

theorem step376995 : Forces 13 101 14 [1,9,0,3,12,4,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step418208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418210⟩, True.intro⟩, step418211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303374 : Forces 13 101 13 [1,9,0,3,12,4,0,8,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step376995
  decide +kernel

theorem step418212 : Forces 13 101 15 [1,9,0,3,0,4,12,8,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418213 : Forces 13 101 15 [1,9,14,3,0,4,12,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step438484 : Forces 13 101 16 [1,9,0,3,14,4,12,8,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438485 : Forces 13 101 16 [1,9,15,3,14,4,12,8,0,6,5,2] [] Required := by
  refine collision 1 3 5 8 24 ?_
  decide +kernel

theorem step438486 : Forces 13 101 16 [1,9,0,3,14,4,12,8,15,6,5,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step418214 : Forces 13 101 15 [1,9,0,3,14,4,12,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step438484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418215 : Forces 13 101 15 [1,9,0,3,0,4,12,8,14,6,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step376996 : Forces 13 101 14 [1,9,0,3,0,4,12,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step418212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418213⟩, True.intro⟩, step418214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303375 : Forces 13 101 13 [1,9,0,3,0,4,12,8,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step376996
  decide +kernel

theorem step303376 : Forces 13 101 13 [1,9,0,3,0,4,0,8,12,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step210808 : Forces 13 101 12 [1,9,0,3,0,4,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step303372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303373⟩, True.intro⟩, step303374⟩, True.intro⟩, step303375⟩, True.intro⟩, step303376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134523 : Forces 13 101 11 [1,9,0,3,0,4,0,8,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step210808
  decide +kernel

theorem step74666 : Forces 13 101 10 [1,9,0,3,0,4,0,8,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step134523
  decide +kernel

theorem step74667 : Forces 13 101 10 [1,0,9,3,0,4,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0xc96941320e61e394818a3122082),(455,p 0xc94941120e61a314818a3122082),(909,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step74668 : Forces 13 101 10 [1,0,0,3,9,4,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step74669 : Forces 13 101 10 [1,0,0,3,0,4,9,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step74670 : Forces 13 101 10 [1,0,0,3,0,4,0,8,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step34989 : Forces 13 101 9 [1,0,0,3,0,4,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step74665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74666⟩, step74667⟩, True.intro⟩, step74668⟩, True.intro⟩, step74669⟩, True.intro⟩, step74670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34990 : Forces 13 101 9 [1,0,0,3,0,4,0,0,8,6,5,2] [] Required := by
  refine priced 10002 [(952,p 0xba649cc3c72905922082),(477,p 0xaa239cc3c62904922082),(238,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step15579 : Forces 13 101 8 [1,0,0,3,0,4,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step34984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34985⟩, step34986⟩, True.intro⟩, step34987⟩, True.intro⟩, step34988⟩, step34989⟩, step34990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7163 : Forces 13 101 7 [1,0,0,3,0,4,0,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step15579
  decide +kernel

theorem step2870 : Forces 13 101 6 [1,0,0,3,0,0,4,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c9283934472905962882),(1,p 0x32cb299283913c62904922082),(1,p 0x32ca6990838f34529038e1882)] ?_
  decide +kernel

theorem step15580 : Forces 13 101 8 [1,5,0,3,0,0,4,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step15581 : Forces 13 101 8 [1,5,7,3,0,0,4,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

theorem step15582 : Forces 13 101 8 [1,5,0,3,7,0,4,0,0,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0xcb2cae520e44831441882c518828c2),(555,p 0xcb2caa4a0e44731439882c518828c2),(1111,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step34991 : Forces 13 101 9 [1,5,0,3,0,7,4,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step34992 : Forces 13 101 9 [1,5,8,3,0,7,4,0,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step34993 : Forces 13 101 9 [1,5,0,3,8,7,4,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 11 ?_
  decide +kernel

theorem step74671 : Forces 13 101 10 [1,5,0,3,0,7,4,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74672 : Forces 13 101 10 [1,5,9,3,0,7,4,8,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step74673 : Forces 13 101 10 [1,5,0,3,9,7,4,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step74674 : Forces 13 101 10 [1,5,0,3,0,7,4,8,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74675 : Forces 13 101 10 [1,5,0,3,0,7,4,8,0,9,0,2] [] Required := by
  refine priced 10003 [(417,p 0x3262d464a4a0524e25261e394824418820c2),(1250,p 0x19316a2a525025271e394824418820c2),(1250,p 0x62d6)] ?_
  decide +kernel

theorem step74676 : Forces 13 101 10 [1,5,0,3,0,7,4,8,0,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step34994 : Forces 13 101 9 [1,5,0,3,0,7,4,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step74671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74672⟩, True.intro⟩, step74673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74674⟩, step74675⟩, step74676⟩, True.intro⟩
  decide +kernel

theorem step34995 : Forces 13 101 9 [1,5,0,3,0,7,4,0,8,0,0,2] [] Required := by
  refine priced 10003 [(357,p 0x65931492a4a0e25061e394834518828c2),(1072,p 0x65931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step74677 : Forces 13 101 10 [1,5,0,3,0,7,4,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74678 : Forces 13 101 10 [1,5,9,3,0,7,4,0,0,8,0,2] [] Required := by
  refine priced 10002 [(62,p 0x3262d4655290712831120a40e51872883942),(247,p 0x3262d4655290712830f1ca40c51852882942),(740,p 0x64c5a8ca64a0e21061e3148),(926,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step74679 : Forces 13 101 10 [1,5,0,3,9,7,4,0,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d46552907128308414420834518828c2),(1,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step134524 : Forces 13 101 11 [1,5,0,3,0,7,4,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134525 : Forces 13 101 11 [1,5,10,3,0,7,4,9,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step134526 : Forces 13 101 11 [1,5,0,3,10,7,4,9,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step134527 : Forces 13 101 11 [1,5,0,3,0,7,4,9,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134528 : Forces 13 101 11 [1,5,0,3,0,7,4,9,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step74680 : Forces 13 101 10 [1,5,0,3,0,7,4,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step134524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134525⟩, True.intro⟩, step134526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134527⟩, True.intro⟩, step134528⟩, True.intro⟩
  decide +kernel

theorem step74681 : Forces 13 101 10 [1,5,0,3,0,7,4,0,9,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74682 : Forces 13 101 10 [1,5,0,3,0,7,4,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step34996 : Forces 13 101 9 [1,5,0,3,0,7,4,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step74677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74678⟩, True.intro⟩, step74679⟩, True.intro⟩, True.intro⟩, step74680⟩, step74681⟩, True.intro⟩, step74682⟩, True.intro⟩
  decide +kernel

theorem step74683 : Forces 13 101 10 [1,5,0,3,0,7,4,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74684 : Forces 13 101 10 [1,5,9,3,0,7,4,0,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step74685 : Forces 13 101 10 [1,5,0,3,9,7,4,0,0,0,8,2] [] Required := by
  refine priced 10005 [(159,p 0x19655250712830841442083c718838c2),(1270,p 0x6594c941c420c24418820c2),(1111,p 0x2a9a2420e)] ?_
  decide +kernel

theorem step303377 : Forces 13 101 13 [1,5,0,3,0,7,4,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step303378 : Forces 13 101 13 [1,5,12,3,0,7,4,9,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step303379 : Forces 13 101 13 [1,5,0,3,12,7,4,9,0,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x195494a04a4e24418820c2),(3333,p 0x2a4a52)] ?_
  decide +kernel

theorem step418216 : Forces 13 101 15 [1,5,0,3,0,7,4,9,12,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step418217 : Forces 13 101 15 [1,5,14,3,0,7,4,9,12,0,8,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step418218 : Forces 13 101 15 [1,5,0,3,14,7,4,9,12,0,8,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step438487 : Forces 13 101 16 [1,5,0,3,0,7,4,9,12,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step438488 : Forces 13 101 16 [1,5,15,3,0,7,4,9,12,14,8,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step438489 : Forces 13 101 16 [1,5,0,3,15,7,4,9,12,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step418219 : Forces 13 101 15 [1,5,0,3,0,7,4,9,12,14,8,2] [] Required := by
  refine splitGap ?_ step438487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438488⟩, True.intro⟩, step438489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376997 : Forces 13 101 14 [1,5,0,3,0,7,4,9,12,0,8,2] [] Required := by
  refine splitGap ?_ step418216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418217⟩, True.intro⟩, step418218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303380 : Forces 13 101 13 [1,5,0,3,0,7,4,9,12,0,8,2] [] Required := by
  refine advance 6 8 ?_ step376997
  decide +kernel

theorem step303381 : Forces 13 101 13 [1,5,0,3,0,7,4,9,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step210809 : Forces 13 101 12 [1,5,0,3,0,7,4,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step303377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303378⟩, True.intro⟩, step303379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303380⟩, step303381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134529 : Forces 13 101 11 [1,5,0,3,0,7,4,9,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step210809
  decide +kernel

theorem step74686 : Forces 13 101 10 [1,5,0,3,0,7,4,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134529
  decide +kernel

theorem step74687 : Forces 13 101 10 [1,5,0,3,0,7,4,0,9,0,8,2] [] Required := by
  refine priced 10003 [(625,p 0x1931492a4a0e25061e39482c418820c2),(313,p 0x1931492a4a0e25061e394824418820c2),(312,p 0x193149264a0e25061e394824418820c2),(313,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step303382 : Forces 13 101 13 [1,5,0,3,0,7,4,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step303383 : Forces 13 101 13 [1,5,12,3,0,7,4,0,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303384 : Forces 13 101 13 [1,5,0,3,12,7,4,0,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step376998 : Forces 13 101 14 [1,5,0,3,0,7,4,12,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step376999 : Forces 13 101 14 [1,5,13,3,0,7,4,12,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step377000 : Forces 13 101 14 [1,5,0,3,13,7,4,12,0,9,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step418220 : Forces 13 101 15 [1,5,0,3,0,7,4,12,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418221 : Forces 13 101 15 [1,5,14,3,0,7,4,12,13,9,8,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step418222 : Forces 13 101 15 [1,5,0,3,14,7,4,12,13,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step377001 : Forces 13 101 14 [1,5,0,3,0,7,4,12,13,9,8,2] [] Required := by
  refine splitGap ?_ step418220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418221⟩, True.intro⟩, step418222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303385 : Forces 13 101 13 [1,5,0,3,0,7,4,12,0,9,8,2] [] Required := by
  refine splitGap ?_ step376998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376999⟩, True.intro⟩, step377000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303386 : Forces 13 101 13 [1,5,0,3,0,7,4,0,12,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step210810 : Forces 13 101 12 [1,5,0,3,0,7,4,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step303382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303383⟩, True.intro⟩, step303384⟩, True.intro⟩, True.intro⟩, step303385⟩, step303386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134530 : Forces 13 101 11 [1,5,0,3,0,7,4,0,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step210810
  decide +kernel

theorem step74688 : Forces 13 101 10 [1,5,0,3,0,7,4,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134530
  decide +kernel

theorem step34997 : Forces 13 101 9 [1,5,0,3,0,7,4,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step74683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74684⟩, True.intro⟩, step74685⟩, True.intro⟩, True.intro⟩, step74686⟩, step74687⟩, step74688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15583 : Forces 13 101 8 [1,5,0,3,0,7,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step34991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34992⟩, True.intro⟩, step34993⟩, True.intro⟩, True.intro⟩, step34994⟩, step34995⟩, step34996⟩, step34997⟩, True.intro⟩
  decide +kernel

theorem step34998 : Forces 13 101 9 [1,5,0,3,0,0,4,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step34999 : Forces 13 101 9 [1,5,8,3,0,0,4,7,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step35000 : Forces 13 101 9 [1,5,0,3,8,0,4,7,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step74689 : Forces 13 101 10 [1,5,0,3,0,8,4,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74690 : Forces 13 101 10 [1,5,9,3,0,8,4,7,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step74691 : Forces 13 101 10 [1,5,0,3,9,8,4,7,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step74692 : Forces 13 101 10 [1,5,0,3,0,8,4,7,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74693 : Forces 13 101 10 [1,5,0,3,0,8,4,7,0,9,0,2] [] Required := by
  refine priced 10000 [(526,p 0x3262d464a4a0524e25262239482c418820c2),(527,p 0x19316a2a525025271e394824418820c2),(526,p 0x19316a2a525025271e314824418820c2),(1316,p 0x62d6)] ?_
  decide +kernel

theorem step74694 : Forces 13 101 10 [1,5,0,3,0,8,4,7,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step35001 : Forces 13 101 9 [1,5,0,3,0,8,4,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step74689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74690⟩, True.intro⟩, step74691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74692⟩, step74693⟩, step74694⟩, True.intro⟩
  decide +kernel

theorem step35002 : Forces 13 101 9 [1,5,0,3,0,0,4,7,8,0,0,2] [] Required := by
  refine priced 10003 [(201,p 0x659314918a40c51caa649483c618830c2),(482,p 0x659314918a40a51c9a239482c518828c2),(160,p 0x659314914a40a51c99e39482c418820c2),(322,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step74695 : Forces 13 101 10 [1,5,0,3,0,0,4,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74696 : Forces 13 101 10 [1,5,9,3,0,0,4,7,0,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e54f1ca40c51852882942),(2,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step74697 : Forces 13 101 10 [1,5,0,3,9,0,4,7,0,8,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step134531 : Forces 13 101 11 [1,5,0,3,0,9,4,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134532 : Forces 13 101 11 [1,5,10,3,0,9,4,7,0,8,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step134533 : Forces 13 101 11 [1,5,0,3,10,9,4,7,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step134534 : Forces 13 101 11 [1,5,0,3,0,9,4,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134535 : Forces 13 101 11 [1,5,0,3,0,9,4,7,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step74698 : Forces 13 101 10 [1,5,0,3,0,9,4,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step134531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134532⟩, True.intro⟩, step134533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134534⟩, True.intro⟩, step134535⟩, True.intro⟩
  decide +kernel

theorem step74699 : Forces 13 101 10 [1,5,0,3,0,0,4,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step74700 : Forces 13 101 10 [1,5,0,3,0,0,4,7,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step35003 : Forces 13 101 9 [1,5,0,3,0,0,4,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step74695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74696⟩, True.intro⟩, step74697⟩, step74698⟩, True.intro⟩, True.intro⟩, step74699⟩, True.intro⟩, step74700⟩, True.intro⟩
  decide +kernel

theorem step74701 : Forces 13 101 10 [1,5,0,3,0,0,4,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74702 : Forces 13 101 10 [1,5,9,3,0,0,4,7,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step74703 : Forces 13 101 10 [1,5,0,3,9,0,4,7,0,0,8,2] [] Required := by
  refine priced 10004 [(132,p 0x1964c4a0624e4c8314418834518828c2),(394,p 0x1964b4a0524e4c8314418834518828c2),(132,p 0x1964b4a0524e44831439882c518828c2),(395,p 0x1964a4a0524e44831439882c518828c2),(526,p 0x5294)] ?_
  decide +kernel

theorem step303387 : Forces 13 101 13 [1,5,0,3,0,9,4,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step303388 : Forces 13 101 13 [1,5,12,3,0,9,4,7,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step303389 : Forces 13 101 13 [1,5,0,3,12,9,4,7,0,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x195494a04a4e24418820c2),(3333,p 0x2a4a52)] ?_
  decide +kernel

theorem step418223 : Forces 13 101 15 [1,5,0,3,0,9,4,7,12,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step418224 : Forces 13 101 15 [1,5,14,3,0,9,4,7,12,0,8,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step418225 : Forces 13 101 15 [1,5,0,3,14,9,4,7,12,0,8,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step438490 : Forces 13 101 16 [1,5,0,3,0,9,4,7,12,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step438491 : Forces 13 101 16 [1,5,15,3,0,9,4,7,12,14,8,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step438492 : Forces 13 101 16 [1,5,0,3,15,9,4,7,12,14,8,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step418226 : Forces 13 101 15 [1,5,0,3,0,9,4,7,12,14,8,2] [] Required := by
  refine splitGap ?_ step438490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438491⟩, True.intro⟩, step438492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377002 : Forces 13 101 14 [1,5,0,3,0,9,4,7,12,0,8,2] [] Required := by
  refine splitGap ?_ step418223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418224⟩, True.intro⟩, step418225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303390 : Forces 13 101 13 [1,5,0,3,0,9,4,7,12,0,8,2] [] Required := by
  refine advance 5 7 ?_ step377002
  decide +kernel

theorem step303391 : Forces 13 101 13 [1,5,0,3,0,9,4,7,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step210811 : Forces 13 101 12 [1,5,0,3,0,9,4,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step303387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303388⟩, True.intro⟩, step303389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303390⟩, step303391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134536 : Forces 13 101 11 [1,5,0,3,0,9,4,7,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step210811
  decide +kernel

theorem step74704 : Forces 13 101 10 [1,5,0,3,0,9,4,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134536
  decide +kernel

theorem step303392 : Forces 13 101 13 [1,5,0,3,0,0,4,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step303393 : Forces 13 101 13 [1,5,12,3,0,0,4,7,9,0,8,2] [] Required := by
  refine collision 1 4 6 9 20 ?_
  decide +kernel

theorem step303394 : Forces 13 101 13 [1,5,0,3,12,0,4,7,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step303395 : Forces 13 101 13 [1,5,0,3,0,12,4,7,9,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step303396 : Forces 13 101 13 [1,5,0,3,0,0,4,7,9,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step210812 : Forces 13 101 12 [1,5,0,3,0,0,4,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step303392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303393⟩, True.intro⟩, step303394⟩, step303395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134537 : Forces 13 101 11 [1,5,0,3,0,0,4,7,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step210812
  decide +kernel

theorem step74705 : Forces 13 101 10 [1,5,0,3,0,0,4,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134537
  decide +kernel

theorem step303397 : Forces 13 101 13 [1,5,0,3,0,0,4,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303398 : Forces 13 101 13 [1,5,12,3,0,0,4,7,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377003 : Forces 13 101 14 [1,5,0,3,12,0,4,7,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377004 : Forces 13 101 14 [1,5,13,3,12,0,4,7,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step377005 : Forces 13 101 14 [1,5,0,3,12,13,4,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step377006 : Forces 13 101 14 [1,5,0,3,12,0,4,7,13,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step303399 : Forces 13 101 13 [1,5,0,3,12,0,4,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step377003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377004⟩, True.intro⟩, True.intro⟩, step377005⟩, True.intro⟩, True.intro⟩, step377006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377007 : Forces 13 101 14 [1,5,0,3,0,12,4,7,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377008 : Forces 13 101 14 [1,5,13,3,0,12,4,7,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step377009 : Forces 13 101 14 [1,5,0,3,13,12,4,7,0,9,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step377010 : Forces 13 101 14 [1,5,0,3,0,12,4,7,13,9,8,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step303400 : Forces 13 101 13 [1,5,0,3,0,12,4,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step377007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377008⟩, True.intro⟩, step377009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303401 : Forces 13 101 13 [1,5,0,3,0,0,4,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step210813 : Forces 13 101 12 [1,5,0,3,0,0,4,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step303397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303398⟩, True.intro⟩, step303399⟩, step303400⟩, True.intro⟩, True.intro⟩, step303401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134538 : Forces 13 101 11 [1,5,0,3,0,0,4,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step210813
  decide +kernel

theorem step74706 : Forces 13 101 10 [1,5,0,3,0,0,4,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134538
  decide +kernel

theorem step35004 : Forces 13 101 9 [1,5,0,3,0,0,4,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step74701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74702⟩, True.intro⟩, step74703⟩, step74704⟩, True.intro⟩, True.intro⟩, step74705⟩, step74706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15584 : Forces 13 101 8 [1,5,0,3,0,0,4,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step34998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34999⟩, True.intro⟩, step35000⟩, step35001⟩, True.intro⟩, True.intro⟩, step35002⟩, step35003⟩, step35004⟩, True.intro⟩
  decide +kernel

end Pure13L101
