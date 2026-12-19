import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step148819 : Forces 13 101 11 [1,7,0,4,0,6,0,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step148820 : Forces 13 101 11 [1,7,10,4,0,6,0,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step148821 : Forces 13 101 11 [1,7,0,4,10,6,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step226877 : Forces 13 101 12 [1,7,0,4,0,6,10,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step226878 : Forces 13 101 12 [1,7,11,4,0,6,10,0,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x65321071a2948),(1666,p 0x4d121071a2948)] ?_
  decide +kernel

theorem step226879 : Forces 13 101 12 [1,7,0,4,11,6,10,0,0,9,3,2] [] Required := by
  refine priced 10000 [(909,p 0x194c841c420c2c418820c2),(909,p 0x9a2420e24318818c2),(4546,p 0x264210)] ?_
  decide +kernel

theorem step388511 : Forces 13 101 14 [1,7,0,4,0,6,10,11,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388512 : Forces 13 101 14 [1,7,13,4,0,6,10,11,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step441784 : Forces 13 101 16 [1,7,0,4,13,6,10,11,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441785 : Forces 13 101 16 [1,7,15,4,13,6,10,11,0,9,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step441786 : Forces 13 101 16 [1,7,0,4,13,6,10,11,15,9,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step425061 : Forces 13 101 15 [1,7,0,4,13,6,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step441784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388513 : Forces 13 101 14 [1,7,0,4,13,6,10,11,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425061
  decide +kernel

theorem step388514 : Forces 13 101 14 [1,7,0,4,0,6,10,11,13,9,3,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step319991 : Forces 13 101 13 [1,7,0,4,0,6,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step388511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388512⟩, True.intro⟩, step388513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226880 : Forces 13 101 12 [1,7,0,4,0,6,10,11,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319991
  decide +kernel

theorem step388515 : Forces 13 101 14 [1,7,0,4,0,6,10,0,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step388516 : Forces 13 101 14 [1,7,13,4,0,6,10,0,11,9,3,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step388517 : Forces 13 101 14 [1,7,0,4,13,6,10,0,11,9,3,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step388518 : Forces 13 101 14 [1,7,0,4,0,6,10,13,11,9,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step319992 : Forces 13 101 13 [1,7,0,4,0,6,10,0,11,9,3,2] [] Required := by
  refine splitGap ?_ step388515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388516⟩, True.intro⟩, step388517⟩, True.intro⟩, True.intro⟩, step388518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226881 : Forces 13 101 12 [1,7,0,4,0,6,10,0,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319992
  decide +kernel

theorem step148822 : Forces 13 101 11 [1,7,0,4,0,6,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step226877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226878⟩, True.intro⟩, step226879⟩, True.intro⟩, True.intro⟩, step226880⟩, step226881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226882 : Forces 13 101 12 [1,7,0,4,0,6,0,10,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226883 : Forces 13 101 12 [1,7,11,4,0,6,0,10,0,9,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xc92941120e61a3148),(1428,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step388519 : Forces 13 101 14 [1,7,0,4,11,6,0,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step388520 : Forces 13 101 14 [1,7,13,4,11,6,0,10,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step448449 : Forces 13 101 17 [1,7,0,4,11,6,13,10,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448450 : Forces 13 101 17 [1,7,16,4,11,6,13,10,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 23 ?_
  decide +kernel

theorem step448451 : Forces 13 101 17 [1,7,0,4,11,6,13,10,16,9,3,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step441787 : Forces 13 101 16 [1,7,0,4,11,6,13,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step448449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425062 : Forces 13 101 15 [1,7,0,4,11,6,13,10,0,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441787
  decide +kernel

theorem step388521 : Forces 13 101 14 [1,7,0,4,11,6,13,10,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425062
  decide +kernel

theorem step448452 : Forces 13 101 17 [1,7,0,4,11,6,0,10,13,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step448453 : Forces 13 101 17 [1,7,16,4,11,6,0,10,13,9,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step448454 : Forces 13 101 17 [1,7,0,4,11,6,16,10,13,9,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step441788 : Forces 13 101 16 [1,7,0,4,11,6,0,10,13,9,3,2] [] Required := by
  refine splitGap ?_ step448452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425063 : Forces 13 101 15 [1,7,0,4,11,6,0,10,13,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441788
  decide +kernel

theorem step388522 : Forces 13 101 14 [1,7,0,4,11,6,0,10,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425063
  decide +kernel

theorem step319993 : Forces 13 101 13 [1,7,0,4,11,6,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step388519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388521⟩, True.intro⟩, step388522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226884 : Forces 13 101 12 [1,7,0,4,11,6,0,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319993
  decide +kernel

theorem step388523 : Forces 13 101 14 [1,7,0,4,0,6,11,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388524 : Forces 13 101 14 [1,7,13,4,0,6,11,10,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step388525 : Forces 13 101 14 [1,7,0,4,13,6,11,10,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step388526 : Forces 13 101 14 [1,7,0,4,0,6,11,10,13,9,3,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step319994 : Forces 13 101 13 [1,7,0,4,0,6,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step388523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388524⟩, True.intro⟩, step388525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226885 : Forces 13 101 12 [1,7,0,4,0,6,11,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319994
  decide +kernel

theorem step388527 : Forces 13 101 14 [1,7,0,4,0,6,0,10,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step388528 : Forces 13 101 14 [1,7,13,4,0,6,0,10,11,9,3,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step388529 : Forces 13 101 14 [1,7,0,4,13,6,0,10,11,9,3,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step388530 : Forces 13 101 14 [1,7,0,4,0,6,13,10,11,9,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step319995 : Forces 13 101 13 [1,7,0,4,0,6,0,10,11,9,3,2] [] Required := by
  refine splitGap ?_ step388527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388528⟩, True.intro⟩, step388529⟩, True.intro⟩, step388530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226886 : Forces 13 101 12 [1,7,0,4,0,6,0,10,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319995
  decide +kernel

theorem step148823 : Forces 13 101 11 [1,7,0,4,0,6,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step226882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226883⟩, True.intro⟩, step226884⟩, True.intro⟩, step226885⟩, True.intro⟩, step226886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226887 : Forces 13 101 12 [1,7,0,4,0,6,0,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226888 : Forces 13 101 12 [1,7,11,4,0,6,0,0,10,9,3,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step226889 : Forces 13 101 12 [1,7,0,4,11,6,0,0,10,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x99e39cc24318818c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step388531 : Forces 13 101 14 [1,7,0,4,0,6,11,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step388532 : Forces 13 101 14 [1,7,13,4,0,6,11,0,10,9,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step388533 : Forces 13 101 14 [1,7,0,4,13,6,11,0,10,9,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step388534 : Forces 13 101 14 [1,7,0,4,0,6,11,13,10,9,3,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step319996 : Forces 13 101 13 [1,7,0,4,0,6,11,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step388531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388532⟩, True.intro⟩, step388533⟩, True.intro⟩, True.intro⟩, step388534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226890 : Forces 13 101 12 [1,7,0,4,0,6,11,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319996
  decide +kernel

theorem step388535 : Forces 13 101 14 [1,7,0,4,0,6,0,11,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step388536 : Forces 13 101 14 [1,7,13,4,0,6,0,11,10,9,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step388537 : Forces 13 101 14 [1,7,0,4,13,6,0,11,10,9,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step388538 : Forces 13 101 14 [1,7,0,4,0,6,13,11,10,9,3,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step319997 : Forces 13 101 13 [1,7,0,4,0,6,0,11,10,9,3,2] [] Required := by
  refine splitGap ?_ step388535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388536⟩, True.intro⟩, step388537⟩, True.intro⟩, step388538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226891 : Forces 13 101 12 [1,7,0,4,0,6,0,11,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319997
  decide +kernel

theorem step148824 : Forces 13 101 11 [1,7,0,4,0,6,0,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step226887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226888⟩, True.intro⟩, step226889⟩, True.intro⟩, step226890⟩, step226891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87071 : Forces 13 101 10 [1,7,0,4,0,6,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step148819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148820⟩, True.intro⟩, step148821⟩, True.intro⟩, step148822⟩, step148823⟩, step148824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42117 : Forces 13 101 9 [1,0,7,4,0,6,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step42118 : Forces 13 101 9 [1,8,7,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step42119 : Forces 13 101 9 [1,0,7,4,8,6,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step87072 : Forces 13 101 10 [1,0,7,4,0,6,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step87073 : Forces 13 101 10 [1,9,7,4,0,6,8,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step87074 : Forces 13 101 10 [1,0,7,4,9,6,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step148825 : Forces 13 101 11 [1,0,7,4,0,6,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148826 : Forces 13 101 11 [1,10,7,4,0,6,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step148827 : Forces 13 101 11 [1,0,7,4,10,6,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step148828 : Forces 13 101 11 [1,0,7,4,0,6,8,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step319998 : Forces 13 101 13 [1,0,7,4,0,6,8,9,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step319999 : Forces 13 101 13 [1,12,7,4,0,6,8,9,0,10,3,2] [] Required := by
  refine collision 0 2 9 11 13 ?_
  decide +kernel

theorem step320000 : Forces 13 101 13 [1,0,7,4,12,6,8,9,0,10,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step320001 : Forces 13 101 13 [1,0,7,4,0,6,8,9,12,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x1e314814a3122082)] ?_
  decide +kernel

theorem step226892 : Forces 13 101 12 [1,0,7,4,0,6,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step319998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319999⟩, True.intro⟩, True.intro⟩, step320000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148829 : Forces 13 101 11 [1,0,7,4,0,6,8,9,0,10,3,2] [] Required := by
  refine advance 2 4 ?_ step226892
  decide +kernel

theorem step87075 : Forces 13 101 10 [1,0,7,4,0,6,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step148825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148826⟩, True.intro⟩, True.intro⟩, step148827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148828⟩, step148829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87076 : Forces 13 101 10 [1,0,7,4,0,6,8,0,9,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step87077 : Forces 13 101 10 [1,0,7,4,0,6,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step42120 : Forces 13 101 9 [1,0,7,4,0,6,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87073⟩, True.intro⟩, True.intro⟩, step87074⟩, True.intro⟩, True.intro⟩, step87075⟩, step87076⟩, step87077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87078 : Forces 13 101 10 [1,0,7,4,0,6,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step87079 : Forces 13 101 10 [1,9,7,4,0,6,0,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step87080 : Forces 13 101 10 [1,0,7,4,9,6,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step148830 : Forces 13 101 11 [1,0,7,4,0,6,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148831 : Forces 13 101 11 [1,10,7,4,0,6,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step148832 : Forces 13 101 11 [1,0,7,4,10,6,9,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step320002 : Forces 13 101 13 [1,0,7,4,0,6,9,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step320003 : Forces 13 101 13 [1,12,7,4,0,6,9,8,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step320004 : Forces 13 101 13 [1,0,7,4,12,6,9,8,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step320005 : Forces 13 101 13 [1,0,7,4,0,6,9,8,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226893 : Forces 13 101 12 [1,0,7,4,0,6,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step320002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320003⟩, True.intro⟩, True.intro⟩, step320004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148833 : Forces 13 101 11 [1,0,7,4,0,6,9,8,10,0,3,2] [] Required := by
  refine advance 2 4 ?_ step226893
  decide +kernel

theorem step148834 : Forces 13 101 11 [1,0,7,4,0,6,9,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87081 : Forces 13 101 10 [1,0,7,4,0,6,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step148830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148831⟩, True.intro⟩, True.intro⟩, step148832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148833⟩, step148834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148835 : Forces 13 101 11 [1,0,7,4,0,6,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step148836 : Forces 13 101 11 [1,10,7,4,0,6,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step148837 : Forces 13 101 11 [1,0,7,4,10,6,0,8,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step148838 : Forces 13 101 11 [1,0,7,4,0,6,10,8,9,0,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step148839 : Forces 13 101 11 [1,0,7,4,0,6,0,8,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step87082 : Forces 13 101 10 [1,0,7,4,0,6,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step148835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148836⟩, True.intro⟩, True.intro⟩, step148837⟩, True.intro⟩, step148838⟩, True.intro⟩, True.intro⟩, step148839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148840 : Forces 13 101 11 [1,0,7,4,0,6,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step148841 : Forces 13 101 11 [1,10,7,4,0,6,0,8,0,9,3,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step148842 : Forces 13 101 11 [1,0,7,4,10,6,0,8,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step388539 : Forces 13 101 14 [1,0,7,4,0,6,10,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step388540 : Forces 13 101 14 [1,13,7,4,0,6,10,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 12 14 ?_
  decide +kernel

theorem step388541 : Forces 13 101 14 [1,0,7,4,13,6,10,8,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step388542 : Forces 13 101 14 [1,0,7,4,0,6,10,8,13,9,3,2] [] Required := by
  refine priced 10002 [(198,p 0x22414820a31a3082),(39,p 0x1e39481ca3162882),(237,p 0x1e314818a3162882),(40,p 0x1e314818a3122082),(277,p 0x1e314814a3122082),(39,p 0x1a314814a3122082),(296,p 0x1a294814a3122082),(317,p 0xd14a4122082)] ?_
  decide +kernel

theorem step320006 : Forces 13 101 13 [1,0,7,4,0,6,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step388539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step388540⟩, True.intro⟩, True.intro⟩, step388541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226894 : Forces 13 101 12 [1,0,7,4,0,6,10,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step320006
  decide +kernel

theorem step148843 : Forces 13 101 11 [1,0,7,4,0,6,10,8,0,9,3,2] [] Required := by
  refine advance 2 4 ?_ step226894
  decide +kernel

theorem step148844 : Forces 13 101 11 [1,0,7,4,0,6,0,8,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step87083 : Forces 13 101 10 [1,0,7,4,0,6,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step148840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148841⟩, True.intro⟩, True.intro⟩, step148842⟩, True.intro⟩, step148843⟩, True.intro⟩, step148844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42121 : Forces 13 101 9 [1,0,7,4,0,6,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87079⟩, True.intro⟩, True.intro⟩, step87080⟩, True.intro⟩, step87081⟩, True.intro⟩, step87082⟩, step87083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42122 : Forces 13 101 9 [1,0,7,4,0,6,0,0,8,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d320e61a314818a3122082),(1,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step42123 : Forces 13 101 9 [1,0,7,4,0,6,0,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step19092 : Forces 13 101 8 [1,0,7,4,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42118⟩, True.intro⟩, True.intro⟩, step42119⟩, True.intro⟩, step42120⟩, step42121⟩, step42122⟩, step42123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42124 : Forces 13 101 9 [1,0,0,4,7,6,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e61072873905962882),(1,p 0x32ca699073073944922082),(1,p 0x194d344739838e1882)] ?_
  decide +kernel

theorem step42125 : Forces 13 101 9 [1,8,0,4,7,6,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x32cb2992730839441c834618830c2),(834,p 0xca689e39cc),(833,p 0x4a52)] ?_
  decide +kernel

theorem step42126 : Forces 13 101 9 [1,0,8,4,7,6,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step42127 : Forces 13 101 9 [1,0,0,4,7,6,8,0,0,0,3,2] [] Required := by
  refine priced 10001 [(472,p 0x32cb2620e250612828841079a3082),(188,p 0x32caa4a0e25061082884107962882),(221,p 0x65344841c48a1082),(566,p 0x194c842048a1082),(220,p 0x194c842038a1082),(880,p 0x25290a1082)] ?_
  decide +kernel

theorem step42128 : Forces 13 101 9 [1,0,0,4,7,6,0,8,0,0,3,2] [] Required := by
  refine priced 10005 [(108,p 0x32c9894192ce612728939069a3082),(860,p 0x32c98941320e61072883906962882),(107,p 0xcaa4a5044739838a1082),(108,p 0x324a521ce70a1082)] ?_
  decide +kernel

theorem step87084 : Forces 13 101 10 [1,0,0,4,7,6,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step320007 : Forces 13 101 13 [1,9,0,4,7,6,0,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step320008 : Forces 13 101 13 [1,9,12,4,7,6,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step425064 : Forces 13 101 15 [1,9,0,4,7,6,12,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step425065 : Forces 13 101 15 [1,9,14,4,7,6,12,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step425066 : Forces 13 101 15 [1,9,0,4,7,6,12,14,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x64c52462903c618830c2)] ?_
  decide +kernel

theorem step425067 : Forces 13 101 15 [1,9,0,4,7,6,12,0,8,14,3,2] [] Required := by
  refine collision 3 6 9 11 17 ?_
  decide +kernel

theorem step388543 : Forces 13 101 14 [1,9,0,4,7,6,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step425064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425066⟩, True.intro⟩, step425067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320009 : Forces 13 101 13 [1,9,0,4,7,6,12,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step388543
  decide +kernel

theorem step320010 : Forces 13 101 13 [1,9,0,4,7,6,0,12,8,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520992730839441c834618830c2),(454,p 0xc98a48c520990730839439c834518828c2),(1818,p 0xa52839ce)] ?_
  decide +kernel

theorem step320011 : Forces 13 101 13 [1,9,0,4,7,6,0,0,8,12,3,2] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step226895 : Forces 13 101 12 [1,9,0,4,7,6,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step320007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320009⟩, step320010⟩, True.intro⟩, step320011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148845 : Forces 13 101 11 [1,9,0,4,7,6,0,0,8,0,3,2] [] Required := by
  refine advance 3 5 ?_ step226895
  decide +kernel

theorem step87085 : Forces 13 101 10 [1,9,0,4,7,6,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148845
  decide +kernel

theorem step87086 : Forces 13 101 10 [1,0,9,4,7,6,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step87087 : Forces 13 101 10 [1,0,0,4,7,6,9,0,8,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step87088 : Forces 13 101 10 [1,0,0,4,7,6,0,9,8,0,3,2] [] Required := by
  refine collision 3 6 7 9 17 ?_
  decide +kernel

theorem step87089 : Forces 13 101 10 [1,0,0,4,7,6,0,0,8,9,3,2] [] Required := by
  refine collision 3 6 8 10 17 ?_
  decide +kernel

theorem step42129 : Forces 13 101 9 [1,0,0,4,7,6,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87085⟩, step87086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87087⟩, step87088⟩, True.intro⟩, step87089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42130 : Forces 13 101 9 [1,0,0,4,7,6,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step19093 : Forces 13 101 8 [1,0,0,4,7,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42125⟩, step42126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42127⟩, step42128⟩, step42129⟩, step42130⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
