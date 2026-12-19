import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63237 : Forces 13 101 10 [1,7,0,3,0,5,0,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step63238 : Forces 13 101 10 [1,7,9,3,0,5,0,0,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step63239 : Forces 13 101 10 [1,7,0,3,9,5,0,0,0,0,2,4] [] Required := by
  refine priced 40 [(3,p 0x32cb2992730839441c834618830c2),(1,p 0x195d344739839ca24318818c2),(3,p 0xba689e39cc),(1,p 0xba64210)] ?_
  decide +kernel

theorem step116916 : Forces 13 101 11 [1,7,0,3,0,5,9,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step116917 : Forces 13 101 11 [1,7,10,3,0,5,9,0,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step116918 : Forces 13 101 11 [1,7,0,3,10,5,9,0,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xcb2b928389418420a34518828c2),(1,p 0xba64210)] ?_
  decide +kernel

theorem step186513 : Forces 13 101 12 [1,7,0,3,0,5,9,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186514 : Forces 13 101 12 [1,7,11,3,0,5,9,10,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step186515 : Forces 13 101 12 [1,7,0,3,11,5,9,10,0,0,2,4] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step274985 : Forces 13 101 13 [1,7,0,3,0,5,9,10,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274986 : Forces 13 101 13 [1,7,12,3,0,5,9,10,11,0,2,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step274987 : Forces 13 101 13 [1,7,0,3,12,5,9,10,11,0,2,4] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step274988 : Forces 13 101 13 [1,7,0,3,0,5,9,10,11,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step186516 : Forces 13 101 12 [1,7,0,3,0,5,9,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step274985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274986⟩, True.intro⟩, step274987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274989 : Forces 13 101 13 [1,7,0,3,0,5,9,10,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step274990 : Forces 13 101 13 [1,7,12,3,0,5,9,10,0,11,2,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step274991 : Forces 13 101 13 [1,7,0,3,12,5,9,10,0,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step274992 : Forces 13 101 13 [1,7,0,3,0,5,9,10,12,11,2,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step186517 : Forces 13 101 12 [1,7,0,3,0,5,9,10,0,11,2,4] [] Required := by
  refine splitGap ?_ step274989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274990⟩, True.intro⟩, step274991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116919 : Forces 13 101 11 [1,7,0,3,0,5,9,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step186513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186514⟩, True.intro⟩, step186515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186516⟩, step186517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186518 : Forces 13 101 12 [1,7,0,3,0,5,9,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step186519 : Forces 13 101 12 [1,7,11,3,0,5,9,0,10,0,2,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step186520 : Forces 13 101 12 [1,7,0,3,11,5,9,0,10,0,2,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step274993 : Forces 13 101 13 [1,7,0,3,0,5,9,11,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274994 : Forces 13 101 13 [1,7,12,3,0,5,9,11,10,0,2,4] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step274995 : Forces 13 101 13 [1,7,0,3,12,5,9,11,10,0,2,4] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step274996 : Forces 13 101 13 [1,7,0,3,0,5,9,11,10,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step186521 : Forces 13 101 12 [1,7,0,3,0,5,9,11,10,0,2,4] [] Required := by
  refine splitGap ?_ step274993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274994⟩, True.intro⟩, step274995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186522 : Forces 13 101 12 [1,7,0,3,0,5,9,0,10,11,2,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step116920 : Forces 13 101 11 [1,7,0,3,0,5,9,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step186518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186519⟩, True.intro⟩, step186520⟩, True.intro⟩, True.intro⟩, step186521⟩, True.intro⟩, step186522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186523 : Forces 13 101 12 [1,7,0,3,0,5,9,0,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step186524 : Forces 13 101 12 [1,7,11,3,0,5,9,0,0,10,2,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step186525 : Forces 13 101 12 [1,7,0,3,11,5,9,0,0,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step361014 : Forces 13 101 14 [1,7,0,3,0,5,9,11,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361015 : Forces 13 101 14 [1,7,13,3,0,5,9,11,0,10,2,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step361016 : Forces 13 101 14 [1,7,0,3,13,5,9,11,0,10,2,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step361017 : Forces 13 101 14 [1,7,0,3,0,5,9,11,13,10,2,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step274997 : Forces 13 101 13 [1,7,0,3,0,5,9,11,0,10,2,4] [] Required := by
  refine splitGap ?_ step361014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361015⟩, True.intro⟩, step361016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186526 : Forces 13 101 12 [1,7,0,3,0,5,9,11,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step274997
  decide +kernel

theorem step186527 : Forces 13 101 12 [1,7,0,3,0,5,9,0,11,10,2,4] [] Required := by
  refine priced 10002 [(1111,p 0x2e4a0e21061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step116921 : Forces 13 101 11 [1,7,0,3,0,5,9,0,0,10,2,4] [] Required := by
  refine splitGap ?_ step186523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186524⟩, True.intro⟩, step186525⟩, True.intro⟩, True.intro⟩, step186526⟩, step186527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63240 : Forces 13 101 10 [1,7,0,3,0,5,9,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step116916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116917⟩, True.intro⟩, step116918⟩, True.intro⟩, True.intro⟩, step116919⟩, step116920⟩, step116921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116922 : Forces 13 101 11 [1,7,0,3,0,5,0,9,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116923 : Forces 13 101 11 [1,7,10,3,0,5,0,9,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step116924 : Forces 13 101 11 [1,7,0,3,10,5,0,9,0,0,2,4] [] Required := by
  refine priced 9997 [(208,p 0x1964c4a0b92730939441c834618830c2),(625,p 0x1964c4a0992730839441c834618830c2),(1042,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step186528 : Forces 13 101 12 [1,7,0,3,0,5,10,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186529 : Forces 13 101 12 [1,7,11,3,0,5,10,9,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step186530 : Forces 13 101 12 [1,7,0,3,11,5,10,9,0,0,2,4] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step274998 : Forces 13 101 13 [1,7,0,3,0,5,10,9,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274999 : Forces 13 101 13 [1,7,12,3,0,5,10,9,11,0,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275000 : Forces 13 101 13 [1,7,0,3,12,5,10,9,11,0,2,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step275001 : Forces 13 101 13 [1,7,0,3,0,5,10,9,11,12,2,4] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step186531 : Forces 13 101 12 [1,7,0,3,0,5,10,9,11,0,2,4] [] Required := by
  refine splitGap ?_ step274998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274999⟩, True.intro⟩, step275000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275002 : Forces 13 101 13 [1,7,0,3,0,5,10,9,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step275003 : Forces 13 101 13 [1,7,12,3,0,5,10,9,0,11,2,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step275004 : Forces 13 101 13 [1,7,0,3,12,5,10,9,0,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step275005 : Forces 13 101 13 [1,7,0,3,0,5,10,9,12,11,2,4] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step186532 : Forces 13 101 12 [1,7,0,3,0,5,10,9,0,11,2,4] [] Required := by
  refine splitGap ?_ step275002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275003⟩, True.intro⟩, step275004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116925 : Forces 13 101 11 [1,7,0,3,0,5,10,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step186528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186529⟩, True.intro⟩, step186530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186531⟩, step186532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186533 : Forces 13 101 12 [1,7,0,3,0,5,0,9,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186534 : Forces 13 101 12 [1,7,11,3,0,5,0,9,10,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step186535 : Forces 13 101 12 [1,7,0,3,11,5,0,9,10,0,2,4] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step275006 : Forces 13 101 13 [1,7,0,3,0,5,11,9,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275007 : Forces 13 101 13 [1,7,12,3,0,5,11,9,10,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step275008 : Forces 13 101 13 [1,7,0,3,12,5,11,9,10,0,2,4] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step275009 : Forces 13 101 13 [1,7,0,3,0,5,11,9,10,12,2,4] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step186536 : Forces 13 101 12 [1,7,0,3,0,5,11,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step275006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275007⟩, True.intro⟩, step275008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186537 : Forces 13 101 12 [1,7,0,3,0,5,0,9,10,11,2,4] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step116926 : Forces 13 101 11 [1,7,0,3,0,5,0,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step186533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186534⟩, True.intro⟩, step186535⟩, True.intro⟩, step186536⟩, True.intro⟩, True.intro⟩, step186537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186538 : Forces 13 101 12 [1,7,0,3,0,5,0,9,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186539 : Forces 13 101 12 [1,7,11,3,0,5,0,9,0,10,2,4] [] Required := by
  refine priced 10 [(1,p 0xc9494111ce61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step186540 : Forces 13 101 12 [1,7,0,3,11,5,0,9,0,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step186541 : Forces 13 101 12 [1,7,0,3,0,5,11,9,0,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step186542 : Forces 13 101 12 [1,7,0,3,0,5,0,9,11,10,2,4] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step116927 : Forces 13 101 11 [1,7,0,3,0,5,0,9,0,10,2,4] [] Required := by
  refine splitGap ?_ step186538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186539⟩, True.intro⟩, step186540⟩, True.intro⟩, step186541⟩, True.intro⟩, step186542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63241 : Forces 13 101 10 [1,7,0,3,0,5,0,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step116922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116923⟩, True.intro⟩, step116924⟩, True.intro⟩, step116925⟩, True.intro⟩, step116926⟩, step116927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116928 : Forces 13 101 11 [1,7,0,3,0,5,0,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116929 : Forces 13 101 11 [1,7,10,3,0,5,0,0,9,0,2,4] [] Required := by
  refine priced 4998 [(156,p 0x1931492e992730f1ca40c51862883142),(625,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step116930 : Forces 13 101 11 [1,7,0,3,10,5,0,0,9,0,2,4] [] Required := by
  refine priced 10000 [(143,p 0x19314932992730839441c834618830c2),(286,p 0x19314932992730839441c834518828c2),(142,p 0x19314932992730839439c834518828c2),(572,p 0x1931492a990730739439c82c418820c2),(428,p 0x2d4a2239ce)] ?_
  decide +kernel

theorem step186543 : Forces 13 101 12 [1,7,0,3,0,5,10,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step186544 : Forces 13 101 12 [1,7,11,3,0,5,10,0,9,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c420c3c62902946),(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step186545 : Forces 13 101 12 [1,7,0,3,11,5,10,0,9,0,2,4] [] Required := by
  refine priced 10000 [(263,p 0xc98a49931071683094144a083c618830c2),(263,p 0x3262924c941c420c2c418820c2),(790,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step275010 : Forces 13 101 13 [1,7,0,3,0,5,10,11,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275011 : Forces 13 101 13 [1,7,12,3,0,5,10,11,9,0,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275012 : Forces 13 101 13 [1,7,0,3,12,5,10,11,9,0,2,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step275013 : Forces 13 101 13 [1,7,0,3,0,5,10,11,9,12,2,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step186546 : Forces 13 101 12 [1,7,0,3,0,5,10,11,9,0,2,4] [] Required := by
  refine splitGap ?_ step275010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275011⟩, True.intro⟩, step275012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186547 : Forces 13 101 12 [1,7,0,3,0,5,10,0,9,11,2,4] [] Required := by
  refine priced 10002 [(1111,p 0x2e4a0e21061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step116931 : Forces 13 101 11 [1,7,0,3,0,5,10,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step186543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186544⟩, True.intro⟩, step186545⟩, True.intro⟩, True.intro⟩, step186546⟩, True.intro⟩, step186547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186548 : Forces 13 101 12 [1,7,0,3,0,5,0,10,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186549 : Forces 13 101 12 [1,7,11,3,0,5,0,10,9,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step186550 : Forces 13 101 12 [1,7,0,3,11,5,0,10,9,0,2,4] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step275014 : Forces 13 101 13 [1,7,0,3,0,5,11,10,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275015 : Forces 13 101 13 [1,7,12,3,0,5,11,10,9,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step275016 : Forces 13 101 13 [1,7,0,3,12,5,11,10,9,0,2,4] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step275017 : Forces 13 101 13 [1,7,0,3,0,5,11,10,9,12,2,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step186551 : Forces 13 101 12 [1,7,0,3,0,5,11,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step275014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275015⟩, True.intro⟩, step275016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186552 : Forces 13 101 12 [1,7,0,3,0,5,0,10,9,11,2,4] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step116932 : Forces 13 101 11 [1,7,0,3,0,5,0,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step186548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186549⟩, True.intro⟩, step186550⟩, True.intro⟩, step186551⟩, True.intro⟩, True.intro⟩, step186552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116933 : Forces 13 101 11 [1,7,0,3,0,5,0,0,9,10,2,4] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step63242 : Forces 13 101 10 [1,7,0,3,0,5,0,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step116928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116929⟩, True.intro⟩, step116930⟩, True.intro⟩, step116931⟩, step116932⟩, True.intro⟩, step116933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116934 : Forces 13 101 11 [1,7,0,3,0,5,0,0,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116935 : Forces 13 101 11 [1,7,10,3,0,5,0,0,0,9,2,4] [] Required := by
  refine priced 3 [(1,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step116936 : Forces 13 101 11 [1,7,0,3,10,5,0,0,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step116937 : Forces 13 101 11 [1,7,0,3,0,5,10,0,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step275018 : Forces 13 101 13 [1,7,0,3,0,5,0,10,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275019 : Forces 13 101 13 [1,7,12,3,0,5,0,10,0,9,2,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step275020 : Forces 13 101 13 [1,7,0,3,12,5,0,10,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step361018 : Forces 13 101 14 [1,7,0,3,0,5,12,10,0,9,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361019 : Forces 13 101 14 [1,7,13,3,0,5,12,10,0,9,2,4] [] Required := by
  refine priced 6 [(1,p 0x3252503c62902946)] ?_
  decide +kernel

theorem step409876 : Forces 13 101 15 [1,7,0,3,13,5,12,10,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409877 : Forces 13 101 15 [1,7,14,3,13,5,12,10,0,9,2,4] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step409878 : Forces 13 101 15 [1,7,0,3,13,5,12,10,14,9,2,4] [] Required := by
  refine collision 3 7 7 10 33 ?_
  decide +kernel

theorem step361020 : Forces 13 101 14 [1,7,0,3,13,5,12,10,0,9,2,4] [] Required := by
  refine splitGap ?_ step409876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361021 : Forces 13 101 14 [1,7,0,3,0,5,12,10,13,9,2,4] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step275021 : Forces 13 101 13 [1,7,0,3,0,5,12,10,0,9,2,4] [] Required := by
  refine splitGap ?_ step361018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361019⟩, True.intro⟩, step361020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275022 : Forces 13 101 13 [1,7,0,3,0,5,0,10,12,9,2,4] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step186553 : Forces 13 101 12 [1,7,0,3,0,5,0,10,0,9,2,4] [] Required := by
  refine splitGap ?_ step275018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275019⟩, True.intro⟩, step275020⟩, True.intro⟩, step275021⟩, True.intro⟩, step275022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116938 : Forces 13 101 11 [1,7,0,3,0,5,0,10,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step186553
  decide +kernel

theorem step116939 : Forces 13 101 11 [1,7,0,3,0,5,0,0,10,9,2,4] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x4d11ce61a314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step63243 : Forces 13 101 10 [1,7,0,3,0,5,0,0,0,9,2,4] [] Required := by
  refine splitGap ?_ step116934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116935⟩, True.intro⟩, step116936⟩, True.intro⟩, step116937⟩, step116938⟩, step116939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29690 : Forces 13 101 9 [1,7,0,3,0,5,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63238⟩, True.intro⟩, step63239⟩, True.intro⟩, step63240⟩, step63241⟩, step63242⟩, step63243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13662 : Forces 13 101 8 [1,7,0,3,0,5,0,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step29690
  decide +kernel

theorem step13663 : Forces 13 101 8 [1,0,7,3,0,5,0,0,0,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x6594d320e61e314814a3122082)] ?_
  decide +kernel

theorem step13664 : Forces 13 101 8 [1,0,0,3,7,5,0,0,0,0,2,4] [] Required := by
  refine priced 10002 [(203,p 0x65965324e610728839079a3082),(565,p 0x65965324e61072873905962882),(204,p 0x6595d320e61072873905962882),(68,p 0x32ca678e730739448a1082),(237,p 0x329a278e730739438a1082),(68,p 0x194d13c739838a1082),(45,p 0x65321080a1082)] ?_
  decide +kernel

theorem step29691 : Forces 13 101 9 [1,0,0,3,0,5,7,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step116940 : Forces 13 101 11 [1,8,0,3,0,5,7,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step116941 : Forces 13 101 11 [1,8,10,3,0,5,7,0,0,0,2,4] [] Required := by
  refine priced 10002 [(312,p 0x6594c941c4a0c3c72903146),(626,p 0x32ca64a0e21061e3148),(312,p 0x32ba64a0e21061e3148),(938,p 0x194d321071a2948),(625,p 0x264210)] ?_
  decide +kernel

theorem step116942 : Forces 13 101 11 [1,8,0,3,10,5,7,0,0,0,2,4] [] Required := by
  refine priced 9995 [(123,p 0x1965931071683094144a083c718838c2),(618,p 0xcb29928388418420a24418820c2),(123,p 0x6594c941c420c24418820c2),(617,p 0x6574c941c420c24418820c2),(371,p 0xba64210)] ?_
  decide +kernel

theorem step186554 : Forces 13 101 12 [1,8,0,3,0,5,7,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186555 : Forces 13 101 12 [1,8,11,3,0,5,7,10,0,0,2,4] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step186556 : Forces 13 101 12 [1,8,0,3,11,5,7,10,0,0,2,4] [] Required := by
  refine priced 10002 [(556,p 0x32c92940949c4a4c24418820c2),(1111,p 0x195c94a04a4e24418820c2),(555,p 0x2e4a52)] ?_
  decide +kernel

theorem step186557 : Forces 13 101 12 [1,8,0,3,0,5,7,10,11,0,2,4] [] Required := by
  refine priced 9998 [(385,p 0x3262922d482239482c418820c2),(384,p 0x1931491e39482c418820c2),(385,p 0x1931491e394824418820c2),(384,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step186558 : Forces 13 101 12 [1,8,0,3,0,5,7,10,0,11,2,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step116943 : Forces 13 101 11 [1,8,0,3,0,5,7,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step186554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186555⟩, True.intro⟩, step186556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186557⟩, step186558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116944 : Forces 13 101 11 [1,8,0,3,0,5,7,0,10,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step116945 : Forces 13 101 11 [1,8,0,3,0,5,7,0,0,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63244 : Forces 13 101 10 [1,8,0,3,0,5,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step116940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116941⟩, True.intro⟩, step116942⟩, True.intro⟩, True.intro⟩, step116943⟩, step116944⟩, step116945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29692 : Forces 13 101 9 [1,8,0,3,0,5,7,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63244
  decide +kernel

theorem step29693 : Forces 13 101 9 [1,0,8,3,0,5,7,0,0,0,2,4] [] Required := by
  refine priced 10001 [(40,p 0x32cb2620e310626414820a31e3882),(181,p 0x32cb2620e2d0622414820a31a3082),(60,p 0x32ca64a0e21061e394818a3122082),(904,p 0x19653250710830f18a4122082),(60,p 0x195d3250710830f18a4122082),(261,p 0x194d3210710830d18a4122082)] ?_
  decide +kernel

theorem step29694 : Forces 13 101 9 [1,0,0,3,8,5,7,0,0,0,2,4] [] Required := by
  refine priced 9999 [(86,p 0x32cb2620e31061882894108a24082),(29,p 0x32cb2620e31061282894108a24082),(86,p 0x19659310718830941479e3882),(891,p 0xcb299283884184922082),(431,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step63245 : Forces 13 101 10 [1,0,0,3,0,5,7,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step186559 : Forces 13 101 12 [1,9,0,3,0,5,7,8,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186560 : Forces 13 101 12 [1,9,11,3,0,5,7,8,0,0,2,4] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step186561 : Forces 13 101 12 [1,9,0,3,11,5,7,8,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step186562 : Forces 13 101 12 [1,9,0,3,0,5,7,8,11,0,2,4] [] Required := by
  refine priced 9998 [(385,p 0x3262922d482239482c418820c2),(384,p 0x1931491e39482c418820c2),(385,p 0x1931491e394824418820c2),(384,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step409879 : Forces 13 101 15 [1,9,0,3,0,5,7,8,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409880 : Forces 13 101 15 [1,9,14,3,0,5,7,8,0,11,2,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step409881 : Forces 13 101 15 [1,9,0,3,14,5,7,8,0,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step409882 : Forces 13 101 15 [1,9,0,3,0,5,7,8,14,11,2,4] [] Required := by
  refine priced 10002 [(833,p 0x1e394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step361022 : Forces 13 101 14 [1,9,0,3,0,5,7,8,0,11,2,4] [] Required := by
  refine splitGap ?_ step409879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409880⟩, True.intro⟩, step409881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275023 : Forces 13 101 13 [1,9,0,3,0,5,7,8,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361022
  decide +kernel

theorem step186563 : Forces 13 101 12 [1,9,0,3,0,5,7,8,0,11,2,4] [] Required := by
  refine advance 5 7 ?_ step275023
  decide +kernel

theorem step116946 : Forces 13 101 11 [1,9,0,3,0,5,7,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step186559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186560⟩, True.intro⟩, step186561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186562⟩, step186563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63246 : Forces 13 101 10 [1,9,0,3,0,5,7,8,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116946
  decide +kernel

theorem step63247 : Forces 13 101 10 [1,0,9,3,0,5,7,8,0,0,2,4] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step63248 : Forces 13 101 10 [1,0,0,3,9,5,7,8,0,0,2,4] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step63249 : Forces 13 101 10 [1,0,0,3,0,5,7,8,9,0,2,4] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step63250 : Forces 13 101 10 [1,0,0,3,0,5,7,8,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step29695 : Forces 13 101 9 [1,0,0,3,0,5,7,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63246⟩, step63247⟩, True.intro⟩, step63248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63249⟩, step63250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29696 : Forces 13 101 9 [1,0,0,3,0,5,7,0,8,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0x3262925c941c4a0c4472906922082),(294,p 0x3262925c941c4a0c4472905922082),(294,p 0x3262924c941c4a0c3c72905922082),(589,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step29697 : Forces 13 101 9 [1,0,0,3,0,5,7,0,0,8,2,4] [] Required := by
  refine priced 9998 [(128,p 0x1964c41c5a0c44829079a3082),(1154,p 0x1954941c420c3c72905922082),(128,p 0x44841c48a1082),(769,p 0x21080a1082)] ?_
  decide +kernel

theorem step13665 : Forces 13 101 8 [1,0,0,3,0,5,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29692⟩, step29693⟩, True.intro⟩, step29694⟩, True.intro⟩, True.intro⟩, step29695⟩, step29696⟩, step29697⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
