import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step55731 : Forces 13 101 10 [1,5,0,2,0,0,0,0,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step55732 : Forces 13 101 10 [1,5,9,2,0,0,0,0,0,8,3,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step55733 : Forces 13 101 10 [1,5,0,2,9,0,0,0,0,8,3,4] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step107578 : Forces 13 101 11 [1,5,0,2,0,9,0,0,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107579 : Forces 13 101 11 [1,5,10,2,0,9,0,0,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step107580 : Forces 13 101 11 [1,5,0,2,10,9,0,0,0,8,3,4] [] Required := by
  refine priced 9998 [(833,p 0xcae990730839439c834618830c2),(3334,p 0x9a239ce)] ?_
  decide +kernel

theorem step262120 : Forces 13 101 13 [1,5,0,2,0,9,10,0,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step262121 : Forces 13 101 13 [1,5,12,2,0,9,10,0,0,8,3,4] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step262122 : Forces 13 101 13 [1,5,0,2,12,9,10,0,0,8,3,4] [] Required := by
  refine priced 10002 [(1667,p 0xca6420e24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step353064 : Forces 13 101 14 [1,5,0,2,0,9,10,12,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353065 : Forces 13 101 14 [1,5,13,2,0,9,10,12,0,8,3,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353066 : Forces 13 101 14 [1,5,0,2,13,9,10,12,0,8,3,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step405922 : Forces 13 101 15 [1,5,0,2,0,9,10,12,13,8,3,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405923 : Forces 13 101 15 [1,5,14,2,0,9,10,12,13,8,3,4] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step405924 : Forces 13 101 15 [1,5,0,2,14,9,10,12,13,8,3,4] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step353067 : Forces 13 101 14 [1,5,0,2,0,9,10,12,13,8,3,4] [] Required := by
  refine splitGap ?_ step405922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405923⟩, True.intro⟩, step405924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262123 : Forces 13 101 13 [1,5,0,2,0,9,10,12,0,8,3,4] [] Required := by
  refine splitGap ?_ step353064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353065⟩, True.intro⟩, step353066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262124 : Forces 13 101 13 [1,5,0,2,0,9,10,0,12,8,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x1321071a314824418820c2),(1666,p 0x2108162948)] ?_
  decide +kernel

theorem step173882 : Forces 13 101 12 [1,5,0,2,0,9,10,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step262120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262121⟩, True.intro⟩, step262122⟩, True.intro⟩, True.intro⟩, step262123⟩, step262124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107581 : Forces 13 101 11 [1,5,0,2,0,9,10,0,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step173882
  decide +kernel

theorem step262125 : Forces 13 101 13 [1,5,0,2,0,9,0,10,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262126 : Forces 13 101 13 [1,5,12,2,0,9,0,10,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step262127 : Forces 13 101 13 [1,5,0,2,12,9,0,10,0,8,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x1925282239cc24418820c2),(1666,p 0x94a439ce)] ?_
  decide +kernel

theorem step353068 : Forces 13 101 14 [1,5,0,2,0,9,12,10,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353069 : Forces 13 101 14 [1,5,13,2,0,9,12,10,0,8,3,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353070 : Forces 13 101 14 [1,5,0,2,13,9,12,10,0,8,3,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353071 : Forces 13 101 14 [1,5,0,2,0,9,12,10,13,8,3,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step262128 : Forces 13 101 13 [1,5,0,2,0,9,12,10,0,8,3,4] [] Required := by
  refine splitGap ?_ step353068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353069⟩, True.intro⟩, step353070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262129 : Forces 13 101 13 [1,5,0,2,0,9,0,10,12,8,3,4] [] Required := by
  refine priced 6 [(1,p 0x111ce61a314824418820c2)] ?_
  decide +kernel

theorem step173883 : Forces 13 101 12 [1,5,0,2,0,9,0,10,0,8,3,4] [] Required := by
  refine splitGap ?_ step262125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262126⟩, True.intro⟩, step262127⟩, True.intro⟩, step262128⟩, True.intro⟩, step262129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107582 : Forces 13 101 11 [1,5,0,2,0,9,0,10,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step173883
  decide +kernel

theorem step107583 : Forces 13 101 11 [1,5,0,2,0,9,0,0,10,8,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] ?_
  decide +kernel

theorem step55734 : Forces 13 101 10 [1,5,0,2,0,9,0,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step107578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107579⟩, True.intro⟩, step107580⟩, True.intro⟩, step107581⟩, step107582⟩, step107583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107584 : Forces 13 101 11 [1,5,0,2,0,0,9,0,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step107585 : Forces 13 101 11 [1,5,10,2,0,0,9,0,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step107586 : Forces 13 101 11 [1,5,0,2,10,0,9,0,0,8,3,4] [] Required := by
  refine priced 11 [(1,p 0xcae4a0e44731439882c518828c2),(1,p 0x990840631820c6),(2,p 0x4c8420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step262130 : Forces 13 101 13 [1,5,0,2,0,10,9,0,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step262131 : Forces 13 101 13 [1,5,12,2,0,10,9,0,0,8,3,4] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step262132 : Forces 13 101 13 [1,5,0,2,12,10,9,0,0,8,3,4] [] Required := by
  refine priced 10002 [(1667,p 0xca6420e24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step353072 : Forces 13 101 14 [1,5,0,2,0,10,9,12,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353073 : Forces 13 101 14 [1,5,13,2,0,10,9,12,0,8,3,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353074 : Forces 13 101 14 [1,5,0,2,13,10,9,12,0,8,3,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353075 : Forces 13 101 14 [1,5,0,2,0,10,9,12,13,8,3,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step262133 : Forces 13 101 13 [1,5,0,2,0,10,9,12,0,8,3,4] [] Required := by
  refine splitGap ?_ step353072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353073⟩, True.intro⟩, step353074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262134 : Forces 13 101 13 [1,5,0,2,0,10,9,0,12,8,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x1321071a314824418820c2),(1666,p 0x2108162948)] ?_
  decide +kernel

theorem step173884 : Forces 13 101 12 [1,5,0,2,0,10,9,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step262130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262131⟩, True.intro⟩, step262132⟩, True.intro⟩, True.intro⟩, step262133⟩, step262134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107587 : Forces 13 101 11 [1,5,0,2,0,10,9,0,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step173884
  decide +kernel

theorem step262135 : Forces 13 101 13 [1,5,0,2,0,0,9,10,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step262136 : Forces 13 101 13 [1,5,12,2,0,0,9,10,0,8,3,4] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step262137 : Forces 13 101 13 [1,5,0,2,12,0,9,10,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a04a4e44731439882c518828c2),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step353076 : Forces 13 101 14 [1,5,0,2,0,12,9,10,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353077 : Forces 13 101 14 [1,5,13,2,0,12,9,10,0,8,3,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353078 : Forces 13 101 14 [1,5,0,2,13,12,9,10,0,8,3,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353079 : Forces 13 101 14 [1,5,0,2,0,12,9,10,13,8,3,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step262138 : Forces 13 101 13 [1,5,0,2,0,12,9,10,0,8,3,4] [] Required := by
  refine splitGap ?_ step353076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353077⟩, True.intro⟩, step353078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262139 : Forces 13 101 13 [1,5,0,2,0,0,9,10,12,8,3,4] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step173885 : Forces 13 101 12 [1,5,0,2,0,0,9,10,0,8,3,4] [] Required := by
  refine splitGap ?_ step262135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262136⟩, True.intro⟩, step262137⟩, step262138⟩, True.intro⟩, True.intro⟩, step262139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107588 : Forces 13 101 11 [1,5,0,2,0,0,9,10,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step173885
  decide +kernel

theorem step107589 : Forces 13 101 11 [1,5,0,2,0,0,9,0,10,8,3,4] [] Required := by
  refine priced 7 [(1,p 0x5c941c89e39482c418820c2)] ?_
  decide +kernel

theorem step55735 : Forces 13 101 10 [1,5,0,2,0,0,9,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step107584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107585⟩, True.intro⟩, step107586⟩, step107587⟩, True.intro⟩, step107588⟩, step107589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107590 : Forces 13 101 11 [1,5,0,2,0,0,0,9,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step107591 : Forces 13 101 11 [1,5,10,2,0,0,0,9,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step107592 : Forces 13 101 11 [1,5,0,2,10,0,0,9,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0xc96941344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step262140 : Forces 13 101 13 [1,5,0,2,0,10,0,9,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262141 : Forces 13 101 13 [1,5,12,2,0,10,0,9,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step262142 : Forces 13 101 13 [1,5,0,2,12,10,0,9,0,8,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x1925282239cc24418820c2),(1666,p 0x94a439ce)] ?_
  decide +kernel

theorem step353080 : Forces 13 101 14 [1,5,0,2,0,10,12,9,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353081 : Forces 13 101 14 [1,5,13,2,0,10,12,9,0,8,3,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353082 : Forces 13 101 14 [1,5,0,2,13,10,12,9,0,8,3,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353083 : Forces 13 101 14 [1,5,0,2,0,10,12,9,13,8,3,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step262143 : Forces 13 101 13 [1,5,0,2,0,10,12,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step353080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353081⟩, True.intro⟩, step353082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262144 : Forces 13 101 13 [1,5,0,2,0,10,0,9,12,8,3,4] [] Required := by
  refine priced 6 [(1,p 0x111ce61a314824418820c2)] ?_
  decide +kernel

theorem step173886 : Forces 13 101 12 [1,5,0,2,0,10,0,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step262140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262141⟩, True.intro⟩, step262142⟩, True.intro⟩, step262143⟩, True.intro⟩, step262144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107593 : Forces 13 101 11 [1,5,0,2,0,10,0,9,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step173886
  decide +kernel

theorem step262145 : Forces 13 101 13 [1,5,0,2,0,0,10,9,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step262146 : Forces 13 101 13 [1,5,12,2,0,0,10,9,0,8,3,4] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step262147 : Forces 13 101 13 [1,5,0,2,12,0,10,9,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a04a4e44731439882c518828c2),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step353084 : Forces 13 101 14 [1,5,0,2,0,12,10,9,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353085 : Forces 13 101 14 [1,5,13,2,0,12,10,9,0,8,3,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353086 : Forces 13 101 14 [1,5,0,2,13,12,10,9,0,8,3,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353087 : Forces 13 101 14 [1,5,0,2,0,12,10,9,13,8,3,4] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step262148 : Forces 13 101 13 [1,5,0,2,0,12,10,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step353084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353085⟩, True.intro⟩, step353086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262149 : Forces 13 101 13 [1,5,0,2,0,0,10,9,12,8,3,4] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step173887 : Forces 13 101 12 [1,5,0,2,0,0,10,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step262145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262146⟩, True.intro⟩, step262147⟩, step262148⟩, True.intro⟩, True.intro⟩, step262149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107594 : Forces 13 101 11 [1,5,0,2,0,0,10,9,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step173887
  decide +kernel

theorem step107595 : Forces 13 101 11 [1,5,0,2,0,0,0,9,10,8,3,4] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step55736 : Forces 13 101 10 [1,5,0,2,0,0,0,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step107590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107591⟩, True.intro⟩, step107592⟩, step107593⟩, step107594⟩, True.intro⟩, step107595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55737 : Forces 13 101 10 [1,5,0,2,0,0,0,0,9,8,3,4] [] Required := by
  refine priced 7 [(1,p 0xba689e39482c418820c2)] ?_
  decide +kernel

theorem step25171 : Forces 13 101 9 [1,5,0,2,0,0,0,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step55731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55732⟩, True.intro⟩, step55733⟩, step55734⟩, step55735⟩, step55736⟩, step55737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1668 : Forces 13 101 6 [1,0,5,2,0,0,0,0,0,0,3,4] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step1669 : Forces 13 101 6 [1,0,0,2,5,0,0,0,0,0,3,4] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step4641 : Forces 13 101 7 [1,0,0,2,0,5,0,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step4642 : Forces 13 101 7 [1,6,0,2,0,5,0,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4643 : Forces 13 101 7 [1,0,6,2,0,5,0,0,0,0,3,4] [] Required := by
  refine priced 10002 [(1111,p 0x65955320e61e314818a3122082),(556,p 0x6554d120e61a294814a3122082),(1111,p 0x2239ce)] ?_
  decide +kernel

theorem step4644 : Forces 13 101 7 [1,0,0,2,6,5,0,0,0,0,3,4] [] Required := by
  refine priced 10001 [(203,p 0x65965324e610728839079a3082),(564,p 0x65965324e61072873905962882),(204,p 0x6595d320e61072873905962882),(158,p 0x65744f1ce60e728739048a1082),(67,p 0x65344f1ce60e728739048a1082),(158,p 0x194d11ce70a1082)] ?_
  decide +kernel

theorem step4645 : Forces 13 101 7 [1,0,0,2,0,5,6,0,0,0,3,4] [] Required := by
  refine priced 10004 [(182,p 0x65964c41c620c44829079a3082),(91,p 0x65954941c4a0c4472904922082),(454,p 0x6594c941c420c3c72904922082),(273,p 0x6574c941c420c3c72904922082),(455,p 0x6574c941c420c3c62904922082),(272,p 0x529421080a1082)] ?_
  decide +kernel

theorem step25172 : Forces 13 101 9 [1,0,0,2,0,5,0,6,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step107596 : Forces 13 101 11 [1,8,0,2,0,5,0,6,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107597 : Forces 13 101 11 [1,8,10,2,0,5,0,6,0,0,3,4] [] Required := by
  refine priced 20 [(1,p 0x6592d282641cc3462902946),(3,p 0x65525282241cc3462902946)] ?_
  decide +kernel

theorem step107598 : Forces 13 101 11 [1,8,0,2,10,5,0,6,0,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(834,p 0x5c94a439ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step173888 : Forces 13 101 12 [1,8,0,2,0,5,10,6,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173889 : Forces 13 101 12 [1,8,11,2,0,5,10,6,0,0,3,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step173890 : Forces 13 101 12 [1,8,0,2,11,5,10,6,0,0,3,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step173891 : Forces 13 101 12 [1,8,0,2,0,5,10,6,11,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step262150 : Forces 13 101 13 [1,8,0,2,0,5,10,6,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262151 : Forces 13 101 13 [1,8,12,2,0,5,10,6,0,11,3,4] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step262152 : Forces 13 101 13 [1,8,0,2,12,5,10,6,0,11,3,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262153 : Forces 13 101 13 [1,8,0,2,0,5,10,6,12,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step173892 : Forces 13 101 12 [1,8,0,2,0,5,10,6,0,11,3,4] [] Required := by
  refine splitGap ?_ step262150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262151⟩, True.intro⟩, step262152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107599 : Forces 13 101 11 [1,8,0,2,0,5,10,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step173888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173889⟩, True.intro⟩, step173890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173891⟩, step173892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107600 : Forces 13 101 11 [1,8,0,2,0,5,0,6,10,0,3,4] [] Required := by
  refine priced 10001 [(179,p 0x19314918a41524e622414834618830c2),(357,p 0x19314918a41324e61e394834418820c2),(178,p 0x19314914a41324e61e394834418820c2),(357,p 0x19314914a41324e61e39482c418820c2),(179,p 0x19314914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step173893 : Forces 13 101 12 [1,8,0,2,0,5,0,6,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173894 : Forces 13 101 12 [1,8,11,2,0,5,0,6,0,10,3,4] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step173895 : Forces 13 101 12 [1,8,0,2,11,5,0,6,0,10,3,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step173896 : Forces 13 101 12 [1,8,0,2,0,5,11,6,0,10,3,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step173897 : Forces 13 101 12 [1,8,0,2,0,5,0,6,11,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step107601 : Forces 13 101 11 [1,8,0,2,0,5,0,6,0,10,3,4] [] Required := by
  refine splitGap ?_ step173893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173894⟩, True.intro⟩, step173895⟩, True.intro⟩, step173896⟩, True.intro⟩, step173897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55738 : Forces 13 101 10 [1,8,0,2,0,5,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step107596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107597⟩, True.intro⟩, step107598⟩, True.intro⟩, step107599⟩, True.intro⟩, step107600⟩, step107601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25173 : Forces 13 101 9 [1,8,0,2,0,5,0,6,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step55738
  decide +kernel

theorem step25174 : Forces 13 101 9 [1,0,8,2,0,5,0,6,0,0,3,4] [] Required := by
  refine priced 9999 [(163,p 0x32c98941930e626414820a31a3082),(338,p 0x32c98941324e61e314818a3122082),(351,p 0x32b92941320e61a314818a3122082),(689,p 0x32a92941120e61a294814a3122082),(25,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step25175 : Forces 13 101 9 [1,0,0,2,8,5,0,6,0,0,3,4] [] Required := by
  refine priced 61 [(1,p 0x32c98941524e610728839069a3082),(3,p 0x32c98941524e61072883906962882),(1,p 0x32c98941324e61072883906962882),(1,p 0x32c96941120e61072873905962882)] ?_
  decide +kernel

theorem step25176 : Forces 13 101 9 [1,0,0,2,0,5,8,6,0,0,3,4] [] Required := by
  refine priced 10002 [(714,p 0x32c98940a49c4a4c4482906922082),(715,p 0xcaa4a503462904922082)] ?_
  decide +kernel

theorem step25177 : Forces 13 101 9 [1,0,0,2,0,5,0,6,8,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc3c72906922082)] ?_
  decide +kernel

theorem step55739 : Forces 13 101 10 [1,0,0,2,0,5,0,6,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step262154 : Forces 13 101 13 [1,9,0,2,0,5,0,6,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262155 : Forces 13 101 13 [1,9,12,2,0,5,0,6,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step262156 : Forces 13 101 13 [1,9,0,2,12,5,0,6,0,8,3,4] [] Required := by
  refine priced 10000 [(263,p 0x64c4a0a94730939441c834618830c2),(395,p 0x64c4a0992730839441c834618830c2),(263,p 0x64c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step353088 : Forces 13 101 14 [1,9,0,2,0,5,12,6,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353089 : Forces 13 101 14 [1,9,13,2,0,5,12,6,0,8,3,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353090 : Forces 13 101 14 [1,9,0,2,13,5,12,6,0,8,3,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353091 : Forces 13 101 14 [1,9,0,2,0,5,12,6,13,8,3,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step262157 : Forces 13 101 13 [1,9,0,2,0,5,12,6,0,8,3,4] [] Required := by
  refine splitGap ?_ step353088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353089⟩, True.intro⟩, step353090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262158 : Forces 13 101 13 [1,9,0,2,0,5,0,6,12,8,3,4] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step173898 : Forces 13 101 12 [1,9,0,2,0,5,0,6,0,8,3,4] [] Required := by
  refine splitGap ?_ step262154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262155⟩, True.intro⟩, step262156⟩, True.intro⟩, step262157⟩, True.intro⟩, step262158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107602 : Forces 13 101 11 [1,9,0,2,0,5,0,6,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step173898
  decide +kernel

theorem step55740 : Forces 13 101 10 [1,9,0,2,0,5,0,6,0,8,3,4] [] Required := by
  refine advance 0 2 ?_ step107602
  decide +kernel

theorem step55741 : Forces 13 101 10 [1,0,9,2,0,5,0,6,0,8,3,4] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step55742 : Forces 13 101 10 [1,0,0,2,9,5,0,6,0,8,3,4] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step55743 : Forces 13 101 10 [1,0,0,2,0,5,9,6,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step55744 : Forces 13 101 10 [1,0,0,2,0,5,0,6,9,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step25178 : Forces 13 101 9 [1,0,0,2,0,5,0,6,0,8,3,4] [] Required := by
  refine splitGap ?_ step55739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55740⟩, step55741⟩, True.intro⟩, step55742⟩, True.intro⟩, step55743⟩, True.intro⟩, step55744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11392 : Forces 13 101 8 [1,0,0,2,0,5,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step25172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25173⟩, step25174⟩, True.intro⟩, step25175⟩, True.intro⟩, step25176⟩, True.intro⟩, step25177⟩, step25178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4646 : Forces 13 101 7 [1,0,0,2,0,5,0,6,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11392
  decide +kernel

theorem step4647 : Forces 13 101 7 [1,0,0,2,0,5,0,0,6,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step4648 : Forces 13 101 7 [1,0,0,2,0,5,0,0,0,6,3,4] [] Required := by
  refine priced 10002 [(278,p 0x32caa49cc4482906962882),(278,p 0x32ca641cc3c72906922082),(555,p 0x32aa241cc3c72904922082),(278,p 0x2e9a241cc3462904922082),(555,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step1670 : Forces 13 101 6 [1,0,0,2,0,5,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step4641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4642⟩, step4643⟩, True.intro⟩, step4644⟩, True.intro⟩, step4645⟩, step4646⟩, step4647⟩, step4648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4649 : Forces 13 101 7 [1,0,0,2,0,0,5,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step4650 : Forces 13 101 7 [1,6,0,2,0,0,5,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4651 : Forces 13 101 7 [1,0,6,2,0,0,5,0,0,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x6594c941c89e314814a3122082)] ?_
  decide +kernel

theorem step4652 : Forces 13 101 7 [1,0,0,2,6,0,5,0,0,0,3,4] [] Required := by
  refine priced 9998 [(238,p 0x65964c41ca92628931079e3882),(476,p 0x6595ca41c89062873105962882),(238,p 0x65954a41c88e62873105962882),(715,p 0x294a0a1082)] ?_
  decide +kernel

theorem step4653 : Forces 13 101 7 [1,0,0,2,0,6,5,0,0,0,3,4] [] Required := by
  refine priced 10004 [(182,p 0x65964c41c620c44829079a3082),(91,p 0x65954941c4a0c4472904922082),(454,p 0x6594c941c420c3c72904922082),(273,p 0x6574c941c420c3c72904922082),(455,p 0x6574c941c420c3c62904922082),(272,p 0x529421080a1082)] ?_
  decide +kernel

theorem step4654 : Forces 13 101 7 [1,0,0,2,0,0,5,6,0,0,3,4] [] Required := by
  refine priced 10000 [(769,p 0x65931281693934482906962882),(385,p 0x3299294112c52904922082),(192,p 0x5a9418c60a1082),(192,p 0x18c60a1082),(385,p 0xa1082)] ?_
  decide +kernel

theorem step4655 : Forces 13 101 7 [1,0,0,2,0,0,5,0,6,0,3,4] [] Required := by
  refine priced 16 [(1,p 0x64c524b9483933c72905962882),(1,p 0x64c524a9283933c72905922082)] ?_
  decide +kernel

theorem step4656 : Forces 13 101 7 [1,0,0,2,0,0,5,0,0,6,3,4] [] Required := by
  refine priced 9 [(1,p 0x32a9483913c72905922082),(1,p 0x26890838f2c529048a1082)] ?_
  decide +kernel

theorem step1671 : Forces 13 101 6 [1,0,0,2,0,0,5,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step4649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4650⟩, step4651⟩, True.intro⟩, step4652⟩, step4653⟩, True.intro⟩, step4654⟩, step4655⟩, step4656⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
