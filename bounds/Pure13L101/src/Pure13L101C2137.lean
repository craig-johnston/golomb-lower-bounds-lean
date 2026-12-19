import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step99302 : Forces 13 101 10 [2,4,0,7,0,1,0,0,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99303 : Forces 13 101 10 [2,4,9,7,0,1,0,0,0,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step99304 : Forces 13 101 10 [2,4,0,7,9,1,0,0,0,0,5,3] [] Required := by
  refine priced 10000 [(789,p 0x32cb2992730839441c834618828c2),(264,p 0x32ca6890730739439c824418818c2),(263,p 0xca689e39cc)] ?_
  decide +kernel

theorem step252545 : Forces 13 101 12 [2,4,0,7,0,1,9,0,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step252546 : Forces 13 101 12 [2,4,11,7,0,1,9,0,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e21061e3148),(1,p 0x32aa6420e21061e3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step252547 : Forces 13 101 12 [2,4,0,7,11,1,9,0,0,0,5,3] [] Required := by
  refine priced 10004 [(323,p 0x196592907148309414420834618830c2),(645,p 0x6594c941c420c24418820c2),(322,p 0x6574c841c420c24318818c2),(323,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step348584 : Forces 13 101 13 [2,4,0,7,0,1,9,11,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step348585 : Forces 13 101 13 [2,4,12,7,0,1,9,11,0,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step348586 : Forces 13 101 13 [2,4,0,7,12,1,9,11,0,0,5,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step348587 : Forces 13 101 13 [2,4,0,7,0,1,9,11,12,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step348588 : Forces 13 101 13 [2,4,0,7,0,1,9,11,0,12,5,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step252548 : Forces 13 101 12 [2,4,0,7,0,1,9,11,0,0,5,3] [] Required := by
  refine splitGap ?_ step348584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348585⟩, True.intro⟩, step348586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348587⟩, step348588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252549 : Forces 13 101 12 [2,4,0,7,0,1,9,0,11,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step348589 : Forces 13 101 13 [2,4,0,7,0,1,9,0,0,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step348590 : Forces 13 101 13 [2,4,12,7,0,1,9,0,0,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step348591 : Forces 13 101 13 [2,4,0,7,12,1,9,0,0,11,5,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step403606 : Forces 13 101 14 [2,4,0,7,0,1,9,12,0,11,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403607 : Forces 13 101 14 [2,4,13,7,0,1,9,12,0,11,5,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step403608 : Forces 13 101 14 [2,4,0,7,13,1,9,12,0,11,5,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step431937 : Forces 13 101 15 [2,4,0,7,0,1,9,12,13,11,5,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step431938 : Forces 13 101 15 [2,4,14,7,0,1,9,12,13,11,5,3] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step431939 : Forces 13 101 15 [2,4,0,7,14,1,9,12,13,11,5,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step403609 : Forces 13 101 14 [2,4,0,7,0,1,9,12,13,11,5,3] [] Required := by
  refine splitGap ?_ step431937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431938⟩, True.intro⟩, step431939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348592 : Forces 13 101 13 [2,4,0,7,0,1,9,12,0,11,5,3] [] Required := by
  refine splitGap ?_ step403606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403607⟩, True.intro⟩, step403608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348593 : Forces 13 101 13 [2,4,0,7,0,1,9,0,12,11,5,3] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step252550 : Forces 13 101 12 [2,4,0,7,0,1,9,0,0,11,5,3] [] Required := by
  refine splitGap ?_ step348589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348590⟩, True.intro⟩, step348591⟩, True.intro⟩, True.intro⟩, step348592⟩, step348593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165304 : Forces 13 101 11 [2,4,0,7,0,1,9,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step252545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252546⟩, True.intro⟩, step252547⟩, True.intro⟩, True.intro⟩, step252548⟩, step252549⟩, step252550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99305 : Forces 13 101 10 [2,4,0,7,0,1,9,0,0,0,5,3] [] Required := by
  refine advance 5 7 ?_ step165304
  decide +kernel

theorem step165305 : Forces 13 101 11 [2,4,0,7,0,1,0,9,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165306 : Forces 13 101 11 [2,4,10,7,0,1,0,9,0,0,5,3] [] Required := by
  refine priced 10001 [(769,p 0x32b92941120e61e3148),(769,p 0x32b92941120e61a3148),(770,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step165307 : Forces 13 101 11 [2,4,0,7,10,1,0,9,0,0,5,3] [] Required := by
  refine priced 38 [(2,p 0x1964c4a0a94730939441c83c618830c2),(1,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step348594 : Forces 13 101 13 [2,4,0,7,0,1,10,9,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step348595 : Forces 13 101 13 [2,4,12,7,0,1,10,9,0,0,5,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step348596 : Forces 13 101 13 [2,4,0,7,12,1,10,9,0,0,5,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step403610 : Forces 13 101 14 [2,4,0,7,0,1,10,9,12,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step403611 : Forces 13 101 14 [2,4,13,7,0,1,10,9,12,0,5,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step403612 : Forces 13 101 14 [2,4,0,7,13,1,10,9,12,0,5,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step403613 : Forces 13 101 14 [2,4,0,7,0,1,10,9,12,13,5,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step348597 : Forces 13 101 13 [2,4,0,7,0,1,10,9,12,0,5,3] [] Required := by
  refine splitGap ?_ step403610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403611⟩, True.intro⟩, step403612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348598 : Forces 13 101 13 [2,4,0,7,0,1,10,9,0,12,5,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step252551 : Forces 13 101 12 [2,4,0,7,0,1,10,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step348594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348595⟩, True.intro⟩, step348596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348597⟩, step348598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165308 : Forces 13 101 11 [2,4,0,7,0,1,10,9,0,0,5,3] [] Required := by
  refine advance 5 7 ?_ step252551
  decide +kernel

theorem step252552 : Forces 13 101 12 [2,4,0,7,0,1,0,9,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252553 : Forces 13 101 12 [2,4,11,7,0,1,0,9,10,0,5,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step252554 : Forces 13 101 12 [2,4,0,7,11,1,0,9,10,0,5,3] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step403614 : Forces 13 101 14 [2,4,0,7,0,1,11,9,10,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step403615 : Forces 13 101 14 [2,4,13,7,0,1,11,9,10,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step403616 : Forces 13 101 14 [2,4,0,7,13,1,11,9,10,0,5,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step403617 : Forces 13 101 14 [2,4,0,7,0,1,11,9,10,13,5,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step348599 : Forces 13 101 13 [2,4,0,7,0,1,11,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step403614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403615⟩, True.intro⟩, step403616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252555 : Forces 13 101 12 [2,4,0,7,0,1,11,9,10,0,5,3] [] Required := by
  refine advance 5 7 ?_ step348599
  decide +kernel

theorem step252556 : Forces 13 101 12 [2,4,0,7,0,1,0,9,10,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step165309 : Forces 13 101 11 [2,4,0,7,0,1,0,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step252552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252553⟩, True.intro⟩, step252554⟩, True.intro⟩, step252555⟩, True.intro⟩, True.intro⟩, step252556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252557 : Forces 13 101 12 [2,4,0,7,0,1,0,9,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252558 : Forces 13 101 12 [2,4,11,7,0,1,0,9,0,10,5,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step252559 : Forces 13 101 12 [2,4,0,7,11,1,0,9,0,10,5,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step403618 : Forces 13 101 14 [2,4,0,7,0,1,11,9,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403619 : Forces 13 101 14 [2,4,13,7,0,1,11,9,0,10,5,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step403620 : Forces 13 101 14 [2,4,0,7,13,1,11,9,0,10,5,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step431940 : Forces 13 101 15 [2,4,0,7,0,1,11,9,13,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step431941 : Forces 13 101 15 [2,4,14,7,0,1,11,9,13,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step431942 : Forces 13 101 15 [2,4,0,7,14,1,11,9,13,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step403621 : Forces 13 101 14 [2,4,0,7,0,1,11,9,13,10,5,3] [] Required := by
  refine splitGap ?_ step431940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431941⟩, True.intro⟩, step431942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348600 : Forces 13 101 13 [2,4,0,7,0,1,11,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step403618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403619⟩, True.intro⟩, step403620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252560 : Forces 13 101 12 [2,4,0,7,0,1,11,9,0,10,5,3] [] Required := by
  refine advance 5 7 ?_ step348600
  decide +kernel

theorem step348601 : Forces 13 101 13 [2,4,0,7,0,1,0,9,11,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348602 : Forces 13 101 13 [2,4,12,7,0,1,0,9,11,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step348603 : Forces 13 101 13 [2,4,0,7,12,1,0,9,11,10,5,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step348604 : Forces 13 101 13 [2,4,0,7,0,1,12,9,11,10,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step252561 : Forces 13 101 12 [2,4,0,7,0,1,0,9,11,10,5,3] [] Required := by
  refine splitGap ?_ step348601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348602⟩, True.intro⟩, step348603⟩, True.intro⟩, step348604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165310 : Forces 13 101 11 [2,4,0,7,0,1,0,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step252557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252558⟩, True.intro⟩, step252559⟩, True.intro⟩, step252560⟩, True.intro⟩, step252561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99306 : Forces 13 101 10 [2,4,0,7,0,1,0,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step165305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165306⟩, True.intro⟩, step165307⟩, True.intro⟩, step165308⟩, True.intro⟩, step165309⟩, step165310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165311 : Forces 13 101 11 [2,4,0,7,0,1,0,0,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165312 : Forces 13 101 11 [2,4,10,7,0,1,0,0,9,0,5,3] [] Required := by
  refine priced 33 [(1,p 0x1931493299273111ca40c51862883142),(4,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step165313 : Forces 13 101 11 [2,4,0,7,10,1,0,0,9,0,5,3] [] Required := by
  refine priced 9997 [(208,p 0x19314932a94730939441c834618830c2),(625,p 0x19314932992730839439c834618830c2),(834,p 0xa52889e39cc),(1250,p 0x5294)] ?_
  decide +kernel

theorem step165314 : Forces 13 101 11 [2,4,0,7,0,1,10,0,9,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step252562 : Forces 13 101 12 [2,4,0,7,0,1,0,10,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252563 : Forces 13 101 12 [2,4,11,7,0,1,0,10,9,0,5,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step252564 : Forces 13 101 12 [2,4,0,7,11,1,0,10,9,0,5,3] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step403622 : Forces 13 101 14 [2,4,0,7,0,1,11,10,9,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step403623 : Forces 13 101 14 [2,4,13,7,0,1,11,10,9,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step403624 : Forces 13 101 14 [2,4,0,7,13,1,11,10,9,0,5,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step403625 : Forces 13 101 14 [2,4,0,7,0,1,11,10,9,13,5,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step348605 : Forces 13 101 13 [2,4,0,7,0,1,11,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step403622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403623⟩, True.intro⟩, step403624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252565 : Forces 13 101 12 [2,4,0,7,0,1,11,10,9,0,5,3] [] Required := by
  refine advance 5 7 ?_ step348605
  decide +kernel

theorem step252566 : Forces 13 101 12 [2,4,0,7,0,1,0,10,9,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step165315 : Forces 13 101 11 [2,4,0,7,0,1,0,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step252562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252563⟩, True.intro⟩, step252564⟩, True.intro⟩, step252565⟩, True.intro⟩, True.intro⟩, step252566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252567 : Forces 13 101 12 [2,4,0,7,0,1,0,0,9,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252568 : Forces 13 101 12 [2,4,11,7,0,1,0,0,9,10,5,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step252569 : Forces 13 101 12 [2,4,0,7,11,1,0,0,9,10,5,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step252570 : Forces 13 101 12 [2,4,0,7,0,1,11,0,9,10,5,3] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e25061e394824418820c2),(1,p 0x26420e21061e314824418818c2)] ?_
  decide +kernel

theorem step348606 : Forces 13 101 13 [2,4,0,7,0,1,0,11,9,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348607 : Forces 13 101 13 [2,4,12,7,0,1,0,11,9,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step348608 : Forces 13 101 13 [2,4,0,7,12,1,0,11,9,10,5,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step348609 : Forces 13 101 13 [2,4,0,7,0,1,12,11,9,10,5,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step252571 : Forces 13 101 12 [2,4,0,7,0,1,0,11,9,10,5,3] [] Required := by
  refine splitGap ?_ step348606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348607⟩, True.intro⟩, step348608⟩, True.intro⟩, step348609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165316 : Forces 13 101 11 [2,4,0,7,0,1,0,0,9,10,5,3] [] Required := by
  refine splitGap ?_ step252567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252568⟩, True.intro⟩, step252569⟩, True.intro⟩, step252570⟩, step252571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99307 : Forces 13 101 10 [2,4,0,7,0,1,0,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step165311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165312⟩, True.intro⟩, step165313⟩, True.intro⟩, step165314⟩, step165315⟩, True.intro⟩, step165316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165317 : Forces 13 101 11 [2,4,0,7,0,1,0,0,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165318 : Forces 13 101 11 [2,4,10,7,0,1,0,0,0,9,5,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step165319 : Forces 13 101 11 [2,4,0,7,10,1,0,0,0,9,5,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step348610 : Forces 13 101 13 [2,4,0,7,0,1,10,0,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step348611 : Forces 13 101 13 [2,4,12,7,0,1,10,0,0,9,5,3] [] Required := by
  refine priced 20 [(3,p 0xca64a0e21061e3148),(1,p 0xaa2420e21061e3148)] ?_
  decide +kernel

theorem step348612 : Forces 13 101 13 [2,4,0,7,12,1,10,0,0,9,5,3] [] Required := by
  refine priced 5 [(1,p 0x194c841c420c24418818c2)] ?_
  decide +kernel

theorem step403626 : Forces 13 101 14 [2,4,0,7,0,1,10,12,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403627 : Forces 13 101 14 [2,4,13,7,0,1,10,12,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403628 : Forces 13 101 14 [2,4,0,7,13,1,10,12,0,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step403629 : Forces 13 101 14 [2,4,0,7,0,1,10,12,13,9,5,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step348613 : Forces 13 101 13 [2,4,0,7,0,1,10,12,0,9,5,3] [] Required := by
  refine splitGap ?_ step403626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403627⟩, True.intro⟩, step403628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348614 : Forces 13 101 13 [2,4,0,7,0,1,10,0,12,9,5,3] [] Required := by
  refine priced 6 [(1,p 0x2a420e21061e394824418820c2)] ?_
  decide +kernel

theorem step252572 : Forces 13 101 12 [2,4,0,7,0,1,10,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step348610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348611⟩, True.intro⟩, step348612⟩, True.intro⟩, True.intro⟩, step348613⟩, step348614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165320 : Forces 13 101 11 [2,4,0,7,0,1,10,0,0,9,5,3] [] Required := by
  refine advance 5 7 ?_ step252572
  decide +kernel

theorem step252573 : Forces 13 101 12 [2,4,0,7,0,1,0,10,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252574 : Forces 13 101 12 [2,4,11,7,0,1,0,10,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step403630 : Forces 13 101 14 [2,4,0,7,11,1,0,10,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403631 : Forces 13 101 14 [2,4,13,7,11,1,0,10,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403632 : Forces 13 101 14 [2,4,0,7,11,1,13,10,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step444459 : Forces 13 101 16 [2,4,0,7,11,1,0,10,13,9,5,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step444460 : Forces 13 101 16 [2,4,15,7,11,1,0,10,13,9,5,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step444461 : Forces 13 101 16 [2,4,0,7,11,1,15,10,13,9,5,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step431943 : Forces 13 101 15 [2,4,0,7,11,1,0,10,13,9,5,3] [] Required := by
  refine splitGap ?_ step444459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403633 : Forces 13 101 14 [2,4,0,7,11,1,0,10,13,9,5,3] [] Required := by
  refine advance 9 11 ?_ step431943
  decide +kernel

theorem step348615 : Forces 13 101 13 [2,4,0,7,11,1,0,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step403630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403632⟩, True.intro⟩, step403633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252575 : Forces 13 101 12 [2,4,0,7,11,1,0,10,0,9,5,3] [] Required := by
  refine advance 4 6 ?_ step348615
  decide +kernel

theorem step403634 : Forces 13 101 14 [2,4,0,7,0,1,11,10,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403635 : Forces 13 101 14 [2,4,13,7,0,1,11,10,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403636 : Forces 13 101 14 [2,4,0,7,13,1,11,10,0,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step403637 : Forces 13 101 14 [2,4,0,7,0,1,11,10,13,9,5,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step348616 : Forces 13 101 13 [2,4,0,7,0,1,11,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step403634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403635⟩, True.intro⟩, step403636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252576 : Forces 13 101 12 [2,4,0,7,0,1,11,10,0,9,5,3] [] Required := by
  refine advance 5 7 ?_ step348616
  decide +kernel

theorem step348617 : Forces 13 101 13 [2,4,0,7,0,1,0,10,11,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348618 : Forces 13 101 13 [2,4,12,7,0,1,0,10,11,9,5,3] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step348619 : Forces 13 101 13 [2,4,0,7,12,1,0,10,11,9,5,3] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step348620 : Forces 13 101 13 [2,4,0,7,0,1,12,10,11,9,5,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step252577 : Forces 13 101 12 [2,4,0,7,0,1,0,10,11,9,5,3] [] Required := by
  refine splitGap ?_ step348617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348618⟩, True.intro⟩, step348619⟩, True.intro⟩, step348620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165321 : Forces 13 101 11 [2,4,0,7,0,1,0,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step252573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252574⟩, True.intro⟩, step252575⟩, True.intro⟩, step252576⟩, True.intro⟩, step252577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165322 : Forces 13 101 11 [2,4,0,7,0,1,0,0,10,9,5,3] [] Required := by
  refine priced 5 [(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step99308 : Forces 13 101 10 [2,4,0,7,0,1,0,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step165317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165318⟩, True.intro⟩, step165319⟩, True.intro⟩, step165320⟩, step165321⟩, step165322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48690 : Forces 13 101 9 [2,4,0,7,0,1,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step99302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99303⟩, True.intro⟩, step99304⟩, True.intro⟩, step99305⟩, step99306⟩, step99307⟩, step99308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21355 : Forces 13 101 8 [2,4,0,7,0,1,0,0,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48690
  decide +kernel

theorem step21356 : Forces 13 101 8 [2,4,0,0,7,1,0,0,0,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step21357 : Forces 13 101 8 [2,4,0,0,0,1,7,0,0,0,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

end Pure13L101
