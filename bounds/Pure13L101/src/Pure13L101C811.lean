import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31939 : Forces 13 101 9 [1,3,0,6,5,0,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step31940 : Forces 13 101 9 [1,3,8,6,5,0,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step31941 : Forces 13 101 9 [1,3,0,6,5,8,0,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32caa990730839439c834518828c2),(2,p 0x2a9a239ce),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step124080 : Forces 13 101 11 [1,3,0,6,5,0,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124081 : Forces 13 101 11 [1,3,10,6,5,0,8,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step124082 : Forces 13 101 11 [1,3,0,6,5,10,8,0,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step287649 : Forces 13 101 13 [1,3,0,6,5,0,8,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287650 : Forces 13 101 13 [1,3,12,6,5,0,8,10,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step287651 : Forces 13 101 13 [1,3,0,6,5,12,8,10,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step367615 : Forces 13 101 14 [1,3,0,6,5,0,8,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367616 : Forces 13 101 14 [1,3,13,6,5,0,8,10,12,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step367617 : Forces 13 101 14 [1,3,0,6,5,13,8,10,12,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step367618 : Forces 13 101 14 [1,3,0,6,5,0,8,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step287652 : Forces 13 101 13 [1,3,0,6,5,0,8,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step367615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367616⟩, True.intro⟩, True.intro⟩, step367617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367619 : Forces 13 101 14 [1,3,0,6,5,0,8,10,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367620 : Forces 13 101 14 [1,3,13,6,5,0,8,10,0,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step367621 : Forces 13 101 14 [1,3,0,6,5,13,8,10,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step413440 : Forces 13 101 15 [1,3,0,6,5,0,8,10,13,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413441 : Forces 13 101 15 [1,3,14,6,5,0,8,10,13,12,7,2] [] Required := by
  refine collision 2 5 8 10 25 ?_
  decide +kernel

theorem step413442 : Forces 13 101 15 [1,3,0,6,5,14,8,10,13,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step367622 : Forces 13 101 14 [1,3,0,6,5,0,8,10,13,12,7,2] [] Required := by
  refine splitGap ?_ step413440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413441⟩, True.intro⟩, True.intro⟩, step413442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287653 : Forces 13 101 13 [1,3,0,6,5,0,8,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step367619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367620⟩, True.intro⟩, True.intro⟩, step367621⟩, True.intro⟩, True.intro⟩, step367622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198013 : Forces 13 101 12 [1,3,0,6,5,0,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step287649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287650⟩, True.intro⟩, True.intro⟩, step287651⟩, True.intro⟩, True.intro⟩, step287652⟩, step287653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124083 : Forces 13 101 11 [1,3,0,6,5,0,8,10,0,0,7,2] [] Required := by
  refine advance 3 5 ?_ step198013
  decide +kernel

theorem step287654 : Forces 13 101 13 [1,3,0,6,5,0,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287655 : Forces 13 101 13 [1,3,12,6,5,0,8,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step287656 : Forces 13 101 13 [1,3,0,6,5,12,8,0,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step367623 : Forces 13 101 14 [1,3,0,6,5,0,8,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367624 : Forces 13 101 14 [1,3,13,6,5,0,8,12,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step413443 : Forces 13 101 15 [1,3,0,6,5,13,8,12,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413444 : Forces 13 101 15 [1,3,14,6,5,13,8,12,10,0,7,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step413445 : Forces 13 101 15 [1,3,0,6,5,13,8,12,10,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step367625 : Forces 13 101 14 [1,3,0,6,5,13,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step413443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367626 : Forces 13 101 14 [1,3,0,6,5,0,8,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step287657 : Forces 13 101 13 [1,3,0,6,5,0,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step367623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367624⟩, True.intro⟩, True.intro⟩, step367625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367627 : Forces 13 101 14 [1,3,0,6,5,0,8,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367628 : Forces 13 101 14 [1,3,13,6,5,0,8,0,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step367629 : Forces 13 101 14 [1,3,0,6,5,13,8,0,10,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step367630 : Forces 13 101 14 [1,3,0,6,5,0,8,13,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step287658 : Forces 13 101 13 [1,3,0,6,5,0,8,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step367627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367628⟩, True.intro⟩, True.intro⟩, step367629⟩, True.intro⟩, step367630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198014 : Forces 13 101 12 [1,3,0,6,5,0,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step287654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287655⟩, True.intro⟩, True.intro⟩, step287656⟩, True.intro⟩, step287657⟩, True.intro⟩, step287658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124084 : Forces 13 101 11 [1,3,0,6,5,0,8,0,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step198014
  decide +kernel

theorem step287659 : Forces 13 101 13 [1,3,0,6,5,0,8,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287660 : Forces 13 101 13 [1,3,12,6,5,0,8,0,0,10,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step287661 : Forces 13 101 13 [1,3,0,6,5,12,8,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step367631 : Forces 13 101 14 [1,3,0,6,5,0,8,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367632 : Forces 13 101 14 [1,3,13,6,5,0,8,12,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413446 : Forces 13 101 15 [1,3,0,6,5,13,8,12,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413447 : Forces 13 101 15 [1,3,14,6,5,13,8,12,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413448 : Forces 13 101 15 [1,3,0,6,5,13,8,12,14,10,7,2] [] Required := by
  refine collision 5 8 8 12 33 ?_
  decide +kernel

theorem step367633 : Forces 13 101 14 [1,3,0,6,5,13,8,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step413446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413449 : Forces 13 101 15 [1,3,0,6,5,0,8,12,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413450 : Forces 13 101 15 [1,3,14,6,5,0,8,12,13,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413451 : Forces 13 101 15 [1,3,0,6,5,14,8,12,13,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step367634 : Forces 13 101 14 [1,3,0,6,5,0,8,12,13,10,7,2] [] Required := by
  refine splitGap ?_ step413449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413450⟩, True.intro⟩, True.intro⟩, step413451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287662 : Forces 13 101 13 [1,3,0,6,5,0,8,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step367631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367632⟩, True.intro⟩, True.intro⟩, step367633⟩, True.intro⟩, True.intro⟩, step367634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367635 : Forces 13 101 14 [1,3,0,6,5,0,8,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367636 : Forces 13 101 14 [1,3,13,6,5,0,8,0,12,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step367637 : Forces 13 101 14 [1,3,0,6,5,13,8,0,12,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x54941c420c2c518828c2)] ?_
  decide +kernel

theorem step413452 : Forces 13 101 15 [1,3,0,6,5,0,8,13,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413453 : Forces 13 101 15 [1,3,14,6,5,0,8,13,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413454 : Forces 13 101 15 [1,3,0,6,5,14,8,13,12,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step367638 : Forces 13 101 14 [1,3,0,6,5,0,8,13,12,10,7,2] [] Required := by
  refine splitGap ?_ step413452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413453⟩, True.intro⟩, True.intro⟩, step413454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287663 : Forces 13 101 13 [1,3,0,6,5,0,8,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step367635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367636⟩, True.intro⟩, True.intro⟩, step367637⟩, True.intro⟩, step367638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198015 : Forces 13 101 12 [1,3,0,6,5,0,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step287659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287660⟩, True.intro⟩, True.intro⟩, step287661⟩, True.intro⟩, step287662⟩, step287663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124085 : Forces 13 101 11 [1,3,0,6,5,0,8,0,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step198015
  decide +kernel

theorem step67857 : Forces 13 101 10 [1,3,0,6,5,0,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step124080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124081⟩, True.intro⟩, True.intro⟩, step124082⟩, True.intro⟩, step124083⟩, step124084⟩, step124085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31942 : Forces 13 101 9 [1,3,0,6,5,0,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67857
  decide +kernel

theorem step124086 : Forces 13 101 11 [1,3,0,6,5,0,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step124087 : Forces 13 101 11 [1,3,10,6,5,0,0,8,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step124088 : Forces 13 101 11 [1,3,0,6,5,10,0,8,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step287664 : Forces 13 101 13 [1,3,0,6,5,0,10,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287665 : Forces 13 101 13 [1,3,12,6,5,0,10,8,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step367639 : Forces 13 101 14 [1,3,0,6,5,12,10,8,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step367640 : Forces 13 101 14 [1,3,13,6,5,12,10,8,0,0,7,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step413455 : Forces 13 101 15 [1,3,0,6,5,12,10,8,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413456 : Forces 13 101 15 [1,3,14,6,5,12,10,8,13,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413457 : Forces 13 101 15 [1,3,0,6,5,12,10,8,13,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step367641 : Forces 13 101 14 [1,3,0,6,5,12,10,8,13,0,7,2] [] Required := by
  refine splitGap ?_ step413455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367642 : Forces 13 101 14 [1,3,0,6,5,12,10,8,0,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step287666 : Forces 13 101 13 [1,3,0,6,5,12,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step367639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367641⟩, step367642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367643 : Forces 13 101 14 [1,3,0,6,5,0,10,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367644 : Forces 13 101 14 [1,3,13,6,5,0,10,8,12,0,7,2] [] Required := by
  refine priced 9998 [(435,p 0xc98a48a520528e4c83143988),(435,p 0xc98a48a520528e4473143988),(434,p 0x64c52452904473143988)] ?_
  decide +kernel

theorem step367645 : Forces 13 101 14 [1,3,0,6,5,13,10,8,12,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step367646 : Forces 13 101 14 [1,3,0,6,5,0,10,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step287667 : Forces 13 101 13 [1,3,0,6,5,0,10,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step367643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367644⟩, True.intro⟩, True.intro⟩, step367645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367647 : Forces 13 101 14 [1,3,0,6,5,0,10,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367648 : Forces 13 101 14 [1,3,13,6,5,0,10,8,0,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step367649 : Forces 13 101 14 [1,3,0,6,5,13,10,8,0,12,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step367650 : Forces 13 101 14 [1,3,0,6,5,0,10,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step287668 : Forces 13 101 13 [1,3,0,6,5,0,10,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step367647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367648⟩, True.intro⟩, True.intro⟩, step367649⟩, True.intro⟩, True.intro⟩, step367650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198016 : Forces 13 101 12 [1,3,0,6,5,0,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step287664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287665⟩, True.intro⟩, True.intro⟩, step287666⟩, True.intro⟩, True.intro⟩, step287667⟩, step287668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124089 : Forces 13 101 11 [1,3,0,6,5,0,10,8,0,0,7,2] [] Required := by
  refine advance 3 5 ?_ step198016
  decide +kernel

theorem step287669 : Forces 13 101 13 [1,3,0,6,5,0,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step287670 : Forces 13 101 13 [1,3,12,6,5,0,0,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step367651 : Forces 13 101 14 [1,3,0,6,5,12,0,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367652 : Forces 13 101 14 [1,3,13,6,5,12,0,8,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step413458 : Forces 13 101 15 [1,3,0,6,5,12,13,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413459 : Forces 13 101 15 [1,3,14,6,5,12,13,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step413460 : Forces 13 101 15 [1,3,0,6,5,12,13,8,10,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step367653 : Forces 13 101 14 [1,3,0,6,5,12,13,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step413458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367654 : Forces 13 101 14 [1,3,0,6,5,12,0,8,10,13,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step287671 : Forces 13 101 13 [1,3,0,6,5,12,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step367651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367653⟩, True.intro⟩, True.intro⟩, step367654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367655 : Forces 13 101 14 [1,3,0,6,5,0,12,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367656 : Forces 13 101 14 [1,3,13,6,5,0,12,8,10,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c83143988),(666,p 0x3262924473143188)] ?_
  decide +kernel

theorem step367657 : Forces 13 101 14 [1,3,0,6,5,13,12,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step367658 : Forces 13 101 14 [1,3,0,6,5,0,12,8,10,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step287672 : Forces 13 101 13 [1,3,0,6,5,0,12,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step367655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367656⟩, True.intro⟩, True.intro⟩, step367657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367659 : Forces 13 101 14 [1,3,0,6,5,0,0,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step367660 : Forces 13 101 14 [1,3,13,6,5,0,0,8,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step367661 : Forces 13 101 14 [1,3,0,6,5,13,0,8,10,12,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step367662 : Forces 13 101 14 [1,3,0,6,5,0,13,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step287673 : Forces 13 101 13 [1,3,0,6,5,0,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step367659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367660⟩, True.intro⟩, True.intro⟩, step367661⟩, step367662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198017 : Forces 13 101 12 [1,3,0,6,5,0,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step287669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287670⟩, True.intro⟩, True.intro⟩, step287671⟩, step287672⟩, True.intro⟩, True.intro⟩, step287673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124090 : Forces 13 101 11 [1,3,0,6,5,0,0,8,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step198017
  decide +kernel

theorem step287674 : Forces 13 101 13 [1,3,0,6,5,0,0,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step287675 : Forces 13 101 13 [1,3,12,6,5,0,0,8,0,10,7,2] [] Required := by
  refine priced 18 [(1,p 0xc9894134c83143988),(1,p 0xc9294134473143188),(1,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step287676 : Forces 13 101 13 [1,3,0,6,5,12,0,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step367663 : Forces 13 101 14 [1,3,0,6,5,0,12,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367664 : Forces 13 101 14 [1,3,13,6,5,0,12,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413461 : Forces 13 101 15 [1,3,0,6,5,13,12,8,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413462 : Forces 13 101 15 [1,3,14,6,5,13,12,8,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413463 : Forces 13 101 15 [1,3,0,6,5,13,12,8,14,10,7,2] [] Required := by
  refine collision 5 8 8 12 33 ?_
  decide +kernel

theorem step367665 : Forces 13 101 14 [1,3,0,6,5,13,12,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step413461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413464 : Forces 13 101 15 [1,3,0,6,5,0,12,8,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413465 : Forces 13 101 15 [1,3,14,6,5,0,12,8,13,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413466 : Forces 13 101 15 [1,3,0,6,5,14,12,8,13,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step367666 : Forces 13 101 14 [1,3,0,6,5,0,12,8,13,10,7,2] [] Required := by
  refine splitGap ?_ step413464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413465⟩, True.intro⟩, True.intro⟩, step413466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287677 : Forces 13 101 13 [1,3,0,6,5,0,12,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step367663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367664⟩, True.intro⟩, True.intro⟩, step367665⟩, True.intro⟩, True.intro⟩, step367666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367667 : Forces 13 101 14 [1,3,0,6,5,0,0,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step367668 : Forces 13 101 14 [1,3,13,6,5,0,0,8,12,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413467 : Forces 13 101 15 [1,3,0,6,5,13,0,8,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413468 : Forces 13 101 15 [1,3,14,6,5,13,0,8,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413469 : Forces 13 101 15 [1,3,0,6,5,13,14,8,12,10,7,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step367669 : Forces 13 101 14 [1,3,0,6,5,13,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step413467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413470 : Forces 13 101 15 [1,3,0,6,5,0,13,8,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413471 : Forces 13 101 15 [1,3,14,6,5,0,13,8,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413472 : Forces 13 101 15 [1,3,0,6,5,14,13,8,12,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step367670 : Forces 13 101 14 [1,3,0,6,5,0,13,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step413470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413471⟩, True.intro⟩, True.intro⟩, step413472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287678 : Forces 13 101 13 [1,3,0,6,5,0,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step367667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367668⟩, True.intro⟩, True.intro⟩, step367669⟩, step367670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198018 : Forces 13 101 12 [1,3,0,6,5,0,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step287674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287675⟩, True.intro⟩, True.intro⟩, step287676⟩, step287677⟩, True.intro⟩, step287678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124091 : Forces 13 101 11 [1,3,0,6,5,0,0,8,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step198018
  decide +kernel

theorem step67858 : Forces 13 101 10 [1,3,0,6,5,0,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step124086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124087⟩, True.intro⟩, True.intro⟩, step124088⟩, step124089⟩, True.intro⟩, step124090⟩, step124091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31943 : Forces 13 101 9 [1,3,0,6,5,0,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67858
  decide +kernel

theorem step124092 : Forces 13 101 11 [1,3,0,6,5,0,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step124093 : Forces 13 101 11 [1,3,10,6,5,0,0,0,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step287679 : Forces 13 101 13 [1,3,0,6,5,10,0,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step287680 : Forces 13 101 13 [1,3,12,6,5,10,0,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step367671 : Forces 13 101 14 [1,3,0,6,5,10,12,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367672 : Forces 13 101 14 [1,3,13,6,5,10,12,0,8,0,7,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step367673 : Forces 13 101 14 [1,3,0,6,5,10,12,13,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step367674 : Forces 13 101 14 [1,3,0,6,5,10,12,0,8,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step287681 : Forces 13 101 13 [1,3,0,6,5,10,12,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step367671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367673⟩, True.intro⟩, step367674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367675 : Forces 13 101 14 [1,3,0,6,5,10,0,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367676 : Forces 13 101 14 [1,3,13,6,5,10,0,12,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step413473 : Forces 13 101 15 [1,3,0,6,5,10,13,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413474 : Forces 13 101 15 [1,3,14,6,5,10,13,12,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step413475 : Forces 13 101 15 [1,3,0,6,5,10,13,12,8,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step367677 : Forces 13 101 14 [1,3,0,6,5,10,13,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step413473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367678 : Forces 13 101 14 [1,3,0,6,5,10,0,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step287682 : Forces 13 101 13 [1,3,0,6,5,10,0,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step367675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367677⟩, True.intro⟩, True.intro⟩, step367678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287683 : Forces 13 101 13 [1,3,0,6,5,10,0,0,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step198019 : Forces 13 101 12 [1,3,0,6,5,10,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step287679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287681⟩, step287682⟩, True.intro⟩, step287683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124094 : Forces 13 101 11 [1,3,0,6,5,10,0,0,8,0,7,2] [] Required := by
  refine advance 3 5 ?_ step198019
  decide +kernel

theorem step287684 : Forces 13 101 13 [1,3,0,6,5,0,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287685 : Forces 13 101 13 [1,3,12,6,5,0,10,0,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step367679 : Forces 13 101 14 [1,3,0,6,5,12,10,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367680 : Forces 13 101 14 [1,3,13,6,5,12,10,0,8,0,7,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step367681 : Forces 13 101 14 [1,3,0,6,5,12,10,13,8,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step367682 : Forces 13 101 14 [1,3,0,6,5,12,10,0,8,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step287686 : Forces 13 101 13 [1,3,0,6,5,12,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step367679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367681⟩, True.intro⟩, step367682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367683 : Forces 13 101 14 [1,3,0,6,5,0,10,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367684 : Forces 13 101 14 [1,3,13,6,5,0,10,12,8,0,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step413476 : Forces 13 101 15 [1,3,0,6,5,13,10,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413477 : Forces 13 101 15 [1,3,14,6,5,13,10,12,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step413478 : Forces 13 101 15 [1,3,0,6,5,13,10,12,8,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step367685 : Forces 13 101 14 [1,3,0,6,5,13,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step413476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367686 : Forces 13 101 14 [1,3,0,6,5,0,10,12,8,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step287687 : Forces 13 101 13 [1,3,0,6,5,0,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step367683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367684⟩, True.intro⟩, True.intro⟩, step367685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367687 : Forces 13 101 14 [1,3,0,6,5,0,10,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367688 : Forces 13 101 14 [1,3,13,6,5,0,10,0,8,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step367689 : Forces 13 101 14 [1,3,0,6,5,13,10,0,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x54941c420c2c518828c2)] ?_
  decide +kernel

theorem step367690 : Forces 13 101 14 [1,3,0,6,5,0,10,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step287688 : Forces 13 101 13 [1,3,0,6,5,0,10,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step367687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367688⟩, True.intro⟩, True.intro⟩, step367689⟩, True.intro⟩, step367690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198020 : Forces 13 101 12 [1,3,0,6,5,0,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step287684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287685⟩, True.intro⟩, True.intro⟩, step287686⟩, True.intro⟩, step287687⟩, True.intro⟩, step287688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124095 : Forces 13 101 11 [1,3,0,6,5,0,10,0,8,0,7,2] [] Required := by
  refine advance 3 5 ?_ step198020
  decide +kernel

theorem step287689 : Forces 13 101 13 [1,3,0,6,5,0,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step287690 : Forces 13 101 13 [1,3,12,6,5,0,0,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step367691 : Forces 13 101 14 [1,3,0,6,5,12,0,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367692 : Forces 13 101 14 [1,3,13,6,5,12,0,10,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step367693 : Forces 13 101 14 [1,3,0,6,5,12,13,10,8,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step413479 : Forces 13 101 15 [1,3,0,6,5,12,0,10,8,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413480 : Forces 13 101 15 [1,3,14,6,5,12,0,10,8,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step413481 : Forces 13 101 15 [1,3,0,6,5,12,14,10,8,13,7,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step367694 : Forces 13 101 14 [1,3,0,6,5,12,0,10,8,13,7,2] [] Required := by
  refine splitGap ?_ step413479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287691 : Forces 13 101 13 [1,3,0,6,5,12,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step367691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367693⟩, True.intro⟩, True.intro⟩, step367694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367695 : Forces 13 101 14 [1,3,0,6,5,0,12,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367696 : Forces 13 101 14 [1,3,13,6,5,0,12,10,8,0,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step367697 : Forces 13 101 14 [1,3,0,6,5,13,12,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step367698 : Forces 13 101 14 [1,3,0,6,5,0,12,10,8,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step287692 : Forces 13 101 13 [1,3,0,6,5,0,12,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step367695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367696⟩, True.intro⟩, True.intro⟩, step367697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367699 : Forces 13 101 14 [1,3,0,6,5,0,0,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step367700 : Forces 13 101 14 [1,3,13,6,5,0,0,10,8,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step367701 : Forces 13 101 14 [1,3,0,6,5,13,0,10,8,12,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step413482 : Forces 13 101 15 [1,3,0,6,5,0,13,10,8,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413483 : Forces 13 101 15 [1,3,14,6,5,0,13,10,8,12,7,2] [] Required := by
  refine collision 0 5 8 12 29 ?_
  decide +kernel

theorem step413484 : Forces 13 101 15 [1,3,0,6,5,14,13,10,8,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step367702 : Forces 13 101 14 [1,3,0,6,5,0,13,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step413482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413483⟩, True.intro⟩, True.intro⟩, step413484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287693 : Forces 13 101 13 [1,3,0,6,5,0,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step367699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367700⟩, True.intro⟩, True.intro⟩, step367701⟩, step367702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198021 : Forces 13 101 12 [1,3,0,6,5,0,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step287689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287690⟩, True.intro⟩, True.intro⟩, step287691⟩, step287692⟩, True.intro⟩, True.intro⟩, step287693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124096 : Forces 13 101 11 [1,3,0,6,5,0,0,10,8,0,7,2] [] Required := by
  refine advance 3 5 ?_ step198021
  decide +kernel

theorem step124097 : Forces 13 101 11 [1,3,0,6,5,0,0,0,8,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step67859 : Forces 13 101 10 [1,3,0,6,5,0,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step124092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124093⟩, True.intro⟩, True.intro⟩, step124094⟩, step124095⟩, step124096⟩, True.intro⟩, step124097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31944 : Forces 13 101 9 [1,3,0,6,5,0,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67859
  decide +kernel

theorem step124098 : Forces 13 101 11 [1,3,0,6,5,0,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step124099 : Forces 13 101 11 [1,3,10,6,5,0,0,0,0,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x196534c83143988),(1,p 0x194d34473143188),(1,p 0x9a689e318a)] ?_
  decide +kernel

theorem step124100 : Forces 13 101 11 [1,3,0,6,5,10,0,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step287694 : Forces 13 101 13 [1,3,0,6,5,0,10,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287695 : Forces 13 101 13 [1,3,12,6,5,0,10,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step287696 : Forces 13 101 13 [1,3,0,6,5,12,10,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step367703 : Forces 13 101 14 [1,3,0,6,5,0,10,12,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367704 : Forces 13 101 14 [1,3,13,6,5,0,10,12,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413485 : Forces 13 101 15 [1,3,0,6,5,13,10,12,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413486 : Forces 13 101 15 [1,3,14,6,5,13,10,12,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413487 : Forces 13 101 15 [1,3,0,6,5,13,10,12,14,8,7,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step367705 : Forces 13 101 14 [1,3,0,6,5,13,10,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step413485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413488 : Forces 13 101 15 [1,3,0,6,5,0,10,12,13,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413489 : Forces 13 101 15 [1,3,14,6,5,0,10,12,13,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413490 : Forces 13 101 15 [1,3,0,6,5,14,10,12,13,8,7,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step367706 : Forces 13 101 14 [1,3,0,6,5,0,10,12,13,8,7,2] [] Required := by
  refine splitGap ?_ step413488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413489⟩, True.intro⟩, True.intro⟩, step413490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287697 : Forces 13 101 13 [1,3,0,6,5,0,10,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step367703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367704⟩, True.intro⟩, True.intro⟩, step367705⟩, True.intro⟩, True.intro⟩, step367706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367707 : Forces 13 101 14 [1,3,0,6,5,0,10,0,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367708 : Forces 13 101 14 [1,3,13,6,5,0,10,0,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367709 : Forces 13 101 14 [1,3,0,6,5,13,10,0,12,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x54941c420c2c518828c2)] ?_
  decide +kernel

theorem step413491 : Forces 13 101 15 [1,3,0,6,5,0,10,13,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413492 : Forces 13 101 15 [1,3,14,6,5,0,10,13,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413493 : Forces 13 101 15 [1,3,0,6,5,14,10,13,12,8,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step367710 : Forces 13 101 14 [1,3,0,6,5,0,10,13,12,8,7,2] [] Required := by
  refine splitGap ?_ step413491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413492⟩, True.intro⟩, True.intro⟩, step413493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287698 : Forces 13 101 13 [1,3,0,6,5,0,10,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step367707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367708⟩, True.intro⟩, True.intro⟩, step367709⟩, True.intro⟩, step367710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198022 : Forces 13 101 12 [1,3,0,6,5,0,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step287694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287695⟩, True.intro⟩, True.intro⟩, step287696⟩, True.intro⟩, step287697⟩, step287698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124101 : Forces 13 101 11 [1,3,0,6,5,0,10,0,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step198022
  decide +kernel

theorem step287699 : Forces 13 101 13 [1,3,0,6,5,0,0,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step287700 : Forces 13 101 13 [1,3,12,6,5,0,0,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step287701 : Forces 13 101 13 [1,3,0,6,5,12,0,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step367711 : Forces 13 101 14 [1,3,0,6,5,0,12,10,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367712 : Forces 13 101 14 [1,3,13,6,5,0,12,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413494 : Forces 13 101 15 [1,3,0,6,5,13,12,10,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413495 : Forces 13 101 15 [1,3,14,6,5,13,12,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413496 : Forces 13 101 15 [1,3,0,6,5,13,12,10,14,8,7,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step367713 : Forces 13 101 14 [1,3,0,6,5,13,12,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step413494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413497 : Forces 13 101 15 [1,3,0,6,5,0,12,10,13,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413498 : Forces 13 101 15 [1,3,14,6,5,0,12,10,13,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413499 : Forces 13 101 15 [1,3,0,6,5,14,12,10,13,8,7,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step367714 : Forces 13 101 14 [1,3,0,6,5,0,12,10,13,8,7,2] [] Required := by
  refine splitGap ?_ step413497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413498⟩, True.intro⟩, True.intro⟩, step413499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287702 : Forces 13 101 13 [1,3,0,6,5,0,12,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step367711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367712⟩, True.intro⟩, True.intro⟩, step367713⟩, True.intro⟩, True.intro⟩, step367714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367715 : Forces 13 101 14 [1,3,0,6,5,0,0,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step367716 : Forces 13 101 14 [1,3,13,6,5,0,0,10,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413500 : Forces 13 101 15 [1,3,0,6,5,13,0,10,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413501 : Forces 13 101 15 [1,3,14,6,5,13,0,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413502 : Forces 13 101 15 [1,3,0,6,5,13,14,10,12,8,7,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step367717 : Forces 13 101 14 [1,3,0,6,5,13,0,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step413500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413503 : Forces 13 101 15 [1,3,0,6,5,0,13,10,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413504 : Forces 13 101 15 [1,3,14,6,5,0,13,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413505 : Forces 13 101 15 [1,3,0,6,5,14,13,10,12,8,7,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step367718 : Forces 13 101 14 [1,3,0,6,5,0,13,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step413503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413504⟩, True.intro⟩, True.intro⟩, step413505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287703 : Forces 13 101 13 [1,3,0,6,5,0,0,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step367715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367716⟩, True.intro⟩, True.intro⟩, step367717⟩, step367718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198023 : Forces 13 101 12 [1,3,0,6,5,0,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step287699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287700⟩, True.intro⟩, True.intro⟩, step287701⟩, step287702⟩, True.intro⟩, step287703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124102 : Forces 13 101 11 [1,3,0,6,5,0,0,10,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step198023
  decide +kernel

theorem step124103 : Forces 13 101 11 [1,3,0,6,5,0,0,0,10,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step67860 : Forces 13 101 10 [1,3,0,6,5,0,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step124098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124099⟩, True.intro⟩, True.intro⟩, step124100⟩, step124101⟩, step124102⟩, step124103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31945 : Forces 13 101 9 [1,3,0,6,5,0,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step67860
  decide +kernel

theorem step14394 : Forces 13 101 8 [1,3,0,6,5,0,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step31939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31940⟩, True.intro⟩, True.intro⟩, step31941⟩, step31942⟩, step31943⟩, step31944⟩, step31945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14395 : Forces 13 101 8 [1,3,0,0,5,6,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step14396 : Forces 13 101 8 [1,3,7,0,5,6,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step14397 : Forces 13 101 8 [1,3,0,7,5,6,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2cb2a92730839441c834618830c2),(454,p 0xcb2caa990730739439c834518828c2),(1818,p 0xcaa9a239ce)] ?_
  decide +kernel

end Pure13L101
