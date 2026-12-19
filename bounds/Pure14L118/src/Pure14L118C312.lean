import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29693 : Forces 14 118 11 [1,3,0,0,0,9,0,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step29694 : Forces 14 118 11 [1,3,10,0,0,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step54898 : Forces 14 118 12 [1,3,0,10,0,9,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54899 : Forces 14 118 12 [1,3,11,10,0,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94909 : Forces 14 118 13 [1,3,0,10,11,9,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94910 : Forces 14 118 13 [1,3,12,10,11,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step94911 : Forces 14 118 13 [1,3,0,10,11,9,12,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step163440 : Forces 14 118 15 [1,3,0,10,11,9,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163441 : Forces 14 118 15 [1,3,14,10,11,9,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181414 : Forces 14 118 17 [1,3,0,10,11,9,14,5,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181415 : Forces 14 118 17 [1,3,16,10,11,9,14,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181416 : Forces 14 118 17 [1,3,0,10,11,9,14,5,12,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174796 : Forces 14 118 16 [1,3,0,10,11,9,14,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step181414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163442 : Forces 14 118 15 [1,3,0,10,11,9,14,5,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174796
  decide +kernel

theorem step163443 : Forces 14 118 15 [1,3,0,10,11,9,0,5,12,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step137317 : Forces 14 118 14 [1,3,0,10,11,9,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step163440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163442⟩, True.intro⟩, True.intro⟩, step163443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94912 : Forces 14 118 13 [1,3,0,10,11,9,0,5,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137317
  decide +kernel

theorem step163444 : Forces 14 118 15 [1,3,0,10,11,9,0,5,0,12,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step163445 : Forces 14 118 15 [1,3,14,10,11,9,0,5,0,12,7,6,2] [] Required := by
  refine collision 1 4 9 13 27 ?_
  decide +kernel

theorem step163446 : Forces 14 118 15 [1,3,0,10,11,9,14,5,0,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step163447 : Forces 14 118 15 [1,3,0,10,11,9,0,5,14,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step137318 : Forces 14 118 14 [1,3,0,10,11,9,0,5,0,12,7,6,2] [] Required := by
  refine splitGap ?_ step163444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163446⟩, True.intro⟩, step163447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94913 : Forces 14 118 13 [1,3,0,10,11,9,0,5,0,12,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137318
  decide +kernel

theorem step54900 : Forces 14 118 12 [1,3,0,10,11,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94911⟩, True.intro⟩, step94912⟩, step94913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94914 : Forces 14 118 13 [1,3,0,10,0,9,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94915 : Forces 14 118 13 [1,3,12,10,0,9,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163448 : Forces 14 118 15 [1,3,0,10,12,9,11,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163449 : Forces 14 118 15 [1,3,14,10,12,9,11,5,0,0,7,6,2] [] Required := by
  refine priced 9998 [(370,p 0x36d96940a49c4a4c),(741,p 0x1b54a4a04a4e),(741,p 0x174c94a04a4e)] ?_
  decide +kernel

theorem step185180 : Forces 14 118 18 [1,3,0,10,12,9,11,5,14,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185181 : Forces 14 118 18 [1,3,17,10,12,9,11,5,14,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step185182 : Forces 14 118 18 [1,3,0,10,12,9,11,5,14,17,7,6,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step181417 : Forces 14 118 17 [1,3,0,10,12,9,11,5,14,0,7,6,2] [] Required := by
  refine splitGap ?_ step185180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174797 : Forces 14 118 16 [1,3,0,10,12,9,11,5,14,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step181417
  decide +kernel

theorem step163450 : Forces 14 118 15 [1,3,0,10,12,9,11,5,14,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174797
  decide +kernel

theorem step163451 : Forces 14 118 15 [1,3,0,10,12,9,11,5,0,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step137319 : Forces 14 118 14 [1,3,0,10,12,9,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163450⟩, step163451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94916 : Forces 14 118 13 [1,3,0,10,12,9,11,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137319
  decide +kernel

theorem step163452 : Forces 14 118 15 [1,3,0,10,0,9,11,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163453 : Forces 14 118 15 [1,3,14,10,0,9,11,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step186498 : Forces 14 118 19 [1,3,0,10,14,9,11,5,12,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186499 : Forces 14 118 19 [1,3,18,10,14,9,11,5,12,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step186500 : Forces 14 118 19 [1,3,0,10,14,9,11,5,12,18,7,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step185183 : Forces 14 118 18 [1,3,0,10,14,9,11,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step186498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181418 : Forces 14 118 17 [1,3,0,10,14,9,11,5,12,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step185183
  decide +kernel

theorem step174798 : Forces 14 118 16 [1,3,0,10,14,9,11,5,12,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step181418
  decide +kernel

theorem step163454 : Forces 14 118 15 [1,3,0,10,14,9,11,5,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174798
  decide +kernel

theorem step163455 : Forces 14 118 15 [1,3,0,10,0,9,11,5,12,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step137320 : Forces 14 118 14 [1,3,0,10,0,9,11,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step163452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163453⟩, True.intro⟩, step163454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94917 : Forces 14 118 13 [1,3,0,10,0,9,11,5,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137320
  decide +kernel

theorem step94918 : Forces 14 118 13 [1,3,0,10,0,9,11,5,0,12,7,6,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step54901 : Forces 14 118 12 [1,3,0,10,0,9,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94915⟩, True.intro⟩, step94916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94917⟩, step94918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94919 : Forces 14 118 13 [1,3,0,10,0,9,0,5,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94920 : Forces 14 118 13 [1,3,12,10,0,9,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163456 : Forces 14 118 15 [1,3,0,10,12,9,0,5,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163457 : Forces 14 118 15 [1,3,14,10,12,9,0,5,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step185184 : Forces 14 118 18 [1,3,0,10,12,9,14,5,11,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185185 : Forces 14 118 18 [1,3,17,10,12,9,14,5,11,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step185186 : Forces 14 118 18 [1,3,0,10,12,9,14,5,11,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step181419 : Forces 14 118 17 [1,3,0,10,12,9,14,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step185184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174799 : Forces 14 118 16 [1,3,0,10,12,9,14,5,11,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181419
  decide +kernel

theorem step163458 : Forces 14 118 15 [1,3,0,10,12,9,14,5,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174799
  decide +kernel

theorem step163459 : Forces 14 118 15 [1,3,0,10,12,9,0,5,11,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step137321 : Forces 14 118 14 [1,3,0,10,12,9,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step163456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163458⟩, True.intro⟩, True.intro⟩, step163459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94921 : Forces 14 118 13 [1,3,0,10,12,9,0,5,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137321
  decide +kernel

theorem step163460 : Forces 14 118 15 [1,3,0,10,0,9,12,5,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163461 : Forces 14 118 15 [1,3,14,10,0,9,12,5,11,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step186501 : Forces 14 118 19 [1,3,0,10,14,9,12,5,11,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186502 : Forces 14 118 19 [1,3,18,10,14,9,12,5,11,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step186503 : Forces 14 118 19 [1,3,0,10,14,9,12,5,11,18,7,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step185187 : Forces 14 118 18 [1,3,0,10,14,9,12,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step186501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181420 : Forces 14 118 17 [1,3,0,10,14,9,12,5,11,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step185187
  decide +kernel

theorem step174800 : Forces 14 118 16 [1,3,0,10,14,9,12,5,11,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181420
  decide +kernel

theorem step163462 : Forces 14 118 15 [1,3,0,10,14,9,12,5,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174800
  decide +kernel

theorem step163463 : Forces 14 118 15 [1,3,0,10,0,9,12,5,11,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step137322 : Forces 14 118 14 [1,3,0,10,0,9,12,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step163460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163461⟩, True.intro⟩, step163462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94922 : Forces 14 118 13 [1,3,0,10,0,9,12,5,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137322
  decide +kernel

theorem step94923 : Forces 14 118 13 [1,3,0,10,0,9,0,5,11,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54902 : Forces 14 118 12 [1,3,0,10,0,9,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step94919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94920⟩, True.intro⟩, step94921⟩, True.intro⟩, step94922⟩, True.intro⟩, True.intro⟩, step94923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54903 : Forces 14 118 12 [1,3,0,10,0,9,0,5,0,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step29695 : Forces 14 118 11 [1,3,0,10,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step54898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54899⟩, True.intro⟩, step54900⟩, True.intro⟩, step54901⟩, True.intro⟩, step54902⟩, step54903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54904 : Forces 14 118 12 [1,3,0,0,10,9,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step54905 : Forces 14 118 12 [1,3,11,0,10,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94924 : Forces 14 118 13 [1,3,0,11,10,9,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94925 : Forces 14 118 13 [1,3,12,11,10,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step94926 : Forces 14 118 13 [1,3,0,11,10,9,12,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step163464 : Forces 14 118 15 [1,3,0,11,10,9,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163465 : Forces 14 118 15 [1,3,14,11,10,9,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163466 : Forces 14 118 15 [1,3,0,11,10,9,14,5,12,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step163467 : Forces 14 118 15 [1,3,0,11,10,9,0,5,12,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step137323 : Forces 14 118 14 [1,3,0,11,10,9,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step163464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163466⟩, True.intro⟩, True.intro⟩, step163467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94927 : Forces 14 118 13 [1,3,0,11,10,9,0,5,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137323
  decide +kernel

theorem step94928 : Forces 14 118 13 [1,3,0,11,10,9,0,5,0,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step54906 : Forces 14 118 12 [1,3,0,11,10,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94926⟩, True.intro⟩, step94927⟩, step94928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54907 : Forces 14 118 12 [1,3,0,0,10,9,11,5,0,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x2e992940b1c318818c2),(1,p 0x5d325281618c6)] ?_
  decide +kernel

theorem step94929 : Forces 14 118 13 [1,3,0,0,10,9,0,5,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step94930 : Forces 14 118 13 [1,3,12,0,10,9,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163468 : Forces 14 118 15 [1,3,0,12,10,9,0,5,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163469 : Forces 14 118 15 [1,3,14,12,10,9,0,5,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step163470 : Forces 14 118 15 [1,3,0,12,10,9,14,5,11,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step163471 : Forces 14 118 15 [1,3,0,12,10,9,0,5,11,14,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x4c939841ca2c518820c2)] ?_
  decide +kernel

theorem step137324 : Forces 14 118 14 [1,3,0,12,10,9,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step163468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163470⟩, True.intro⟩, True.intro⟩, step163471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94931 : Forces 14 118 13 [1,3,0,12,10,9,0,5,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137324
  decide +kernel

theorem step94932 : Forces 14 118 13 [1,3,0,0,10,9,12,5,11,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x14a5091c318818c2),(6667,p 0xa5282108)] ?_
  decide +kernel

theorem step94933 : Forces 14 118 13 [1,3,0,0,10,9,0,5,11,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step54908 : Forces 14 118 12 [1,3,0,0,10,9,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step94929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94930⟩, step94931⟩, True.intro⟩, True.intro⟩, step94932⟩, True.intro⟩, True.intro⟩, step94933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54909 : Forces 14 118 12 [1,3,0,0,10,9,0,5,0,11,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step29696 : Forces 14 118 11 [1,3,0,0,10,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step54904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54905⟩, step54906⟩, True.intro⟩, True.intro⟩, step54907⟩, True.intro⟩, step54908⟩, step54909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29697 : Forces 14 118 11 [1,3,0,0,0,9,10,5,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step29698 : Forces 14 118 11 [1,3,0,0,0,9,0,5,10,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step29699 : Forces 14 118 11 [1,3,0,0,0,9,0,5,0,10,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step15946 : Forces 14 118 10 [1,3,0,0,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step29693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29694⟩, step29695⟩, step29696⟩, True.intro⟩, step29697⟩, True.intro⟩, step29698⟩, step29699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29700 : Forces 14 118 11 [1,3,0,0,0,0,9,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step29701 : Forces 14 118 11 [1,3,10,0,0,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step54910 : Forces 14 118 12 [1,3,0,10,0,0,9,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54911 : Forces 14 118 12 [1,3,11,10,0,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94934 : Forces 14 118 13 [1,3,0,10,11,0,9,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94935 : Forces 14 118 13 [1,3,12,10,11,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step94936 : Forces 14 118 13 [1,3,0,10,11,12,9,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step94937 : Forces 14 118 13 [1,3,0,10,11,0,9,5,12,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xa528318c1c318818c2),(6667,p 0xa528318c)] ?_
  decide +kernel

theorem step181421 : Forces 14 118 17 [1,3,0,10,11,0,9,5,0,12,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step181422 : Forces 14 118 17 [1,3,16,10,11,0,9,5,0,12,7,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step181423 : Forces 14 118 17 [1,3,0,10,11,16,9,5,0,12,7,6,2] [] Required := by
  refine collision 4 6 9 13 27 ?_
  decide +kernel

theorem step181424 : Forces 14 118 17 [1,3,0,10,11,0,9,5,16,12,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step174801 : Forces 14 118 16 [1,3,0,10,11,0,9,5,0,12,7,6,2] [] Required := by
  refine splitGap ?_ step181421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181422⟩, True.intro⟩, True.intro⟩, step181423⟩, True.intro⟩, True.intro⟩, step181424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163472 : Forces 14 118 15 [1,3,0,10,11,0,9,5,0,12,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174801
  decide +kernel

theorem step137325 : Forces 14 118 14 [1,3,0,10,11,0,9,5,0,12,7,6,2] [] Required := by
  refine advance 6 8 ?_ step163472
  decide +kernel

theorem step94938 : Forces 14 118 13 [1,3,0,10,11,0,9,5,0,12,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137325
  decide +kernel

theorem step54912 : Forces 14 118 12 [1,3,0,10,11,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94935⟩, True.intro⟩, True.intro⟩, step94936⟩, True.intro⟩, True.intro⟩, step94937⟩, step94938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94939 : Forces 14 118 13 [1,3,0,10,0,11,9,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94940 : Forces 14 118 13 [1,3,12,10,0,11,9,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step94941 : Forces 14 118 13 [1,3,0,10,12,11,9,5,0,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0xba64a5024318818c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step94942 : Forces 14 118 13 [1,3,0,10,0,11,9,5,12,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step94943 : Forces 14 118 13 [1,3,0,10,0,11,9,5,0,12,7,6,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step54913 : Forces 14 118 12 [1,3,0,10,0,11,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94940⟩, True.intro⟩, step94941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94942⟩, step94943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54914 : Forces 14 118 12 [1,3,0,10,0,0,9,5,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step54915 : Forces 14 118 12 [1,3,0,10,0,0,9,5,0,11,7,6,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a241482c518828c2),(641,p 0xa94940949c89e294824418820c2),(513,p 0x1a294a),(513,p 0x294a)] ?_
  decide +kernel

theorem step29702 : Forces 14 118 11 [1,3,0,10,0,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step54910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54911⟩, True.intro⟩, step54912⟩, step54913⟩, True.intro⟩, True.intro⟩, step54914⟩, step54915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54916 : Forces 14 118 12 [1,3,0,0,10,0,9,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54917 : Forces 14 118 12 [1,3,11,0,10,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94944 : Forces 14 118 13 [1,3,0,11,10,0,9,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94945 : Forces 14 118 13 [1,3,12,11,10,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step94946 : Forces 14 118 13 [1,3,0,11,10,12,9,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step94947 : Forces 14 118 13 [1,3,0,11,10,0,9,5,12,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xa528318c1c318818c2),(6667,p 0xa528318c)] ?_
  decide +kernel

theorem step181425 : Forces 14 118 17 [1,3,0,11,10,0,9,5,0,12,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step181426 : Forces 14 118 17 [1,3,16,11,10,0,9,5,0,12,7,6,2] [] Required := by
  refine collision 2 4 9 13 27 ?_
  decide +kernel

theorem step181427 : Forces 14 118 17 [1,3,0,11,10,16,9,5,0,12,7,6,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step181428 : Forces 14 118 17 [1,3,0,11,10,0,9,5,16,12,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step174802 : Forces 14 118 16 [1,3,0,11,10,0,9,5,0,12,7,6,2] [] Required := by
  refine splitGap ?_ step181425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181426⟩, True.intro⟩, True.intro⟩, step181427⟩, True.intro⟩, True.intro⟩, step181428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163473 : Forces 14 118 15 [1,3,0,11,10,0,9,5,0,12,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174802
  decide +kernel

theorem step137326 : Forces 14 118 14 [1,3,0,11,10,0,9,5,0,12,7,6,2] [] Required := by
  refine advance 6 8 ?_ step163473
  decide +kernel

theorem step94948 : Forces 14 118 13 [1,3,0,11,10,0,9,5,0,12,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137326
  decide +kernel

theorem step54918 : Forces 14 118 12 [1,3,0,11,10,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94945⟩, True.intro⟩, True.intro⟩, step94946⟩, True.intro⟩, True.intro⟩, step94947⟩, step94948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54919 : Forces 14 118 12 [1,3,0,0,10,11,9,5,0,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x2e992940b1c318818c2),(1,p 0x5d325281618c6)] ?_
  decide +kernel

theorem step54920 : Forces 14 118 12 [1,3,0,0,10,0,9,5,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step54921 : Forces 14 118 12 [1,3,0,0,10,0,9,5,0,11,7,6,2] [] Required := by
  refine priced 9999 [(333,p 0xd9a940b49c99062912c518828c2),(334,p 0xb94940949c88e628b24418820c2),(1666,p 0x4c94a078c628b1c318818c2),(1334,p 0x2108)] ?_
  decide +kernel

theorem step29703 : Forces 14 118 11 [1,3,0,0,10,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step54916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54917⟩, step54918⟩, True.intro⟩, step54919⟩, True.intro⟩, True.intro⟩, step54920⟩, step54921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29704 : Forces 14 118 11 [1,3,0,0,0,10,9,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a503491c318818c2),(3334,p 0x152529162108)] ?_
  decide +kernel

theorem step29705 : Forces 14 118 11 [1,3,0,0,0,0,9,5,10,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step29706 : Forces 14 118 11 [1,3,0,0,0,0,9,5,0,10,7,6,2] [] Required := by
  refine priced 4 [(1,p 0xa94941134b24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step15947 : Forces 14 118 10 [1,3,0,0,0,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step29700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29701⟩, step29702⟩, step29703⟩, step29704⟩, True.intro⟩, True.intro⟩, step29705⟩, step29706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29707 : Forces 14 118 11 [1,3,0,0,0,0,0,5,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5245a9055344f34518828c2),(2,p 0x6ca52452904d13cd24418820c2),(2,p 0x529444f3491c318818c2)] ?_
  decide +kernel

theorem step29708 : Forces 14 118 11 [1,3,10,0,0,0,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step54922 : Forces 14 118 12 [1,3,0,10,0,0,0,5,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step54923 : Forces 14 118 12 [1,3,11,10,0,0,0,5,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94949 : Forces 14 118 13 [1,3,0,10,11,0,0,5,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step94950 : Forces 14 118 13 [1,3,12,10,11,0,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181429 : Forces 14 118 17 [1,3,0,10,11,12,0,5,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step185188 : Forces 14 118 18 [1,3,16,10,11,12,0,5,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step185189 : Forces 14 118 18 [1,3,16,10,11,12,17,5,9,0,7,6,2] [] Required := by
  refine collision 1 4 5 7 29 ?_
  decide +kernel

theorem step185190 : Forces 14 118 18 [1,3,16,10,11,12,0,5,9,17,7,6,2] [] Required := by
  refine collision 0 4 9 12 30 ?_
  decide +kernel

theorem step181430 : Forces 14 118 17 [1,3,16,10,11,12,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185189⟩, True.intro⟩, True.intro⟩, step185190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181431 : Forces 14 118 17 [1,3,0,10,11,12,16,5,9,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step181432 : Forces 14 118 17 [1,3,0,10,11,12,0,5,9,16,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step174803 : Forces 14 118 16 [1,3,0,10,11,12,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step181429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181431⟩, True.intro⟩, True.intro⟩, step181432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163474 : Forces 14 118 15 [1,3,0,10,11,12,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174803
  decide +kernel

theorem step137327 : Forces 14 118 14 [1,3,0,10,11,12,0,5,9,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step163474
  decide +kernel

theorem step94951 : Forces 14 118 13 [1,3,0,10,11,12,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137327
  decide +kernel

theorem step94952 : Forces 14 118 13 [1,3,0,10,11,0,12,5,9,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xa528318c1c318818c2),(6667,p 0xa528318c)] ?_
  decide +kernel

theorem step94953 : Forces 14 118 13 [1,3,0,10,11,0,0,5,9,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step54924 : Forces 14 118 12 [1,3,0,10,11,0,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step94949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94950⟩, True.intro⟩, True.intro⟩, step94951⟩, step94952⟩, True.intro⟩, True.intro⟩, step94953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94954 : Forces 14 118 13 [1,3,0,10,0,11,0,5,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94955 : Forces 14 118 13 [1,3,12,10,0,11,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181433 : Forces 14 118 17 [1,3,0,10,12,11,0,5,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step185191 : Forces 14 118 18 [1,3,16,10,12,11,0,5,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step185192 : Forces 14 118 18 [1,3,16,10,12,11,17,5,9,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step185193 : Forces 14 118 18 [1,3,16,10,12,11,0,5,9,17,7,6,2] [] Required := by
  refine collision 0 4 9 12 30 ?_
  decide +kernel

theorem step181434 : Forces 14 118 17 [1,3,16,10,12,11,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185192⟩, True.intro⟩, True.intro⟩, step185193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185194 : Forces 14 118 18 [1,3,0,10,12,11,16,5,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185195 : Forces 14 118 18 [1,3,17,10,12,11,16,5,9,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step185196 : Forces 14 118 18 [1,3,0,10,12,11,16,5,9,17,7,6,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step181435 : Forces 14 118 17 [1,3,0,10,12,11,16,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181436 : Forces 14 118 17 [1,3,0,10,12,11,0,5,9,16,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step174804 : Forces 14 118 16 [1,3,0,10,12,11,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step181433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181435⟩, True.intro⟩, True.intro⟩, step181436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163475 : Forces 14 118 15 [1,3,0,10,12,11,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174804
  decide +kernel

theorem step137328 : Forces 14 118 14 [1,3,0,10,12,11,0,5,9,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step163475
  decide +kernel

theorem step94956 : Forces 14 118 13 [1,3,0,10,12,11,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137328
  decide +kernel

theorem step94957 : Forces 14 118 13 [1,3,0,10,0,11,12,5,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step94958 : Forces 14 118 13 [1,3,0,10,0,11,0,5,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54925 : Forces 14 118 12 [1,3,0,10,0,11,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step94954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94955⟩, True.intro⟩, step94956⟩, True.intro⟩, step94957⟩, True.intro⟩, True.intro⟩, step94958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54926 : Forces 14 118 12 [1,3,0,10,0,0,11,5,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step54927 : Forces 14 118 12 [1,3,0,10,0,0,0,5,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step29709 : Forces 14 118 11 [1,3,0,10,0,0,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step54922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54923⟩, True.intro⟩, step54924⟩, step54925⟩, step54926⟩, True.intro⟩, True.intro⟩, step54927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54928 : Forces 14 118 12 [1,3,0,0,10,0,0,5,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step54929 : Forces 14 118 12 [1,3,11,0,10,0,0,5,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94959 : Forces 14 118 13 [1,3,0,11,10,0,0,5,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step94960 : Forces 14 118 13 [1,3,12,11,10,0,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181437 : Forces 14 118 17 [1,3,0,11,10,12,0,5,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step181438 : Forces 14 118 17 [1,3,16,11,10,12,0,5,9,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5246a904c939841ca),(4,p 0xa52841ce)] ?_
  decide +kernel

theorem step181439 : Forces 14 118 17 [1,3,0,11,10,12,16,5,9,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step181440 : Forces 14 118 17 [1,3,0,11,10,12,0,5,9,16,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x4c939841ca2c518820c2)] ?_
  decide +kernel

theorem step174805 : Forces 14 118 16 [1,3,0,11,10,12,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step181437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181439⟩, True.intro⟩, True.intro⟩, step181440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163476 : Forces 14 118 15 [1,3,0,11,10,12,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174805
  decide +kernel

theorem step137329 : Forces 14 118 14 [1,3,0,11,10,12,0,5,9,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step163476
  decide +kernel

theorem step94961 : Forces 14 118 13 [1,3,0,11,10,12,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137329
  decide +kernel

theorem step94962 : Forces 14 118 13 [1,3,0,11,10,0,12,5,9,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xa528318c1c318818c2),(6667,p 0xa528318c)] ?_
  decide +kernel

theorem step94963 : Forces 14 118 13 [1,3,0,11,10,0,0,5,9,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step54930 : Forces 14 118 12 [1,3,0,11,10,0,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step94959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94960⟩, True.intro⟩, True.intro⟩, step94961⟩, step94962⟩, True.intro⟩, True.intro⟩, step94963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94964 : Forces 14 118 13 [1,3,0,0,10,11,0,5,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step94965 : Forces 14 118 13 [1,3,12,0,10,11,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181441 : Forces 14 118 17 [1,3,0,12,10,11,0,5,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step181442 : Forces 14 118 17 [1,3,16,12,10,11,0,5,9,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5246a904c939841ca),(4,p 0xa52841ce)] ?_
  decide +kernel

theorem step181443 : Forces 14 118 17 [1,3,0,12,10,11,16,5,9,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step181444 : Forces 14 118 17 [1,3,0,12,10,11,0,5,9,16,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x4c939841ca2c518820c2)] ?_
  decide +kernel

theorem step174806 : Forces 14 118 16 [1,3,0,12,10,11,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step181441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181443⟩, True.intro⟩, True.intro⟩, step181444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163477 : Forces 14 118 15 [1,3,0,12,10,11,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174806
  decide +kernel

theorem step137330 : Forces 14 118 14 [1,3,0,12,10,11,0,5,9,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step163477
  decide +kernel

theorem step94966 : Forces 14 118 13 [1,3,0,12,10,11,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137330
  decide +kernel

theorem step94967 : Forces 14 118 13 [1,3,0,0,10,11,12,5,9,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x14a5091c318818c2),(6667,p 0xa5282108)] ?_
  decide +kernel

theorem step94968 : Forces 14 118 13 [1,3,0,0,10,11,0,5,9,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step54931 : Forces 14 118 12 [1,3,0,0,10,11,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step94964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94965⟩, step94966⟩, True.intro⟩, True.intro⟩, step94967⟩, True.intro⟩, True.intro⟩, step94968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54932 : Forces 14 118 12 [1,3,0,0,10,0,11,5,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step54933 : Forces 14 118 12 [1,3,0,0,10,0,0,5,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step29710 : Forces 14 118 11 [1,3,0,0,10,0,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step54928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54929⟩, step54930⟩, True.intro⟩, step54931⟩, step54932⟩, True.intro⟩, True.intro⟩, step54933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54934 : Forces 14 118 12 [1,3,0,0,0,10,0,5,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54935 : Forces 14 118 12 [1,3,11,0,0,10,0,5,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94969 : Forces 14 118 13 [1,3,0,11,0,10,0,5,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94970 : Forces 14 118 13 [1,3,12,11,0,10,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181445 : Forces 14 118 17 [1,3,0,11,12,10,0,5,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step185197 : Forces 14 118 18 [1,3,16,11,12,10,0,5,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step185198 : Forces 14 118 18 [1,3,16,11,12,10,17,5,9,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step185199 : Forces 14 118 18 [1,3,16,11,12,10,0,5,9,17,7,6,2] [] Required := by
  refine collision 1 4 9 12 30 ?_
  decide +kernel

theorem step181446 : Forces 14 118 17 [1,3,16,11,12,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185198⟩, True.intro⟩, True.intro⟩, step185199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185200 : Forces 14 118 18 [1,3,0,11,12,10,16,5,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185201 : Forces 14 118 18 [1,3,17,11,12,10,16,5,9,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step185202 : Forces 14 118 18 [1,3,0,11,12,10,16,5,9,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step181447 : Forces 14 118 17 [1,3,0,11,12,10,16,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181448 : Forces 14 118 17 [1,3,0,11,12,10,0,5,9,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step174807 : Forces 14 118 16 [1,3,0,11,12,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step181445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181447⟩, True.intro⟩, True.intro⟩, step181448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163478 : Forces 14 118 15 [1,3,0,11,12,10,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174807
  decide +kernel

theorem step137331 : Forces 14 118 14 [1,3,0,11,12,10,0,5,9,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step163478
  decide +kernel

theorem step94971 : Forces 14 118 13 [1,3,0,11,12,10,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137331
  decide +kernel

theorem step94972 : Forces 14 118 13 [1,3,0,11,0,10,12,5,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step94973 : Forces 14 118 13 [1,3,0,11,0,10,0,5,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54936 : Forces 14 118 12 [1,3,0,11,0,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step94969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94970⟩, True.intro⟩, step94971⟩, True.intro⟩, step94972⟩, True.intro⟩, True.intro⟩, step94973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94974 : Forces 14 118 13 [1,3,0,0,11,10,0,5,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step94975 : Forces 14 118 13 [1,3,12,0,11,10,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181449 : Forces 14 118 17 [1,3,0,12,11,10,0,5,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step185203 : Forces 14 118 18 [1,3,16,12,11,10,0,5,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step185204 : Forces 14 118 18 [1,3,16,12,11,10,17,5,9,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step185205 : Forces 14 118 18 [1,3,16,12,11,10,0,5,9,17,7,6,2] [] Required := by
  refine collision 0 4 9 13 32 ?_
  decide +kernel

theorem step181450 : Forces 14 118 17 [1,3,16,12,11,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185204⟩, True.intro⟩, True.intro⟩, step185205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181451 : Forces 14 118 17 [1,3,0,12,11,10,16,5,9,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step181452 : Forces 14 118 17 [1,3,0,12,11,10,0,5,9,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step174808 : Forces 14 118 16 [1,3,0,12,11,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step181449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181451⟩, True.intro⟩, True.intro⟩, step181452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163479 : Forces 14 118 15 [1,3,0,12,11,10,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174808
  decide +kernel

theorem step137332 : Forces 14 118 14 [1,3,0,12,11,10,0,5,9,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step163479
  decide +kernel

theorem step94976 : Forces 14 118 13 [1,3,0,12,11,10,0,5,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137332
  decide +kernel

theorem step94977 : Forces 14 118 13 [1,3,0,0,11,10,12,5,9,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x14a5091c318818c2),(6667,p 0xa5282108)] ?_
  decide +kernel

theorem step94978 : Forces 14 118 13 [1,3,0,0,11,10,0,5,9,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step54937 : Forces 14 118 12 [1,3,0,0,11,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step94974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94975⟩, step94976⟩, True.intro⟩, True.intro⟩, step94977⟩, True.intro⟩, True.intro⟩, step94978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54938 : Forces 14 118 12 [1,3,0,0,0,10,11,5,9,0,7,6,2] [] Required := by
  refine priced 3333 [(111,p 0xd9aa48d5205a8e44d24418820c2),(889,p 0x52943491c318818c2),(889,p 0x294a162108)] ?_
  decide +kernel

theorem step54939 : Forces 14 118 12 [1,3,0,0,0,10,0,5,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29711 : Forces 14 118 11 [1,3,0,0,0,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step54934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54935⟩, step54936⟩, step54937⟩, True.intro⟩, step54938⟩, True.intro⟩, True.intro⟩, step54939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29712 : Forces 14 118 11 [1,3,0,0,0,0,10,5,9,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step29713 : Forces 14 118 11 [1,3,0,0,0,0,0,5,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x55344f34518828c2),(2,p 0x4d13cd24418820c2),(2,p 0x44f3491c318818c2)] ?_
  decide +kernel

theorem step15948 : Forces 14 118 10 [1,3,0,0,0,0,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step29707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29708⟩, step29709⟩, step29710⟩, step29711⟩, step29712⟩, True.intro⟩, True.intro⟩, step29713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15949 : Forces 14 118 10 [1,3,0,0,0,0,0,5,0,9,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e52504d13cd24418820c2)] ?_
  decide +kernel

theorem step1500 : Forces 14 118 7 [1,3,0,0,0,0,0,0,5,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6d9aa49755344f34518828c2),(2,p 0xdb6d94a4954d13cd24418820c2),(2,p 0x36d94a51344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1501 : Forces 14 118 7 [1,3,6,0,0,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(294,p 0x6db6cd524baa9a278c41862083102),(147,p 0x6db6cd524baa9a268c41852082902),(441,p 0x6db5cb524aa689e58841842082102),(147,p 0x6db5cb5249a679e58841842082102),(295,p 0x6db5ca5249a279a58841842082102),(294,p 0x1b5ca52889e6962108),(1176,p 0x6d7294a2279a294a)] ?_
  decide +kernel

theorem step3291 : Forces 14 118 8 [1,3,0,6,0,0,0,0,5,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa9a2394834518828c2),(2,p 0x6db6ca524aa689e314824418820c2),(2,p 0x6db294a2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

end Pure14L118
