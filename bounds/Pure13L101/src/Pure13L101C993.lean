import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step131554 : Forces 13 101 11 [1,3,0,9,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131555 : Forces 13 101 11 [1,3,10,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step206663 : Forces 13 101 12 [1,3,0,9,6,10,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206664 : Forces 13 101 12 [1,3,11,9,6,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step298099 : Forces 13 101 13 [1,3,0,9,6,10,8,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298100 : Forces 13 101 13 [1,3,12,9,6,10,8,11,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step374626 : Forces 13 101 14 [1,3,0,9,6,10,8,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374627 : Forces 13 101 14 [1,3,13,9,6,10,8,11,12,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step374628 : Forces 13 101 14 [1,3,0,9,6,10,8,11,12,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step298101 : Forces 13 101 13 [1,3,0,9,6,10,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step374626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298102 : Forces 13 101 13 [1,3,0,9,6,10,8,11,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206665 : Forces 13 101 12 [1,3,0,9,6,10,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step298099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298101⟩, step298102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298103 : Forces 13 101 13 [1,3,0,9,6,10,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298104 : Forces 13 101 13 [1,3,12,9,6,10,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step374629 : Forces 13 101 14 [1,3,0,9,6,10,8,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374630 : Forces 13 101 14 [1,3,13,9,6,10,8,12,11,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step374631 : Forces 13 101 14 [1,3,0,9,6,10,8,12,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298105 : Forces 13 101 13 [1,3,0,9,6,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step374629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374632 : Forces 13 101 14 [1,3,0,9,6,10,8,0,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step374633 : Forces 13 101 14 [1,3,13,9,6,10,8,0,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374634 : Forces 13 101 14 [1,3,0,9,6,10,8,13,11,12,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step298106 : Forces 13 101 13 [1,3,0,9,6,10,8,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step374632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206666 : Forces 13 101 12 [1,3,0,9,6,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step298103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298105⟩, True.intro⟩, step298106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206667 : Forces 13 101 12 [1,3,0,9,6,10,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131556 : Forces 13 101 11 [1,3,0,9,6,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206665⟩, step206666⟩, step206667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206668 : Forces 13 101 12 [1,3,0,9,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step206669 : Forces 13 101 12 [1,3,11,9,6,0,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step298107 : Forces 13 101 13 [1,3,0,9,6,11,8,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298108 : Forces 13 101 13 [1,3,12,9,6,11,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step374635 : Forces 13 101 14 [1,3,0,9,6,11,8,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374636 : Forces 13 101 14 [1,3,13,9,6,11,8,10,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step374637 : Forces 13 101 14 [1,3,0,9,6,11,8,10,12,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step298109 : Forces 13 101 13 [1,3,0,9,6,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step374635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298110 : Forces 13 101 13 [1,3,0,9,6,11,8,10,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206670 : Forces 13 101 12 [1,3,0,9,6,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step298107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298109⟩, step298110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298111 : Forces 13 101 13 [1,3,0,9,6,0,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298112 : Forces 13 101 13 [1,3,12,9,6,0,8,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step298113 : Forces 13 101 13 [1,3,0,9,6,12,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step374638 : Forces 13 101 14 [1,3,0,9,6,0,8,10,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374639 : Forces 13 101 14 [1,3,13,9,6,0,8,10,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374640 : Forces 13 101 14 [1,3,0,9,6,13,8,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step298114 : Forces 13 101 13 [1,3,0,9,6,0,8,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step374638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374639⟩, True.intro⟩, True.intro⟩, step374640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206671 : Forces 13 101 12 [1,3,0,9,6,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step298111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298112⟩, True.intro⟩, True.intro⟩, step298113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206672 : Forces 13 101 12 [1,3,0,9,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131557 : Forces 13 101 11 [1,3,0,9,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206669⟩, True.intro⟩, True.intro⟩, step206670⟩, True.intro⟩, True.intro⟩, step206671⟩, step206672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206673 : Forces 13 101 12 [1,3,0,9,6,0,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206674 : Forces 13 101 12 [1,3,11,9,6,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step298115 : Forces 13 101 13 [1,3,0,9,6,11,8,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298116 : Forces 13 101 13 [1,3,12,9,6,11,8,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step374641 : Forces 13 101 14 [1,3,0,9,6,11,8,12,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374642 : Forces 13 101 14 [1,3,13,9,6,11,8,12,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step374643 : Forces 13 101 14 [1,3,0,9,6,11,8,12,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298117 : Forces 13 101 13 [1,3,0,9,6,11,8,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step374641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298118 : Forces 13 101 13 [1,3,0,9,6,11,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206675 : Forces 13 101 12 [1,3,0,9,6,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step298115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298117⟩, True.intro⟩, step298118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298119 : Forces 13 101 13 [1,3,0,9,6,0,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298120 : Forces 13 101 13 [1,3,12,9,6,0,8,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step374644 : Forces 13 101 14 [1,3,0,9,6,12,8,11,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374645 : Forces 13 101 14 [1,3,13,9,6,12,8,11,10,0,5,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step374646 : Forces 13 101 14 [1,3,0,9,6,12,8,11,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step298121 : Forces 13 101 13 [1,3,0,9,6,12,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step374644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298122 : Forces 13 101 13 [1,3,0,9,6,0,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206676 : Forces 13 101 12 [1,3,0,9,6,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step298119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298120⟩, True.intro⟩, True.intro⟩, step298121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298123 : Forces 13 101 13 [1,3,0,9,6,0,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step298124 : Forces 13 101 13 [1,3,12,9,6,0,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298125 : Forces 13 101 13 [1,3,0,9,6,12,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step374647 : Forces 13 101 14 [1,3,0,9,6,0,8,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374648 : Forces 13 101 14 [1,3,13,9,6,0,8,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374649 : Forces 13 101 14 [1,3,0,9,6,13,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step298126 : Forces 13 101 13 [1,3,0,9,6,0,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step374647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374648⟩, True.intro⟩, True.intro⟩, step374649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206677 : Forces 13 101 12 [1,3,0,9,6,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step298123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298124⟩, True.intro⟩, True.intro⟩, step298125⟩, True.intro⟩, step298126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131558 : Forces 13 101 11 [1,3,0,9,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206674⟩, True.intro⟩, True.intro⟩, step206675⟩, True.intro⟩, step206676⟩, True.intro⟩, step206677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131559 : Forces 13 101 11 [1,3,0,9,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72518 : Forces 13 101 10 [1,3,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131555⟩, True.intro⟩, True.intro⟩, step131556⟩, True.intro⟩, step131557⟩, step131558⟩, step131559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131560 : Forces 13 101 11 [1,3,0,0,6,9,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step131561 : Forces 13 101 11 [1,3,10,0,6,9,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step206678 : Forces 13 101 12 [1,3,0,10,6,9,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206679 : Forces 13 101 12 [1,3,11,10,6,9,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step298127 : Forces 13 101 13 [1,3,0,10,6,9,8,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298128 : Forces 13 101 13 [1,3,12,10,6,9,8,11,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step298129 : Forces 13 101 13 [1,3,0,10,6,9,8,11,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step298130 : Forces 13 101 13 [1,3,0,10,6,9,8,11,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206680 : Forces 13 101 12 [1,3,0,10,6,9,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step298127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298129⟩, step298130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298131 : Forces 13 101 13 [1,3,0,10,6,9,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298132 : Forces 13 101 13 [1,3,12,10,6,9,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step298133 : Forces 13 101 13 [1,3,0,10,6,9,8,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step298134 : Forces 13 101 13 [1,3,0,10,6,9,8,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step206681 : Forces 13 101 12 [1,3,0,10,6,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step298131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298133⟩, True.intro⟩, step298134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206682 : Forces 13 101 12 [1,3,0,10,6,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131562 : Forces 13 101 11 [1,3,0,10,6,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206680⟩, step206681⟩, step206682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206683 : Forces 13 101 12 [1,3,0,0,6,9,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step206684 : Forces 13 101 12 [1,3,11,0,6,9,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step206685 : Forces 13 101 12 [1,3,0,11,6,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step298135 : Forces 13 101 13 [1,3,0,0,6,9,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298136 : Forces 13 101 13 [1,3,12,0,6,9,8,10,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step298137 : Forces 13 101 13 [1,3,0,12,6,9,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step298138 : Forces 13 101 13 [1,3,0,0,6,9,8,10,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step206686 : Forces 13 101 12 [1,3,0,0,6,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step298135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298136⟩, step298137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206687 : Forces 13 101 12 [1,3,0,0,6,9,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131563 : Forces 13 101 11 [1,3,0,0,6,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206684⟩, step206685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206686⟩, step206687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206688 : Forces 13 101 12 [1,3,0,0,6,9,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step206689 : Forces 13 101 12 [1,3,11,0,6,9,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step206690 : Forces 13 101 12 [1,3,0,11,6,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step298139 : Forces 13 101 13 [1,3,0,0,6,9,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298140 : Forces 13 101 13 [1,3,12,0,6,9,8,11,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step374650 : Forces 13 101 14 [1,3,0,12,6,9,8,11,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374651 : Forces 13 101 14 [1,3,13,12,6,9,8,11,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step374652 : Forces 13 101 14 [1,3,0,12,6,9,8,11,10,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step298141 : Forces 13 101 13 [1,3,0,12,6,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step374650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298142 : Forces 13 101 13 [1,3,0,0,6,9,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206691 : Forces 13 101 12 [1,3,0,0,6,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step298139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298140⟩, step298141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298143 : Forces 13 101 13 [1,3,0,0,6,9,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step298144 : Forces 13 101 13 [1,3,12,0,6,9,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298145 : Forces 13 101 13 [1,3,0,12,6,9,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step374653 : Forces 13 101 14 [1,3,0,0,6,9,8,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step374654 : Forces 13 101 14 [1,3,13,0,6,9,8,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374655 : Forces 13 101 14 [1,3,0,13,6,9,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step298146 : Forces 13 101 13 [1,3,0,0,6,9,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step374653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374654⟩, step374655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206692 : Forces 13 101 12 [1,3,0,0,6,9,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step298143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298144⟩, step298145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131564 : Forces 13 101 11 [1,3,0,0,6,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206689⟩, step206690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206691⟩, True.intro⟩, step206692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131565 : Forces 13 101 11 [1,3,0,0,6,9,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72519 : Forces 13 101 10 [1,3,0,0,6,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131561⟩, step131562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131563⟩, step131564⟩, step131565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131566 : Forces 13 101 11 [1,3,0,0,6,0,8,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step206693 : Forces 13 101 12 [1,3,10,0,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step206694 : Forces 13 101 12 [1,3,10,11,6,0,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step206695 : Forces 13 101 12 [1,3,10,0,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step298147 : Forces 13 101 13 [1,3,10,0,6,0,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298148 : Forces 13 101 13 [1,3,10,12,6,0,8,9,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step298149 : Forces 13 101 13 [1,3,10,0,6,12,8,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step298150 : Forces 13 101 13 [1,3,10,0,6,0,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206696 : Forces 13 101 12 [1,3,10,0,6,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298148⟩, True.intro⟩, step298149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206697 : Forces 13 101 12 [1,3,10,0,6,0,8,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step131567 : Forces 13 101 11 [1,3,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206694⟩, True.intro⟩, step206695⟩, True.intro⟩, True.intro⟩, step206696⟩, step206697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206698 : Forces 13 101 12 [1,3,0,10,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step298151 : Forces 13 101 13 [1,3,11,10,6,0,8,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step298152 : Forces 13 101 13 [1,3,11,10,6,12,8,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xca64a50),(1,p 0xaa64a50)] ?_
  decide +kernel

theorem step298153 : Forces 13 101 13 [1,3,11,10,6,0,8,9,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step298154 : Forces 13 101 13 [1,3,11,10,6,0,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206699 : Forces 13 101 12 [1,3,11,10,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step298151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298152⟩, True.intro⟩, True.intro⟩, step298153⟩, step298154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206700 : Forces 13 101 12 [1,3,0,10,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step298155 : Forces 13 101 13 [1,3,0,10,6,0,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298156 : Forces 13 101 13 [1,3,12,10,6,0,8,9,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step298157 : Forces 13 101 13 [1,3,0,10,6,12,8,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step298158 : Forces 13 101 13 [1,3,0,10,6,0,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206701 : Forces 13 101 12 [1,3,0,10,6,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298156⟩, True.intro⟩, True.intro⟩, step298157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206702 : Forces 13 101 12 [1,3,0,10,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131568 : Forces 13 101 11 [1,3,0,10,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206699⟩, True.intro⟩, True.intro⟩, step206700⟩, True.intro⟩, True.intro⟩, step206701⟩, step206702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206703 : Forces 13 101 12 [1,3,0,0,6,10,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step298159 : Forces 13 101 13 [1,3,11,0,6,10,8,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step298160 : Forces 13 101 13 [1,3,11,12,6,10,8,9,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step374656 : Forces 13 101 14 [1,3,11,0,6,10,8,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374657 : Forces 13 101 14 [1,3,11,13,6,10,8,9,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step374658 : Forces 13 101 14 [1,3,11,0,6,10,8,9,12,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step298161 : Forces 13 101 13 [1,3,11,0,6,10,8,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step374656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298162 : Forces 13 101 13 [1,3,11,0,6,10,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206704 : Forces 13 101 12 [1,3,11,0,6,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step298159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298161⟩, step298162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206705 : Forces 13 101 12 [1,3,0,11,6,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step298163 : Forces 13 101 13 [1,3,0,0,6,10,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298164 : Forces 13 101 13 [1,3,12,0,6,10,8,9,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step298165 : Forces 13 101 13 [1,3,0,12,6,10,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298166 : Forces 13 101 13 [1,3,0,0,6,10,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206706 : Forces 13 101 12 [1,3,0,0,6,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298164⟩, step298165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206707 : Forces 13 101 12 [1,3,0,0,6,10,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131569 : Forces 13 101 11 [1,3,0,0,6,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206704⟩, step206705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206706⟩, step206707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206708 : Forces 13 101 12 [1,3,0,0,6,0,8,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step298167 : Forces 13 101 13 [1,3,11,0,6,0,8,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298168 : Forces 13 101 13 [1,3,11,12,6,0,8,9,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step374659 : Forces 13 101 14 [1,3,11,0,6,12,8,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374660 : Forces 13 101 14 [1,3,11,13,6,12,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step374661 : Forces 13 101 14 [1,3,11,0,6,12,8,9,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step298169 : Forces 13 101 13 [1,3,11,0,6,12,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step374659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298170 : Forces 13 101 13 [1,3,11,0,6,0,8,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206709 : Forces 13 101 12 [1,3,11,0,6,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step298167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298168⟩, True.intro⟩, step298169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206710 : Forces 13 101 12 [1,3,0,11,6,0,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step206711 : Forces 13 101 12 [1,3,0,0,6,11,8,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step298171 : Forces 13 101 13 [1,3,0,0,6,0,8,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step298172 : Forces 13 101 13 [1,3,12,0,6,0,8,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298173 : Forces 13 101 13 [1,3,0,12,6,0,8,9,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step298174 : Forces 13 101 13 [1,3,0,0,6,12,8,9,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step206712 : Forces 13 101 12 [1,3,0,0,6,0,8,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step298171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298172⟩, step298173⟩, True.intro⟩, step298174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131570 : Forces 13 101 11 [1,3,0,0,6,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step206708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206709⟩, step206710⟩, True.intro⟩, step206711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131571 : Forces 13 101 11 [1,3,0,0,6,0,8,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step72520 : Forces 13 101 10 [1,3,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131567⟩, step131568⟩, True.intro⟩, step131569⟩, True.intro⟩, True.intro⟩, step131570⟩, step131571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131572 : Forces 13 101 11 [1,3,0,0,6,0,8,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step206713 : Forces 13 101 12 [1,3,10,0,6,0,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step206714 : Forces 13 101 12 [1,3,10,11,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step298175 : Forces 13 101 13 [1,3,10,0,6,11,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step298176 : Forces 13 101 13 [1,3,10,12,6,11,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step437622 : Forces 13 101 16 [1,3,10,0,6,11,8,12,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437623 : Forces 13 101 16 [1,3,10,15,6,11,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step437624 : Forces 13 101 16 [1,3,10,0,6,11,8,12,9,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step416831 : Forces 13 101 15 [1,3,10,0,6,11,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step437622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374662 : Forces 13 101 14 [1,3,10,0,6,11,8,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416831
  decide +kernel

theorem step298177 : Forces 13 101 13 [1,3,10,0,6,11,8,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374662
  decide +kernel

theorem step298178 : Forces 13 101 13 [1,3,10,0,6,11,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206715 : Forces 13 101 12 [1,3,10,0,6,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298177⟩, True.intro⟩, step298178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298179 : Forces 13 101 13 [1,3,10,0,6,0,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298180 : Forces 13 101 13 [1,3,10,12,6,0,8,11,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step298181 : Forces 13 101 13 [1,3,10,0,6,12,8,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step298182 : Forces 13 101 13 [1,3,10,0,6,0,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206716 : Forces 13 101 12 [1,3,10,0,6,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298180⟩, True.intro⟩, step298181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298183 : Forces 13 101 13 [1,3,10,0,6,0,8,0,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step298184 : Forces 13 101 13 [1,3,10,12,6,0,8,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step298185 : Forces 13 101 13 [1,3,10,0,6,12,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step298186 : Forces 13 101 13 [1,3,10,0,6,0,8,12,9,11,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step206717 : Forces 13 101 12 [1,3,10,0,6,0,8,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step298183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298184⟩, True.intro⟩, step298185⟩, True.intro⟩, step298186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131573 : Forces 13 101 11 [1,3,10,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206714⟩, True.intro⟩, step206715⟩, True.intro⟩, step206716⟩, True.intro⟩, step206717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206718 : Forces 13 101 12 [1,3,0,10,6,0,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206719 : Forces 13 101 12 [1,3,11,10,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step298187 : Forces 13 101 13 [1,3,0,10,6,11,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298188 : Forces 13 101 13 [1,3,12,10,6,11,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step374663 : Forces 13 101 14 [1,3,0,10,6,11,8,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374664 : Forces 13 101 14 [1,3,13,10,6,11,8,12,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step374665 : Forces 13 101 14 [1,3,0,10,6,11,8,12,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298189 : Forces 13 101 13 [1,3,0,10,6,11,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298190 : Forces 13 101 13 [1,3,0,10,6,11,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206720 : Forces 13 101 12 [1,3,0,10,6,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298189⟩, True.intro⟩, step298190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298191 : Forces 13 101 13 [1,3,0,10,6,0,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298192 : Forces 13 101 13 [1,3,12,10,6,0,8,11,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step298193 : Forces 13 101 13 [1,3,0,10,6,12,8,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step298194 : Forces 13 101 13 [1,3,0,10,6,0,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206721 : Forces 13 101 12 [1,3,0,10,6,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298192⟩, True.intro⟩, True.intro⟩, step298193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206722 : Forces 13 101 12 [1,3,0,10,6,0,8,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131574 : Forces 13 101 11 [1,3,0,10,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206719⟩, True.intro⟩, True.intro⟩, step206720⟩, True.intro⟩, step206721⟩, True.intro⟩, step206722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206723 : Forces 13 101 12 [1,3,0,0,6,10,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step298195 : Forces 13 101 13 [1,3,11,0,6,10,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step298196 : Forces 13 101 13 [1,3,11,12,6,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step374666 : Forces 13 101 14 [1,3,11,0,6,10,8,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374667 : Forces 13 101 14 [1,3,11,13,6,10,8,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step374668 : Forces 13 101 14 [1,3,11,0,6,10,8,12,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298197 : Forces 13 101 13 [1,3,11,0,6,10,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374669 : Forces 13 101 14 [1,3,11,0,6,10,8,0,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step374670 : Forces 13 101 14 [1,3,11,13,6,10,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step374671 : Forces 13 101 14 [1,3,11,0,6,10,8,13,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step298198 : Forces 13 101 13 [1,3,11,0,6,10,8,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step374669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206724 : Forces 13 101 12 [1,3,11,0,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298197⟩, True.intro⟩, step298198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298199 : Forces 13 101 13 [1,3,0,11,6,10,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298200 : Forces 13 101 13 [1,3,12,11,6,10,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step374672 : Forces 13 101 14 [1,3,0,11,6,10,8,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374673 : Forces 13 101 14 [1,3,13,11,6,10,8,12,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step374674 : Forces 13 101 14 [1,3,0,11,6,10,8,12,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298201 : Forces 13 101 13 [1,3,0,11,6,10,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298202 : Forces 13 101 13 [1,3,0,11,6,10,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step206725 : Forces 13 101 12 [1,3,0,11,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298201⟩, True.intro⟩, step298202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298203 : Forces 13 101 13 [1,3,0,0,6,10,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298204 : Forces 13 101 13 [1,3,12,0,6,10,8,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step298205 : Forces 13 101 13 [1,3,0,12,6,10,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298206 : Forces 13 101 13 [1,3,0,0,6,10,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206726 : Forces 13 101 12 [1,3,0,0,6,10,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298204⟩, step298205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206727 : Forces 13 101 12 [1,3,0,0,6,10,8,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131575 : Forces 13 101 11 [1,3,0,0,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206724⟩, step206725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206726⟩, True.intro⟩, step206727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206728 : Forces 13 101 12 [1,3,0,0,6,0,8,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step298207 : Forces 13 101 13 [1,3,11,0,6,0,8,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298208 : Forces 13 101 13 [1,3,11,12,6,0,8,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step298209 : Forces 13 101 13 [1,3,11,0,6,12,8,10,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step298210 : Forces 13 101 13 [1,3,11,0,6,0,8,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206729 : Forces 13 101 12 [1,3,11,0,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step298207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298208⟩, True.intro⟩, step298209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298211 : Forces 13 101 13 [1,3,0,11,6,0,8,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298212 : Forces 13 101 13 [1,3,12,11,6,0,8,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step298213 : Forces 13 101 13 [1,3,0,11,6,12,8,10,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step298214 : Forces 13 101 13 [1,3,0,11,6,0,8,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206730 : Forces 13 101 12 [1,3,0,11,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step298211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298212⟩, True.intro⟩, True.intro⟩, step298213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206731 : Forces 13 101 12 [1,3,0,0,6,11,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step206732 : Forces 13 101 12 [1,3,0,0,6,0,8,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131576 : Forces 13 101 11 [1,3,0,0,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step206728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206729⟩, step206730⟩, True.intro⟩, step206731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206733 : Forces 13 101 12 [1,3,0,0,6,0,8,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step206734 : Forces 13 101 12 [1,3,11,0,6,0,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step206735 : Forces 13 101 12 [1,3,0,11,6,0,8,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step206736 : Forces 13 101 12 [1,3,0,0,6,11,8,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step206737 : Forces 13 101 12 [1,3,0,0,6,0,8,11,9,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131577 : Forces 13 101 11 [1,3,0,0,6,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step206733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206734⟩, step206735⟩, True.intro⟩, step206736⟩, True.intro⟩, step206737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72521 : Forces 13 101 10 [1,3,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131573⟩, step131574⟩, True.intro⟩, step131575⟩, True.intro⟩, step131576⟩, True.intro⟩, step131577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131578 : Forces 13 101 11 [1,3,0,0,6,0,8,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step131579 : Forces 13 101 11 [1,3,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step131580 : Forces 13 101 11 [1,3,0,10,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step131581 : Forces 13 101 11 [1,3,0,0,6,10,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step206738 : Forces 13 101 12 [1,3,0,0,6,0,8,10,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step206739 : Forces 13 101 12 [1,3,11,0,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step298215 : Forces 13 101 13 [1,3,0,11,6,0,8,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step298216 : Forces 13 101 13 [1,3,12,11,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298217 : Forces 13 101 13 [1,3,0,11,6,12,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step374675 : Forces 13 101 14 [1,3,0,11,6,0,8,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374676 : Forces 13 101 14 [1,3,13,11,6,0,8,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374677 : Forces 13 101 14 [1,3,0,11,6,13,8,10,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step298218 : Forces 13 101 13 [1,3,0,11,6,0,8,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step374675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374676⟩, True.intro⟩, True.intro⟩, step374677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206740 : Forces 13 101 12 [1,3,0,11,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step298215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298216⟩, True.intro⟩, True.intro⟩, step298217⟩, True.intro⟩, True.intro⟩, step298218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298219 : Forces 13 101 13 [1,3,0,0,6,11,8,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step298220 : Forces 13 101 13 [1,3,12,0,6,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298221 : Forces 13 101 13 [1,3,0,12,6,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step374678 : Forces 13 101 14 [1,3,0,0,6,11,8,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step374679 : Forces 13 101 14 [1,3,13,0,6,11,8,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374680 : Forces 13 101 14 [1,3,0,13,6,11,8,10,12,9,5,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step298222 : Forces 13 101 13 [1,3,0,0,6,11,8,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step374678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374679⟩, step374680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206741 : Forces 13 101 12 [1,3,0,0,6,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step298219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298220⟩, step298221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298223 : Forces 13 101 13 [1,3,0,0,6,0,8,10,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step298224 : Forces 13 101 13 [1,3,12,0,6,0,8,10,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298225 : Forces 13 101 13 [1,3,0,12,6,0,8,10,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step298226 : Forces 13 101 13 [1,3,0,0,6,12,8,10,11,9,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206742 : Forces 13 101 12 [1,3,0,0,6,0,8,10,11,9,5,2] [] Required := by
  refine splitGap ?_ step298223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298224⟩, step298225⟩, True.intro⟩, step298226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131582 : Forces 13 101 11 [1,3,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step206738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206739⟩, step206740⟩, True.intro⟩, step206741⟩, True.intro⟩, True.intro⟩, step206742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206743 : Forces 13 101 12 [1,3,0,0,6,0,8,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step206744 : Forces 13 101 12 [1,3,11,0,6,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step298227 : Forces 13 101 13 [1,3,0,11,6,0,8,0,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step298228 : Forces 13 101 13 [1,3,12,11,6,0,8,0,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298229 : Forces 13 101 13 [1,3,0,11,6,12,8,0,10,9,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step374681 : Forces 13 101 14 [1,3,0,11,6,0,8,12,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374682 : Forces 13 101 14 [1,3,13,11,6,0,8,12,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374683 : Forces 13 101 14 [1,3,0,11,6,13,8,12,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step298230 : Forces 13 101 13 [1,3,0,11,6,0,8,12,10,9,5,2] [] Required := by
  refine splitGap ?_ step374681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374682⟩, True.intro⟩, True.intro⟩, step374683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206745 : Forces 13 101 12 [1,3,0,11,6,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step298227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298228⟩, True.intro⟩, True.intro⟩, step298229⟩, True.intro⟩, step298230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206746 : Forces 13 101 12 [1,3,0,0,6,11,8,0,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step206747 : Forces 13 101 12 [1,3,0,0,6,0,8,11,10,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131583 : Forces 13 101 11 [1,3,0,0,6,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step206743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206744⟩, step206745⟩, True.intro⟩, step206746⟩, True.intro⟩, step206747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72522 : Forces 13 101 10 [1,3,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step131578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131579⟩, step131580⟩, True.intro⟩, step131581⟩, True.intro⟩, step131582⟩, step131583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
