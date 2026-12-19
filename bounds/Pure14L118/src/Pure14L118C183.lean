import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27139 : Forces 14 118 11 [1,3,0,5,0,0,0,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step27140 : Forces 14 118 11 [1,3,10,5,0,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step27141 : Forces 14 118 11 [1,3,0,5,10,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step50164 : Forces 14 118 12 [1,3,0,5,0,10,0,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step50165 : Forces 14 118 12 [1,3,11,5,0,10,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step50166 : Forces 14 118 12 [1,3,0,5,11,10,0,0,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step88635 : Forces 14 118 13 [1,3,0,5,0,10,11,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88636 : Forces 14 118 13 [1,3,12,5,0,10,11,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88637 : Forces 14 118 13 [1,3,0,5,12,10,11,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step88638 : Forces 14 118 13 [1,3,0,5,0,10,11,12,9,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step88639 : Forces 14 118 13 [1,3,0,5,0,10,11,0,9,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step50167 : Forces 14 118 12 [1,3,0,5,0,10,11,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step88635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88636⟩, True.intro⟩, step88637⟩, True.intro⟩, True.intro⟩, step88638⟩, True.intro⟩, step88639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88640 : Forces 14 118 13 [1,3,0,5,0,10,0,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88641 : Forces 14 118 13 [1,3,12,5,0,10,0,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161008 : Forces 14 118 15 [1,3,0,5,12,10,0,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161009 : Forces 14 118 15 [1,3,14,5,12,10,0,11,9,0,7,6,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step180828 : Forces 14 118 17 [1,3,0,5,12,10,14,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180829 : Forces 14 118 17 [1,3,16,5,12,10,14,11,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step180830 : Forces 14 118 17 [1,3,0,5,12,10,14,11,9,16,7,6,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step173779 : Forces 14 118 16 [1,3,0,5,12,10,14,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step180828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161010 : Forces 14 118 15 [1,3,0,5,12,10,14,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173779
  decide +kernel

theorem step161011 : Forces 14 118 15 [1,3,0,5,12,10,0,11,9,14,7,6,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step133787 : Forces 14 118 14 [1,3,0,5,12,10,0,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161010⟩, True.intro⟩, True.intro⟩, step161011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88642 : Forces 14 118 13 [1,3,0,5,12,10,0,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133787
  decide +kernel

theorem step161012 : Forces 14 118 15 [1,3,0,5,0,10,12,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161013 : Forces 14 118 15 [1,3,14,5,0,10,12,11,9,0,7,6,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step180831 : Forces 14 118 17 [1,3,0,5,14,10,12,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180832 : Forces 14 118 17 [1,3,16,5,14,10,12,11,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step180833 : Forces 14 118 17 [1,3,0,5,14,10,12,11,9,16,7,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step173780 : Forces 14 118 16 [1,3,0,5,14,10,12,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step180831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161014 : Forces 14 118 15 [1,3,0,5,14,10,12,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173780
  decide +kernel

theorem step161015 : Forces 14 118 15 [1,3,0,5,0,10,12,11,9,14,7,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step133788 : Forces 14 118 14 [1,3,0,5,0,10,12,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161013⟩, True.intro⟩, step161014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88643 : Forces 14 118 13 [1,3,0,5,0,10,12,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133788
  decide +kernel

theorem step88644 : Forces 14 118 13 [1,3,0,5,0,10,0,11,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step50168 : Forces 14 118 12 [1,3,0,5,0,10,0,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step88640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88641⟩, True.intro⟩, step88642⟩, True.intro⟩, step88643⟩, True.intro⟩, True.intro⟩, step88644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50169 : Forces 14 118 12 [1,3,0,5,0,10,0,0,9,11,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x5d524e622394834518828c2),(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step27142 : Forces 14 118 11 [1,3,0,5,0,10,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step50164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50165⟩, True.intro⟩, step50166⟩, True.intro⟩, step50167⟩, step50168⟩, True.intro⟩, step50169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50170 : Forces 14 118 12 [1,3,0,5,0,0,10,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step50171 : Forces 14 118 12 [1,3,11,5,0,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step50172 : Forces 14 118 12 [1,3,0,5,11,0,10,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step88645 : Forces 14 118 13 [1,3,0,5,0,11,10,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88646 : Forces 14 118 13 [1,3,12,5,0,11,10,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88647 : Forces 14 118 13 [1,3,0,5,12,11,10,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step88648 : Forces 14 118 13 [1,3,0,5,0,11,10,12,9,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step88649 : Forces 14 118 13 [1,3,0,5,0,11,10,0,9,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step50173 : Forces 14 118 12 [1,3,0,5,0,11,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step88645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88646⟩, True.intro⟩, step88647⟩, True.intro⟩, True.intro⟩, step88648⟩, True.intro⟩, step88649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88650 : Forces 14 118 13 [1,3,0,5,0,0,10,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step88651 : Forces 14 118 13 [1,3,12,5,0,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161016 : Forces 14 118 15 [1,3,0,5,12,0,10,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161017 : Forces 14 118 15 [1,3,14,5,12,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step180834 : Forces 14 118 17 [1,3,0,5,12,14,10,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180835 : Forces 14 118 17 [1,3,16,5,12,14,10,11,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step180836 : Forces 14 118 17 [1,3,0,5,12,14,10,11,9,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173781 : Forces 14 118 16 [1,3,0,5,12,14,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step180834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161018 : Forces 14 118 15 [1,3,0,5,12,14,10,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173781
  decide +kernel

theorem step161019 : Forces 14 118 15 [1,3,0,5,12,0,10,11,9,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133789 : Forces 14 118 14 [1,3,0,5,12,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161017⟩, True.intro⟩, True.intro⟩, step161018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88652 : Forces 14 118 13 [1,3,0,5,12,0,10,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133789
  decide +kernel

theorem step161020 : Forces 14 118 15 [1,3,0,5,0,12,10,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161021 : Forces 14 118 15 [1,3,14,5,0,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step180837 : Forces 14 118 17 [1,3,0,5,14,12,10,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180838 : Forces 14 118 17 [1,3,16,5,14,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step180839 : Forces 14 118 17 [1,3,0,5,14,12,10,11,9,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173782 : Forces 14 118 16 [1,3,0,5,14,12,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step180837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161022 : Forces 14 118 15 [1,3,0,5,14,12,10,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173782
  decide +kernel

theorem step161023 : Forces 14 118 15 [1,3,0,5,0,12,10,11,9,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133790 : Forces 14 118 14 [1,3,0,5,0,12,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161021⟩, True.intro⟩, step161022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88653 : Forces 14 118 13 [1,3,0,5,0,12,10,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133790
  decide +kernel

theorem step88654 : Forces 14 118 13 [1,3,0,5,0,0,10,11,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step50174 : Forces 14 118 12 [1,3,0,5,0,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step88650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88651⟩, True.intro⟩, step88652⟩, step88653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50175 : Forces 14 118 12 [1,3,0,5,0,0,10,0,9,11,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x5ca41c9a2394834518828c2),(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step27143 : Forces 14 118 11 [1,3,0,5,0,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step50170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50171⟩, True.intro⟩, step50172⟩, step50173⟩, True.intro⟩, step50174⟩, True.intro⟩, step50175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50176 : Forces 14 118 12 [1,3,0,5,0,0,0,10,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step50177 : Forces 14 118 12 [1,3,11,5,0,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step88655 : Forces 14 118 13 [1,3,0,5,11,0,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step88656 : Forces 14 118 13 [1,3,12,5,11,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161024 : Forces 14 118 15 [1,3,0,5,11,12,0,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161025 : Forces 14 118 15 [1,3,14,5,11,12,0,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step184938 : Forces 14 118 18 [1,3,0,5,11,12,14,10,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184939 : Forces 14 118 18 [1,3,17,5,11,12,14,10,9,0,7,6,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step184940 : Forces 14 118 18 [1,3,0,5,11,12,14,10,9,17,7,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step180840 : Forces 14 118 17 [1,3,0,5,11,12,14,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step184938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173783 : Forces 14 118 16 [1,3,0,5,11,12,14,10,9,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step180840
  decide +kernel

theorem step161026 : Forces 14 118 15 [1,3,0,5,11,12,14,10,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173783
  decide +kernel

theorem step161027 : Forces 14 118 15 [1,3,0,5,11,12,0,10,9,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step133791 : Forces 14 118 14 [1,3,0,5,11,12,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161026⟩, True.intro⟩, True.intro⟩, step161027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88657 : Forces 14 118 13 [1,3,0,5,11,12,0,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133791
  decide +kernel

theorem step161028 : Forces 14 118 15 [1,3,0,5,11,0,12,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161029 : Forces 14 118 15 [1,3,14,5,11,0,12,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step184941 : Forces 14 118 18 [1,3,0,5,11,14,12,10,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184942 : Forces 14 118 18 [1,3,17,5,11,14,12,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step184943 : Forces 14 118 18 [1,3,0,5,11,14,12,10,9,17,7,6,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step180841 : Forces 14 118 17 [1,3,0,5,11,14,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step184941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173784 : Forces 14 118 16 [1,3,0,5,11,14,12,10,9,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step180841
  decide +kernel

theorem step161030 : Forces 14 118 15 [1,3,0,5,11,14,12,10,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173784
  decide +kernel

theorem step161031 : Forces 14 118 15 [1,3,0,5,11,0,12,10,9,14,7,6,2] [] Required := by
  refine priced 4998 [(128,p 0x4c831439882c518828c2),(641,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step133792 : Forces 14 118 14 [1,3,0,5,11,0,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161029⟩, True.intro⟩, True.intro⟩, step161030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88658 : Forces 14 118 13 [1,3,0,5,11,0,12,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133792
  decide +kernel

theorem step88659 : Forces 14 118 13 [1,3,0,5,11,0,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step50178 : Forces 14 118 12 [1,3,0,5,11,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step88655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88656⟩, True.intro⟩, True.intro⟩, step88657⟩, step88658⟩, True.intro⟩, True.intro⟩, step88659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88660 : Forces 14 118 13 [1,3,0,5,0,11,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88661 : Forces 14 118 13 [1,3,12,5,0,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161032 : Forces 14 118 15 [1,3,0,5,12,11,0,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161033 : Forces 14 118 15 [1,3,14,5,12,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step180842 : Forces 14 118 17 [1,3,0,5,12,11,14,10,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180843 : Forces 14 118 17 [1,3,16,5,12,11,14,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step180844 : Forces 14 118 17 [1,3,0,5,12,11,14,10,9,16,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step173785 : Forces 14 118 16 [1,3,0,5,12,11,14,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step180842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161034 : Forces 14 118 15 [1,3,0,5,12,11,14,10,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173785
  decide +kernel

theorem step161035 : Forces 14 118 15 [1,3,0,5,12,11,0,10,9,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step133793 : Forces 14 118 14 [1,3,0,5,12,11,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161034⟩, True.intro⟩, True.intro⟩, step161035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88662 : Forces 14 118 13 [1,3,0,5,12,11,0,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133793
  decide +kernel

theorem step161036 : Forces 14 118 15 [1,3,0,5,0,11,12,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161037 : Forces 14 118 15 [1,3,14,5,0,11,12,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step161038 : Forces 14 118 15 [1,3,0,5,14,11,12,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step161039 : Forces 14 118 15 [1,3,0,5,0,11,12,10,9,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step133794 : Forces 14 118 14 [1,3,0,5,0,11,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161037⟩, True.intro⟩, step161038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88663 : Forces 14 118 13 [1,3,0,5,0,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133794
  decide +kernel

theorem step88664 : Forces 14 118 13 [1,3,0,5,0,11,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step50179 : Forces 14 118 12 [1,3,0,5,0,11,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step88660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88661⟩, True.intro⟩, step88662⟩, True.intro⟩, step88663⟩, True.intro⟩, True.intro⟩, step88664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88665 : Forces 14 118 13 [1,3,0,5,0,0,11,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step88666 : Forces 14 118 13 [1,3,12,5,0,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161040 : Forces 14 118 15 [1,3,0,5,12,0,11,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161041 : Forces 14 118 15 [1,3,14,5,12,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step180845 : Forces 14 118 17 [1,3,0,5,12,14,11,10,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180846 : Forces 14 118 17 [1,3,16,5,12,14,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step180847 : Forces 14 118 17 [1,3,0,5,12,14,11,10,9,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173786 : Forces 14 118 16 [1,3,0,5,12,14,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step180845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161042 : Forces 14 118 15 [1,3,0,5,12,14,11,10,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173786
  decide +kernel

theorem step161043 : Forces 14 118 15 [1,3,0,5,12,0,11,10,9,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133795 : Forces 14 118 14 [1,3,0,5,12,0,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161041⟩, True.intro⟩, True.intro⟩, step161042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88667 : Forces 14 118 13 [1,3,0,5,12,0,11,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133795
  decide +kernel

theorem step161044 : Forces 14 118 15 [1,3,0,5,0,12,11,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161045 : Forces 14 118 15 [1,3,14,5,0,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step161046 : Forces 14 118 15 [1,3,0,5,14,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step161047 : Forces 14 118 15 [1,3,0,5,0,12,11,10,9,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133796 : Forces 14 118 14 [1,3,0,5,0,12,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161045⟩, True.intro⟩, step161046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88668 : Forces 14 118 13 [1,3,0,5,0,12,11,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133796
  decide +kernel

theorem step88669 : Forces 14 118 13 [1,3,0,5,0,0,11,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step50180 : Forces 14 118 12 [1,3,0,5,0,0,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step88665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88666⟩, True.intro⟩, step88667⟩, step88668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50181 : Forces 14 118 12 [1,3,0,5,0,0,0,10,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step27144 : Forces 14 118 11 [1,3,0,5,0,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step50176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50177⟩, True.intro⟩, step50178⟩, step50179⟩, step50180⟩, True.intro⟩, True.intro⟩, step50181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27145 : Forces 14 118 11 [1,3,0,5,0,0,0,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step14120 : Forces 14 118 10 [1,3,0,5,0,0,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step27139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27140⟩, True.intro⟩, step27141⟩, step27142⟩, step27143⟩, step27144⟩, True.intro⟩, step27145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14121 : Forces 14 118 10 [1,3,0,5,0,0,0,0,0,9,7,6,2] [] Required := by
  refine priced 9998 [(370,p 0x36baa8a239482c518828c2),(741,p 0x32aa689e314824418820c2),(370,p 0x2a9a279a314824418820c2),(1112,p 0x2279a294a)] ?_
  decide +kernel

theorem step1460 : Forces 14 118 7 [1,3,0,0,5,0,0,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db6baa990628f34518828c2),(2,p 0xdb6daaaa688e628d24418820c2),(2,p 0xdb6aa69a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1461 : Forces 14 118 7 [1,3,6,0,5,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(308,p 0x6db6db5d54c831478c41852082902),(230,p 0x6db6d755544831468c41852082902),(231,p 0x6db6d755344831468c41852082902),(231,p 0x6db6d755344831458a41852082902),(154,p 0x6db5534d13c63142108),(1384,p 0xdaeaa689e318c)] ?_
  decide +kernel

theorem step1462 : Forces 14 118 7 [1,3,0,6,5,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(222,p 0x6db6db5d54c8314418834618830c2),(445,p 0x6db6db5d54c8314398834518828c2),(222,p 0x6db6db5d34c8314398834518828c2),(74,p 0x6db65755344731431882c518828c2),(667,p 0x1b2d6b2239ce)] ?_
  decide +kernel

theorem step3012 : Forces 14 118 8 [1,3,0,0,5,6,0,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5d524e610728f34518828c2),(2,p 0x6db6d555320e60e728d24418820c2),(2,p 0x36daa9a688e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3013 : Forces 14 118 8 [1,3,7,0,5,6,0,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step3014 : Forces 14 118 8 [1,3,0,7,5,6,0,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(181,p 0x36db6daea92730839441c834618830c2),(602,p 0x36db6daea92730839439c834518828c2),(181,p 0x36db6baa992730839439c834518828c2),(120,p 0xdb6aa68a239cc)] ?_
  decide +kernel

theorem step3015 : Forces 14 118 8 [1,3,0,0,5,6,7,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(677,p 0x36db6dae520e290612828f34618830c2),(31,p 0x36db6aa6420e210610828d24318818c2),(123,p 0x36db2aa6420e210610828d1c318818c2),(31,p 0x1b6d9551210710830d1c318818c2),(153,p 0x1b6d7551210710830b1c318818c2),(31,p 0xdb6baa890838b1c318818c2),(62,p 0xdb6baa89083891c318818c2),(184,p 0xdb6ba689083891c318818c2)] ?_
  decide +kernel

theorem step6710 : Forces 14 118 9 [1,3,0,0,5,6,0,7,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e610728f34518828c2),(2,p 0x36db6a94941320e60e728d24418820c2),(2,p 0x1b6d54c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6711 : Forces 14 118 9 [1,3,8,0,5,6,0,7,0,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step6712 : Forces 14 118 9 [1,3,0,8,5,6,0,7,0,0,0,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b6db6cb4a0a92730839441c834618830c2),(645,p 0x1b6db6cb4a0a92730839439c834518828c2),(162,p 0x1b6db5ca4a0992730839439c834518828c2),(322,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step6713 : Forces 14 118 9 [1,3,0,0,5,6,8,7,0,0,0,0,2] [] Required := by
  refine priced 10003 [(65,p 0x1b6db6cd4a0524e29261292913c618830c2),(97,p 0x1b6db6cd4a0524e292612929134618830c2),(97,p 0x1b6db6cd4a0524e292612928f34618830c2),(65,p 0x1b6db6cb4a0524e292612928f34618830c2),(97,p 0xdb6db65250252712930f34618830c2),(420,p 0xdb6dae5250252712930d24418820c2),(195,p 0x6db6d5292812938d24418820c2),(64,p 0x36db6a92940d24418818c2),(292,p 0xdb6a9294891c318818c2),(873,p 0x6318)] ?_
  decide +kernel

theorem step6714 : Forces 14 118 9 [1,3,0,0,5,6,0,7,8,0,0,0,2] [] Required := by
  refine priced 10000 [(142,p 0x1b6db35491aa41728e614729134618830c2),(284,p 0x1b6db35491aa41524e612729134618830c2),(141,p 0x1b6db35491aa41524e612728f34618830c2),(142,p 0x1b6db354918a41524e612728d34618830c2),(497,p 0x1b6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step6715 : Forces 14 118 9 [1,3,0,0,5,6,0,7,0,8,0,0,2] [] Required := by
  refine priced 9998 [(625,p 0x1b6cd5a8d98941528e612729134618830c2),(312,p 0x1b6cd5a8a94941120e610728d24318818c2),(1250,p 0x6cb5ac18c6)] ?_
  decide +kernel

theorem step6716 : Forces 14 118 9 [1,3,0,0,5,6,0,7,0,0,8,0,2] [] Required := by
  refine priced 10000 [(119,p 0x1b358b36d9a941524e612729134618830c2),(476,p 0x1b358b36d98941524e612728f34618830c2),(238,p 0x1b358b36a92941120e60e728d1c318818c2),(715,p 0xd9ac5974c94a088e730b1c318818c2),(119,p 0xd6305294)] ?_
  decide +kernel

theorem step14122 : Forces 14 118 10 [1,3,0,0,5,6,0,7,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step14123 : Forces 14 118 10 [1,3,9,0,5,6,0,7,0,0,0,8,2] [] Required := by
  refine priced 9998 [(588,p 0x6db6ca4a0992730839478c41862083102),(2353,p 0xcaa4a523c73982108),(2353,p 0x2a4a52)] ?_
  decide +kernel

theorem step14124 : Forces 14 118 10 [1,3,0,9,5,6,0,7,0,0,0,8,2] [] Required := by
  refine priced 9998 [(215,p 0x6db6cd4a0a94730939449c83c618830c2),(24,p 0x6db6cc4a0992730839441c83c618830c2),(383,p 0x6db6cc4a0992730839441c834618830c2),(24,p 0x6db6ca4a0992730839441c834618830c2),(143,p 0x6db6ca4a0990730839439c834518828c2),(144,p 0x36daa4a5044839839ca24318818c2),(287,p 0x65525291e39cc)] ?_
  decide +kernel

theorem step14125 : Forces 14 118 10 [1,3,0,0,5,6,9,7,0,0,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x36daa5250252712930d24418820c2)] ?_
  decide +kernel

theorem step14126 : Forces 14 118 10 [1,3,0,0,5,6,0,7,9,0,0,8,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354918a41524e612728f34618830c2),(333,p 0x36c94a4911ce60e728b1c318818c2),(333,p 0x36a94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step88670 : Forces 14 118 13 [1,3,0,0,5,6,0,7,0,9,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step133797 : Forces 14 118 14 [1,3,12,0,5,6,0,7,0,9,0,8,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step133798 : Forces 14 118 14 [1,3,12,13,5,6,0,7,0,9,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step133799 : Forces 14 118 14 [1,3,12,0,5,6,13,7,0,9,0,8,2] [] Required := by
  refine priced 9997 [(714,p 0x1b356a365a50292714930949488c41862083102),(715,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step133800 : Forces 14 118 14 [1,3,12,0,5,6,0,7,13,9,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a92730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step161048 : Forces 14 118 15 [1,3,12,0,5,6,0,7,0,9,13,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161049 : Forces 14 118 15 [1,3,12,14,5,6,0,7,0,9,13,8,2] [] Required := by
  refine collision 0 4 9 12 30 ?_
  decide +kernel

theorem step161050 : Forces 14 118 15 [1,3,12,0,5,6,14,7,0,9,13,8,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step161051 : Forces 14 118 15 [1,3,12,0,5,6,0,7,14,9,13,8,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step133801 : Forces 14 118 14 [1,3,12,0,5,6,0,7,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step161048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161049⟩, True.intro⟩, True.intro⟩, step161050⟩, True.intro⟩, step161051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88671 : Forces 14 118 13 [1,3,12,0,5,6,0,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step133797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133798⟩, True.intro⟩, True.intro⟩, step133799⟩, True.intro⟩, step133800⟩, True.intro⟩, step133801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88672 : Forces 14 118 13 [1,3,0,12,5,6,0,7,0,9,0,8,2] [] Required := by
  refine priced 9997 [(625,p 0x366ad46cb4a0a94730939441c834618830c2),(208,p 0x366ad45ca4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step88673 : Forces 14 118 13 [1,3,0,0,5,6,12,7,0,9,0,8,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cb4a0524e292612929134618830c2),(277,p 0x6cd5a8a94940d24318818c2),(556,p 0x6cb5a8a92940b1c318818c2),(555,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step88674 : Forces 14 118 13 [1,3,0,0,5,6,0,7,12,9,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x366ad435691ab41728e614729134618830c2),(1,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step133802 : Forces 14 118 14 [1,3,0,0,5,6,0,7,0,9,12,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step161052 : Forces 14 118 15 [1,3,13,0,5,6,0,7,0,9,12,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161053 : Forces 14 118 15 [1,3,13,14,5,6,0,7,0,9,12,8,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step161054 : Forces 14 118 15 [1,3,13,0,5,6,14,7,0,9,12,8,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step161055 : Forces 14 118 15 [1,3,13,0,5,6,0,7,14,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step133803 : Forces 14 118 14 [1,3,13,0,5,6,0,7,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step161052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161053⟩, True.intro⟩, True.intro⟩, step161054⟩, True.intro⟩, step161055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133804 : Forces 14 118 14 [1,3,0,13,5,6,0,7,0,9,12,8,2] [] Required := by
  refine priced 10006 [(455,p 0x6cd4a0a92730939441c834618830c2),(909,p 0x2a525044839839ca24418818c2)] ?_
  decide +kernel

theorem step133805 : Forces 14 118 14 [1,3,0,0,5,6,13,7,0,9,12,8,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step133806 : Forces 14 118 14 [1,3,0,0,5,6,0,7,13,9,12,8,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step88675 : Forces 14 118 13 [1,3,0,0,5,6,0,7,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step133802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133803⟩, step133804⟩, True.intro⟩, True.intro⟩, step133805⟩, True.intro⟩, step133806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50182 : Forces 14 118 12 [1,3,0,0,5,6,0,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step88670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88671⟩, step88672⟩, True.intro⟩, True.intro⟩, step88673⟩, True.intro⟩, step88674⟩, True.intro⟩, step88675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27146 : Forces 14 118 11 [1,3,0,0,5,6,0,7,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step50182
  decide +kernel

theorem step14127 : Forces 14 118 10 [1,3,0,0,5,6,0,7,0,9,0,8,2] [] Required := by
  refine advance 11 13 ?_ step27146
  decide +kernel

theorem step88676 : Forces 14 118 13 [1,3,0,0,5,6,0,7,0,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step88677 : Forces 14 118 13 [1,3,12,0,5,6,0,7,0,0,9,8,2] [] Required := by
  refine priced 10002 [(469,p 0x1b6cd4a0a92730939478c41862083102),(156,p 0x1b5ca4a0990730839468a41852082902),(1250,p 0xba64a504473982908)] ?_
  decide +kernel

theorem step88678 : Forces 14 118 13 [1,3,0,12,5,6,0,7,0,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88679 : Forces 14 118 13 [1,3,0,0,5,6,12,7,0,0,9,8,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step88680 : Forces 14 118 13 [1,3,0,0,5,6,0,7,12,0,9,8,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step133807 : Forces 14 118 14 [1,3,0,0,5,6,0,7,0,12,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step133808 : Forces 14 118 14 [1,3,13,0,5,6,0,7,0,12,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step133809 : Forces 14 118 14 [1,3,0,13,5,6,0,7,0,12,9,8,2] [] Required := by
  refine priced 10005 [(303,p 0x6cd4a0a94730939441c834618830c2),(455,p 0x6cb4a0992730839441c834618830c2),(303,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step133810 : Forces 14 118 14 [1,3,0,0,5,6,13,7,0,12,9,8,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step133811 : Forces 14 118 14 [1,3,0,0,5,6,0,7,13,12,9,8,2] [] Required := by
  refine priced 33 [(1,p 0x1528e612729134618830c2),(1,p 0x1524e612728f34618830c2),(3,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step88681 : Forces 14 118 13 [1,3,0,0,5,6,0,7,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step133807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133808⟩, step133809⟩, True.intro⟩, True.intro⟩, step133810⟩, True.intro⟩, step133811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50183 : Forces 14 118 12 [1,3,0,0,5,6,0,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step88676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88677⟩, step88678⟩, True.intro⟩, True.intro⟩, step88679⟩, True.intro⟩, step88680⟩, step88681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27147 : Forces 14 118 11 [1,3,0,0,5,6,0,7,0,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step50183
  decide +kernel

theorem step14128 : Forces 14 118 10 [1,3,0,0,5,6,0,7,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step27147
  decide +kernel

theorem step6717 : Forces 14 118 9 [1,3,0,0,5,6,0,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step14122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14123⟩, step14124⟩, True.intro⟩, True.intro⟩, step14125⟩, True.intro⟩, step14126⟩, step14127⟩, step14128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3016 : Forces 14 118 8 [1,3,0,0,5,6,0,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6711⟩, step6712⟩, True.intro⟩, True.intro⟩, step6713⟩, True.intro⟩, step6714⟩, step6715⟩, step6716⟩, step6717⟩, True.intro⟩
  decide +kernel

theorem step3017 : Forces 14 118 8 [1,3,0,0,5,6,0,0,7,0,0,0,2] [] Required := by
  refine priced 9999 [(192,p 0x36db66a926d728e612728f34618830c2),(193,p 0x36db66a925d524e612728f34618830c2),(192,p 0x36db66a925d324e612728f34618830c2),(192,p 0x36db66a925d324e612728f34518828c2),(385,p 0x36dae52924d11ce60e72891c318818c2),(192,p 0x325ad6)] ?_
  decide +kernel

end Pure14L118
