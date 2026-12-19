import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39679 : Forces 14 118 11 [1,6,9,0,8,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step39680 : Forces 14 118 11 [1,6,9,10,8,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a9494134473143188)] ?_
  decide +kernel

theorem step75879 : Forces 14 118 12 [1,6,9,0,8,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step75880 : Forces 14 118 12 [1,6,9,11,8,10,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step75881 : Forces 14 118 12 [1,6,9,0,8,10,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step75882 : Forces 14 118 12 [1,6,9,0,8,10,0,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step123632 : Forces 14 118 13 [1,6,9,0,8,10,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step123633 : Forces 14 118 13 [1,6,9,12,8,10,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step123634 : Forces 14 118 13 [1,6,9,0,8,10,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step123635 : Forces 14 118 13 [1,6,9,0,8,10,0,4,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step123636 : Forces 14 118 13 [1,6,9,0,8,10,0,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75883 : Forces 14 118 12 [1,6,9,0,8,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123633⟩, True.intro⟩, True.intro⟩, step123634⟩, True.intro⟩, step123635⟩, True.intro⟩, step123636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75884 : Forces 14 118 12 [1,6,9,0,8,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39681 : Forces 14 118 11 [1,6,9,0,8,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75880⟩, True.intro⟩, True.intro⟩, step75881⟩, True.intro⟩, step75882⟩, step75883⟩, step75884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75885 : Forces 14 118 12 [1,6,9,0,8,0,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step75886 : Forces 14 118 12 [1,6,9,11,8,0,10,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4c83143988),(869,p 0x36daa5250252722398a),(435,p 0x36baa4a50252722318a)] ?_
  decide +kernel

theorem step123637 : Forces 14 118 13 [1,6,9,0,8,11,10,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814938949878c41852082902),(2,p 0xdb6a94940949c68841842082102),(2,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step123638 : Forces 14 118 13 [1,6,9,12,8,11,10,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step123639 : Forces 14 118 13 [1,6,9,0,8,11,10,4,12,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step156048 : Forces 14 118 14 [1,6,9,0,8,11,10,4,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156049 : Forces 14 118 14 [1,6,9,13,8,11,10,4,0,12,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step156050 : Forces 14 118 14 [1,6,9,0,8,11,10,4,13,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step156051 : Forces 14 118 14 [1,6,9,0,8,11,10,4,0,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123640 : Forces 14 118 13 [1,6,9,0,8,11,10,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step156048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156050⟩, True.intro⟩, step156051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123641 : Forces 14 118 13 [1,6,9,0,8,11,10,4,0,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75887 : Forces 14 118 12 [1,6,9,0,8,11,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123639⟩, step123640⟩, step123641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75888 : Forces 14 118 12 [1,6,9,0,8,0,10,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step123642 : Forces 14 118 13 [1,6,9,0,8,0,10,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step123643 : Forces 14 118 13 [1,6,9,12,8,0,10,4,0,11,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x366ad46cb4a0524e4c83143988),(869,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step156052 : Forces 14 118 14 [1,6,9,0,8,12,10,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156053 : Forces 14 118 14 [1,6,9,13,8,12,10,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step186722 : Forces 14 118 19 [1,6,9,0,8,12,10,4,13,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186723 : Forces 14 118 19 [1,6,9,18,8,12,10,4,13,11,0,3,2] [] Required := by
  refine collision 3 6 6 10 38 ?_
  decide +kernel

theorem step186724 : Forces 14 118 19 [1,6,9,0,8,12,10,4,13,11,18,3,2] [] Required := by
  refine collision 4 8 9 13 34 ?_
  decide +kernel

theorem step186162 : Forces 14 118 18 [1,6,9,0,8,12,10,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step186722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184306 : Forces 14 118 17 [1,6,9,0,8,12,10,4,13,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186162
  decide +kernel

theorem step179690 : Forces 14 118 16 [1,6,9,0,8,12,10,4,13,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184306
  decide +kernel

theorem step171470 : Forces 14 118 15 [1,6,9,0,8,12,10,4,13,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179690
  decide +kernel

theorem step156054 : Forces 14 118 14 [1,6,9,0,8,12,10,4,13,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step171470
  decide +kernel

theorem step156055 : Forces 14 118 14 [1,6,9,0,8,12,10,4,0,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123644 : Forces 14 118 13 [1,6,9,0,8,12,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156054⟩, True.intro⟩, step156055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123645 : Forces 14 118 13 [1,6,9,0,8,0,10,4,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step123646 : Forces 14 118 13 [1,6,9,0,8,0,10,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75889 : Forces 14 118 12 [1,6,9,0,8,0,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123643⟩, True.intro⟩, step123644⟩, True.intro⟩, True.intro⟩, step123645⟩, True.intro⟩, step123646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75890 : Forces 14 118 12 [1,6,9,0,8,0,10,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39682 : Forces 14 118 11 [1,6,9,0,8,0,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75886⟩, True.intro⟩, step75887⟩, True.intro⟩, True.intro⟩, step75888⟩, step75889⟩, step75890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75891 : Forces 14 118 12 [1,6,9,0,8,0,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step75892 : Forces 14 118 12 [1,6,9,11,8,0,0,4,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step123647 : Forces 14 118 13 [1,6,9,0,8,11,0,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step123648 : Forces 14 118 13 [1,6,9,12,8,11,0,4,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b6ca52452904c839839ca)] ?_
  decide +kernel

theorem step123649 : Forces 14 118 13 [1,6,9,0,8,11,12,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step156056 : Forces 14 118 14 [1,6,9,0,8,11,0,4,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step156057 : Forces 14 118 14 [1,6,9,13,8,11,0,4,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step186725 : Forces 14 118 19 [1,6,9,0,8,11,13,4,10,12,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186726 : Forces 14 118 19 [1,6,9,18,8,11,13,4,10,12,0,3,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step186849 : Forces 14 118 21 [1,6,9,0,8,11,13,4,10,12,18,3,2] [20] Required := by
  refine priced 58 [(4,p 0x78c41852082902),(2,p 0x68841842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step186850 : Forces 14 118 21 [1,6,9,20,8,11,13,4,10,12,18,3,2] [] Required := by
  refine collision 1 4 9 13 35 ?_
  decide +kernel

theorem step186824 : Forces 14 118 20 [1,6,9,0,8,11,13,4,10,12,18,3,2] [] Required := by
  refine splitGap ?_ step186849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186727 : Forces 14 118 19 [1,6,9,0,8,11,13,4,10,12,18,3,2] [] Required := by
  refine advance 4 6 ?_ step186824
  decide +kernel

theorem step186163 : Forces 14 118 18 [1,6,9,0,8,11,13,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step186725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184307 : Forces 14 118 17 [1,6,9,0,8,11,13,4,10,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186163
  decide +kernel

theorem step179691 : Forces 14 118 16 [1,6,9,0,8,11,13,4,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184307
  decide +kernel

theorem step171471 : Forces 14 118 15 [1,6,9,0,8,11,13,4,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179691
  decide +kernel

theorem step156058 : Forces 14 118 14 [1,6,9,0,8,11,13,4,10,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step171471
  decide +kernel

theorem step156059 : Forces 14 118 14 [1,6,9,0,8,11,0,4,10,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123650 : Forces 14 118 13 [1,6,9,0,8,11,0,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step156056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156057⟩, True.intro⟩, True.intro⟩, step156058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123651 : Forces 14 118 13 [1,6,9,0,8,11,0,4,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75893 : Forces 14 118 12 [1,6,9,0,8,11,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123648⟩, True.intro⟩, True.intro⟩, step123649⟩, True.intro⟩, True.intro⟩, step123650⟩, step123651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75894 : Forces 14 118 12 [1,6,9,0,8,0,11,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step123652 : Forces 14 118 13 [1,6,9,0,8,0,0,4,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step123653 : Forces 14 118 13 [1,6,9,12,8,0,0,4,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step156060 : Forces 14 118 14 [1,6,9,0,8,12,0,4,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step156061 : Forces 14 118 14 [1,6,9,13,8,12,0,4,10,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step156062 : Forces 14 118 14 [1,6,9,0,8,12,13,4,10,11,0,3,2] [] Required := by
  refine collision 5 7 7 10 25 ?_
  decide +kernel

theorem step156063 : Forces 14 118 14 [1,6,9,0,8,12,0,4,10,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123654 : Forces 14 118 13 [1,6,9,0,8,12,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step156060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156061⟩, True.intro⟩, True.intro⟩, step156062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123655 : Forces 14 118 13 [1,6,9,0,8,0,12,4,10,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step123656 : Forces 14 118 13 [1,6,9,0,8,0,0,4,10,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75895 : Forces 14 118 12 [1,6,9,0,8,0,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step123652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123653⟩, True.intro⟩, step123654⟩, step123655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75896 : Forces 14 118 12 [1,6,9,0,8,0,0,4,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39683 : Forces 14 118 11 [1,6,9,0,8,0,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75892⟩, True.intro⟩, step75893⟩, step75894⟩, True.intro⟩, True.intro⟩, step75895⟩, step75896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75897 : Forces 14 118 12 [1,6,9,0,8,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step75898 : Forces 14 118 12 [1,6,9,11,8,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step123657 : Forces 14 118 13 [1,6,9,0,8,11,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step123658 : Forces 14 118 13 [1,6,9,12,8,11,0,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0x366ad46cb4a0a94730839439c8),(550,p 0x366ad46cb4a0a92730839439c8),(31,p 0x1b356a36525054939841ca),(168,p 0x1b356a3252504c839839ca),(321,p 0x1b356a2a52504c839839ca),(107,p 0x1b356a2a525044839839ca),(31,p 0x29291e39cc),(351,p 0x39ce)] ?_
  decide +kernel

theorem step123659 : Forces 14 118 13 [1,6,9,0,8,11,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step123660 : Forces 14 118 13 [1,6,9,0,8,11,0,4,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step123661 : Forces 14 118 13 [1,6,9,0,8,11,0,4,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75899 : Forces 14 118 12 [1,6,9,0,8,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123658⟩, True.intro⟩, True.intro⟩, step123659⟩, True.intro⟩, step123660⟩, True.intro⟩, step123661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75900 : Forces 14 118 12 [1,6,9,0,8,0,11,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step75901 : Forces 14 118 12 [1,6,9,0,8,0,0,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step75902 : Forces 14 118 12 [1,6,9,0,8,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39684 : Forces 14 118 11 [1,6,9,0,8,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75898⟩, True.intro⟩, step75899⟩, step75900⟩, True.intro⟩, step75901⟩, True.intro⟩, step75902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39685 : Forces 14 118 11 [1,6,9,0,8,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21311 : Forces 14 118 10 [1,6,9,0,8,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39680⟩, True.intro⟩, step39681⟩, step39682⟩, True.intro⟩, step39683⟩, step39684⟩, step39685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39686 : Forces 14 118 11 [1,6,0,9,8,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step39687 : Forces 14 118 11 [1,6,10,9,8,0,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step75903 : Forces 14 118 12 [1,6,0,9,8,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step75904 : Forces 14 118 12 [1,6,11,9,8,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step75905 : Forces 14 118 12 [1,6,0,9,8,10,11,4,0,0,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0x1b6db35281493894984a4a34618830c2),(111,p 0x1b6db35281493894984a4a34518828c2),(667,p 0x6db54a4a04a4e2c418820c2),(222,p 0x6d54c94a018c6)] ?_
  decide +kernel

theorem step75906 : Forces 14 118 12 [1,6,0,9,8,10,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123662 : Forces 14 118 13 [1,6,0,9,8,10,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123663 : Forces 14 118 13 [1,6,12,9,8,10,0,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step156064 : Forces 14 118 14 [1,6,0,9,8,10,12,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156065 : Forces 14 118 14 [1,6,13,9,8,10,12,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step156066 : Forces 14 118 14 [1,6,0,9,8,10,12,4,13,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step156067 : Forces 14 118 14 [1,6,0,9,8,10,12,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step123664 : Forces 14 118 13 [1,6,0,9,8,10,12,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156066⟩, True.intro⟩, step156067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123665 : Forces 14 118 13 [1,6,0,9,8,10,0,4,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step123666 : Forces 14 118 13 [1,6,0,9,8,10,0,4,0,11,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75907 : Forces 14 118 12 [1,6,0,9,8,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123664⟩, True.intro⟩, step123665⟩, True.intro⟩, step123666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123667 : Forces 14 118 13 [1,6,0,9,8,10,0,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123668 : Forces 14 118 13 [1,6,12,9,8,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step123669 : Forces 14 118 13 [1,6,0,9,8,10,12,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123670 : Forces 14 118 13 [1,6,0,9,8,10,0,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step156068 : Forces 14 118 14 [1,6,0,9,8,10,0,4,0,12,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156069 : Forces 14 118 14 [1,6,13,9,8,10,0,4,0,12,11,3,2] [] Required := by
  refine collision 1 4 9 13 28 ?_
  decide +kernel

theorem step156070 : Forces 14 118 14 [1,6,0,9,8,10,13,4,0,12,11,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step156071 : Forces 14 118 14 [1,6,0,9,8,10,0,4,13,12,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step123671 : Forces 14 118 13 [1,6,0,9,8,10,0,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step156068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156070⟩, True.intro⟩, step156071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75908 : Forces 14 118 12 [1,6,0,9,8,10,0,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123669⟩, True.intro⟩, step123670⟩, step123671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39688 : Forces 14 118 11 [1,6,0,9,8,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75905⟩, True.intro⟩, step75906⟩, step75907⟩, step75908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75909 : Forces 14 118 12 [1,6,0,9,8,0,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step75910 : Forces 14 118 12 [1,6,11,9,8,0,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step123672 : Forces 14 118 13 [1,6,0,9,8,11,10,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step123673 : Forces 14 118 13 [1,6,12,9,8,11,10,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step123674 : Forces 14 118 13 [1,6,0,9,8,11,10,4,12,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step123675 : Forces 14 118 13 [1,6,0,9,8,11,10,4,0,12,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35281493894984a4a34518828c2),(833,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step123676 : Forces 14 118 13 [1,6,0,9,8,11,10,4,0,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75911 : Forces 14 118 12 [1,6,0,9,8,11,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123674⟩, step123675⟩, step123676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123677 : Forces 14 118 13 [1,6,0,9,8,0,10,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123678 : Forces 14 118 13 [1,6,12,9,8,0,10,4,11,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x36d94a48a520528e4483143188),(477,p 0xdb65292294822398a),(476,p 0x6ca528398c)] ?_
  decide +kernel

theorem step123679 : Forces 14 118 13 [1,6,0,9,8,12,10,4,11,0,0,3,2] [] Required := by
  refine priced 5002 [(349,p 0x6db35491aa40a51c528c3c618830c2),(116,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step123680 : Forces 14 118 13 [1,6,0,9,8,0,10,4,11,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123681 : Forces 14 118 13 [1,6,0,9,8,0,10,4,11,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75912 : Forces 14 118 12 [1,6,0,9,8,0,10,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123678⟩, True.intro⟩, True.intro⟩, step123679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123680⟩, step123681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123682 : Forces 14 118 13 [1,6,0,9,8,0,10,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123683 : Forces 14 118 13 [1,6,12,9,8,0,10,4,0,11,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x366ad46cb4a0524e4c83143988),(869,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step156072 : Forces 14 118 14 [1,6,0,9,8,12,10,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156073 : Forces 14 118 14 [1,6,13,9,8,12,10,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step156074 : Forces 14 118 14 [1,6,0,9,8,12,10,4,13,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step156075 : Forces 14 118 14 [1,6,0,9,8,12,10,4,0,11,13,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step123684 : Forces 14 118 13 [1,6,0,9,8,12,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156074⟩, True.intro⟩, step156075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123685 : Forces 14 118 13 [1,6,0,9,8,0,10,4,12,11,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123686 : Forces 14 118 13 [1,6,0,9,8,0,10,4,0,11,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75913 : Forces 14 118 12 [1,6,0,9,8,0,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123683⟩, True.intro⟩, True.intro⟩, step123684⟩, True.intro⟩, True.intro⟩, step123685⟩, True.intro⟩, step123686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75914 : Forces 14 118 12 [1,6,0,9,8,0,10,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39689 : Forces 14 118 11 [1,6,0,9,8,0,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75910⟩, True.intro⟩, True.intro⟩, step75911⟩, True.intro⟩, True.intro⟩, step75912⟩, step75913⟩, step75914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75915 : Forces 14 118 12 [1,6,0,9,8,0,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step75916 : Forces 14 118 12 [1,6,11,9,8,0,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step75917 : Forces 14 118 12 [1,6,0,9,8,11,0,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123687 : Forces 14 118 13 [1,6,0,9,8,0,11,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123688 : Forces 14 118 13 [1,6,12,9,8,0,11,4,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b6ca52452904473143188)] ?_
  decide +kernel

theorem step123689 : Forces 14 118 13 [1,6,0,9,8,12,11,4,10,0,0,3,2] [] Required := by
  refine priced 5002 [(349,p 0x6db35491aa40a51c528c3c618830c2),(116,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step123690 : Forces 14 118 13 [1,6,0,9,8,0,11,4,10,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123691 : Forces 14 118 13 [1,6,0,9,8,0,11,4,10,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75918 : Forces 14 118 12 [1,6,0,9,8,0,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123688⟩, True.intro⟩, True.intro⟩, step123689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123690⟩, step123691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75919 : Forces 14 118 12 [1,6,0,9,8,0,0,4,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step75920 : Forces 14 118 12 [1,6,0,9,8,0,0,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39690 : Forces 14 118 11 [1,6,0,9,8,0,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75916⟩, True.intro⟩, True.intro⟩, step75917⟩, step75918⟩, True.intro⟩, True.intro⟩, step75919⟩, step75920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75921 : Forces 14 118 12 [1,6,0,9,8,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step75922 : Forces 14 118 12 [1,6,11,9,8,0,0,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step123692 : Forces 14 118 13 [1,6,0,9,8,11,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123693 : Forces 14 118 13 [1,6,12,9,8,11,0,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step156076 : Forces 14 118 14 [1,6,0,9,8,11,12,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156077 : Forces 14 118 14 [1,6,13,9,8,11,12,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step156078 : Forces 14 118 14 [1,6,0,9,8,11,12,4,13,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156079 : Forces 14 118 14 [1,6,0,9,8,11,12,4,0,10,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123694 : Forces 14 118 13 [1,6,0,9,8,11,12,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156078⟩, True.intro⟩, step156079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123695 : Forces 14 118 13 [1,6,0,9,8,11,0,4,12,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step123696 : Forces 14 118 13 [1,6,0,9,8,11,0,4,0,10,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75923 : Forces 14 118 12 [1,6,0,9,8,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123694⟩, True.intro⟩, step123695⟩, True.intro⟩, step123696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123697 : Forces 14 118 13 [1,6,0,9,8,0,11,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123698 : Forces 14 118 13 [1,6,12,9,8,0,11,4,0,10,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x366ad46cb4a0524e4c83143988),(869,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step156080 : Forces 14 118 14 [1,6,0,9,8,12,11,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156081 : Forces 14 118 14 [1,6,13,9,8,12,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step156082 : Forces 14 118 14 [1,6,0,9,8,12,11,4,13,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156083 : Forces 14 118 14 [1,6,0,9,8,12,11,4,0,10,13,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step123699 : Forces 14 118 13 [1,6,0,9,8,12,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156082⟩, True.intro⟩, step156083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123700 : Forces 14 118 13 [1,6,0,9,8,0,11,4,12,10,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123701 : Forces 14 118 13 [1,6,0,9,8,0,11,4,0,10,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75924 : Forces 14 118 12 [1,6,0,9,8,0,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123698⟩, True.intro⟩, True.intro⟩, step123699⟩, True.intro⟩, True.intro⟩, step123700⟩, True.intro⟩, step123701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75925 : Forces 14 118 12 [1,6,0,9,8,0,0,4,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step123702 : Forces 14 118 13 [1,6,0,9,8,0,0,4,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123703 : Forces 14 118 13 [1,6,12,9,8,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step156084 : Forces 14 118 14 [1,6,0,9,8,12,0,4,0,10,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156085 : Forces 14 118 14 [1,6,13,9,8,12,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step156086 : Forces 14 118 14 [1,6,0,9,8,12,13,4,0,10,11,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step156087 : Forces 14 118 14 [1,6,0,9,8,12,0,4,13,10,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step123704 : Forces 14 118 13 [1,6,0,9,8,12,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step156084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156086⟩, True.intro⟩, step156087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123705 : Forces 14 118 13 [1,6,0,9,8,0,12,4,0,10,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123706 : Forces 14 118 13 [1,6,0,9,8,0,0,4,12,10,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step75926 : Forces 14 118 12 [1,6,0,9,8,0,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step123702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123703⟩, True.intro⟩, True.intro⟩, step123704⟩, step123705⟩, True.intro⟩, step123706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39691 : Forces 14 118 11 [1,6,0,9,8,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75922⟩, True.intro⟩, True.intro⟩, step75923⟩, step75924⟩, True.intro⟩, step75925⟩, True.intro⟩, step75926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75927 : Forces 14 118 12 [1,6,0,9,8,0,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step75928 : Forces 14 118 12 [1,6,11,9,8,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step123707 : Forces 14 118 13 [1,6,0,9,8,11,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123708 : Forces 14 118 13 [1,6,12,9,8,11,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step123709 : Forces 14 118 13 [1,6,0,9,8,11,12,4,0,0,10,3,2] [] Required := by
  refine priced 2 [(2,p 0x5494a418c6)] ?_
  decide +kernel

theorem step123710 : Forces 14 118 13 [1,6,0,9,8,11,0,4,12,0,10,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(238,p 0xa52841ce24318818c2),(477,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step171472 : Forces 14 118 15 [1,6,0,9,8,11,0,4,0,12,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171473 : Forces 14 118 15 [1,6,14,9,8,11,0,4,0,12,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc),(1428,p 0x1525282239cc)] ?_
  decide +kernel

theorem step171474 : Forces 14 118 15 [1,6,0,9,8,11,14,4,0,12,10,3,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step171475 : Forces 14 118 15 [1,6,0,9,8,11,0,4,14,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step156088 : Forces 14 118 14 [1,6,0,9,8,11,0,4,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step171472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171474⟩, True.intro⟩, step171475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123711 : Forces 14 118 13 [1,6,0,9,8,11,0,4,0,12,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156088
  decide +kernel

theorem step75929 : Forces 14 118 12 [1,6,0,9,8,11,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step123707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123709⟩, True.intro⟩, step123710⟩, step123711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75930 : Forces 14 118 12 [1,6,0,9,8,0,11,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75931 : Forces 14 118 12 [1,6,0,9,8,0,0,4,11,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step123712 : Forces 14 118 13 [1,6,0,9,8,0,0,4,0,11,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123713 : Forces 14 118 13 [1,6,12,9,8,0,0,4,0,11,10,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step171476 : Forces 14 118 15 [1,6,0,9,8,12,0,4,0,11,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171477 : Forces 14 118 15 [1,6,14,9,8,12,0,4,0,11,10,3,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step171478 : Forces 14 118 15 [1,6,0,9,8,12,14,4,0,11,10,3,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step171479 : Forces 14 118 15 [1,6,0,9,8,12,0,4,14,11,10,3,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step156089 : Forces 14 118 14 [1,6,0,9,8,12,0,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step171476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171478⟩, True.intro⟩, step171479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123714 : Forces 14 118 13 [1,6,0,9,8,12,0,4,0,11,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156089
  decide +kernel

theorem step171480 : Forces 14 118 15 [1,6,0,9,8,0,12,4,0,11,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171481 : Forces 14 118 15 [1,6,14,9,8,0,12,4,0,11,10,3,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step171482 : Forces 14 118 15 [1,6,0,9,8,14,12,4,0,11,10,3,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step171483 : Forces 14 118 15 [1,6,0,9,8,0,12,4,14,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step156090 : Forces 14 118 14 [1,6,0,9,8,0,12,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step171480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171481⟩, True.intro⟩, True.intro⟩, step171482⟩, True.intro⟩, True.intro⟩, step171483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123715 : Forces 14 118 13 [1,6,0,9,8,0,12,4,0,11,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156090
  decide +kernel

theorem step123716 : Forces 14 118 13 [1,6,0,9,8,0,0,4,12,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step75932 : Forces 14 118 12 [1,6,0,9,8,0,0,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step123712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123713⟩, True.intro⟩, True.intro⟩, step123714⟩, step123715⟩, True.intro⟩, step123716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39692 : Forces 14 118 11 [1,6,0,9,8,0,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step75927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75928⟩, True.intro⟩, True.intro⟩, step75929⟩, step75930⟩, True.intro⟩, step75931⟩, step75932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21312 : Forces 14 118 10 [1,6,0,9,8,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39687⟩, True.intro⟩, True.intro⟩, step39688⟩, step39689⟩, True.intro⟩, step39690⟩, step39691⟩, step39692⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
